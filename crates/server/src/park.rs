use std::fs::{self, File};
use std::io;
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

pub const VERSION: u32 = 3;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParkFile {
    pub version: u32,
    pub engine: String,
    pub parked_at: String,
    pub session: proto::Session,
    pub commands: Vec<proto::Command>,
}

pub struct Loaded {
    pub file: ParkFile,
    pub snapshot_path: PathBuf,
}

const SESSION_JSON: &str = "session.json";
const SNAPSHOT: &str = "snapshot.ghostsnp";
const FILES: [&str; 2] = [SESSION_JSON, SNAPSHOT];

fn sync_dir(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

fn write_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    use io::Write as _;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    file.write_all(bytes)?;
    file.sync_all()
}

pub fn write(sessions: &Path, file: &ParkFile, generation: u64, snapshot: &[u8]) -> io::Result<()> {
    let dir = sessions.join(&file.session.id);
    let first = !dir.is_dir();
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)?;
    let temp = dir.join(format!(".{generation}"));
    let _ = fs::remove_dir_all(&temp);
    fs::DirBuilder::new().mode(0o700).create(&temp)?;
    let result = (|| {
        write_file(&temp.join(SESSION_JSON), &serde_json::to_vec(file)?)?;
        write_file(&temp.join(SNAPSHOT), snapshot)?;
        sync_dir(&temp)?;
        fs::rename(&temp, dir.join(generation.to_string()))?;
        sync_dir(&dir)?;
        if first { sync_dir(sessions) } else { Ok(()) }
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(&temp);
        return result;
    }
    for entry in fs::read_dir(&dir)?.flatten() {
        let name = entry.file_name();
        if name
            .to_string_lossy()
            .parse::<u64>()
            .is_ok_and(|g| g < generation)
        {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
    Ok(())
}

pub fn load(sessions: &Path) -> Vec<Loaded> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(sessions) else {
        return out;
    };
    for session_dir in entries.flatten().map(|e| e.path()) {
        match load_session(&session_dir) {
            Ok(Some(loaded)) => out.push(loaded),
            Ok(None) => {
                let _ = fs::remove_dir_all(&session_dir);
            }
            Err(err) => {
                tracing::warn!(path = %session_dir.display(), error = %err, "park directory skipped");
            }
        }
    }
    out
}

fn load_session(session_dir: &Path) -> io::Result<Option<Loaded>> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(session_dir)? {
        let entry = entry?;
        let generation = entry.file_name().to_string_lossy().parse::<u64>().ok();
        entries.push((generation, entry.path()));
    }
    entries.sort_unstable();
    for (generation, path) in entries.iter().rev() {
        if generation.is_none() || !complete(path)? {
            continue;
        }
        let loaded = read_generation(session_dir, path)?;
        for (_, other) in &entries {
            if other != path {
                let _ = fs::remove_dir_all(other);
            }
        }
        return Ok(Some(loaded));
    }
    Ok(None)
}

fn complete(dir: &Path) -> io::Result<bool> {
    use io::ErrorKind::{NotADirectory, NotFound};

    for name in FILES {
        match fs::metadata(dir.join(name)) {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Ok(false),
            Err(err) if matches!(err.kind(), NotFound | NotADirectory) => return Ok(false),
            Err(err) => return Err(err),
        }
    }
    Ok(true)
}

fn read_generation(session_dir: &Path, generation: &Path) -> io::Result<Loaded> {
    let file = read_session_json(&generation.join(SESSION_JSON))?;
    if file.version != VERSION || file.engine != ghostty_vt::ENGINE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "unsupported park version {} or engine {}",
                file.version, file.engine
            ),
        ));
    }
    if Some(file.session.id.as_str()) != session_dir.file_name().and_then(|n| n.to_str()) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("park names session {}", file.session.id),
        ));
    }
    Ok(Loaded {
        file,
        snapshot_path: generation.join(SNAPSHOT),
    })
}

fn read_session_json(path: &Path) -> io::Result<ParkFile> {
    serde_json::from_slice(&fs::read(path)?)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

pub fn rewrite_metadata(
    snapshot: &Path,
    label: String,
    records: Vec<proto::StatusRecord>,
) -> io::Result<()> {
    let dir = snapshot
        .parent()
        .ok_or_else(|| io::Error::other("no generation directory"))?;
    let path = dir.join(SESSION_JSON);
    let mut file = read_session_json(&path)?;
    file.session.label = label;
    file.session.program_status = Some(records);
    let temp = dir.join(format!(".{SESSION_JSON}"));
    let _ = fs::remove_file(&temp);
    write_file(&temp, &serde_json::to_vec(&file)?)?;
    fs::rename(&temp, &path)?;
    sync_dir(dir)
}

pub fn remove(sessions: &Path, id: &str) {
    let _ = fs::remove_dir_all(sessions.join(id));
}
