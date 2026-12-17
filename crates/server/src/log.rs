use std::fs::File;
use std::io::{self, BufReader, Read};
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::path::Path;

use base64::Engine as _;
use proto::{ErrorCode, Exit, Progress};
use serde::{Deserialize, Serialize};

use crate::registry::{Fail, internal};

#[derive(Clone, Serialize, Deserialize)]
pub struct Completion {
    #[serde(flatten)]
    pub exit: Exit,
    pub offset: u64,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub incomplete: bool,
    #[serde(skip)]
    pub unsaved: bool,
}

pub fn create(dir: &Path, id: &str) -> io::Result<tempfile::NamedTempFile> {
    tempfile::Builder::new()
        .prefix(id)
        .suffix(".log")
        .rand_bytes(0)
        .tempfile_in(dir)
}

pub fn publish(dir: &Path, id: &str, result: &Completion) -> io::Result<()> {
    let file = tempfile::NamedTempFile::new_in(dir)?;
    serde_json::to_writer(&file, result)?;
    file.persist_noclobber(dir.join(format!("{id}.exit")))?;
    Ok(())
}

fn open(path: &Path) -> io::Result<File> {
    let file = File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("expected a regular terminal log file"));
    }
    Ok(file)
}

pub fn completion(dir: &Path, id: &str) -> Result<Completion, Fail> {
    let missing = || (ErrorCode::NoSuchSession, "no completed command log".into());
    if uuid::Uuid::try_parse(id).is_err() || id.len() != 36 {
        return Err(missing());
    }
    let marker = open(&dir.join(format!("{id}.exit"))).map_err(|err| {
        if err.kind() == io::ErrorKind::NotFound {
            missing()
        } else {
            internal(err)
        }
    })?;
    serde_json::from_reader(BufReader::new(marker.take(1024))).map_err(internal)
}

pub fn completed(dir: Option<&Path>, id: &str) -> Result<(Completion, File), Fail> {
    let dir = dir.ok_or_else(|| (ErrorCode::NoSuchSession, "no completed terminal log".into()))?;
    let completion = completion(dir, id)?;
    if completion.incomplete {
        return Err(internal("incomplete terminal log"));
    }
    let end = completion.offset;
    let file = open(&dir.join(format!("{id}.log"))).map_err(internal)?;
    if file.metadata().map_err(internal)?.len() != end {
        return Err(internal(
            "terminal log length differs from the recorded offset",
        ));
    }
    Ok((completion, file))
}

pub fn progress(
    dir: &Path,
    id: &str,
    completion: Option<Completion>,
    after: u64,
    max: u64,
) -> Result<Progress, Fail> {
    let mut result = Progress {
        exit: completion.as_ref().map(|c| c.exit.clone()),
        data: String::new(),
        start_offset: after,
        next_offset: after,
        incomplete: true,
        unsaved: completion.as_ref().is_some_and(|c| c.unsaved),
    };
    let Ok(file) = open(&dir.join(format!("{id}.log"))) else {
        return Ok(result);
    };
    let len = file.metadata().map_err(internal)?.len();
    let end = completion.as_ref().map_or(len, |c| c.offset);
    if after > end {
        return Err((
            ErrorCode::InvalidRequest,
            "after is past the end of the command".into(),
        ));
    }
    if len != end {
        return Ok(result);
    }
    let start = after.max(end.saturating_sub(max));
    let mut bytes = vec![0; proto::cap(end - start)];
    if file.read_exact_at(&mut bytes, start).is_err() {
        return Ok(result);
    }
    result.incomplete = completion.is_some_and(|c| c.incomplete);
    result.data = base64::engine::general_purpose::STANDARD.encode(bytes);
    result.start_offset = start;
    result.next_offset = end;
    Ok(result)
}
