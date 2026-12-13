use std::fs::File;
use std::io::{self, BufReader, Read};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use proto::{ErrorCode, Exit};
use serde::{Deserialize, Serialize};

use crate::registry::{Fail, internal};

#[derive(Serialize, Deserialize)]
pub struct Completion {
    #[serde(flatten)]
    pub exit: Exit,
    pub offset: u64,
}

pub fn create(dir: Option<&Path>, id: &str) -> io::Result<Option<tempfile::NamedTempFile>> {
    dir.map(|dir| {
        tempfile::Builder::new()
            .prefix(id)
            .suffix(".log")
            .rand_bytes(0)
            .tempfile_in(dir)
    })
    .transpose()
}

pub fn finish(dir: &Path, id: &str, exit: &Exit, offset: u64) -> io::Result<()> {
    let file = tempfile::NamedTempFile::new_in(dir)?;
    serde_json::to_writer(
        &file,
        &Completion {
            exit: exit.clone(),
            offset,
        },
    )?;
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

pub fn completed(dir: Option<&Path>, id: &str) -> Result<(Completion, File), Fail> {
    let missing = || (ErrorCode::NoSuchSession, "no completed terminal log".into());
    let dir = dir.ok_or_else(missing)?;
    let id = uuid::Uuid::try_parse(id)
        .map_err(|_| (ErrorCode::InvalidRequest, "expected a session UUID".into()))?;
    let marker = open(&dir.join(format!("{id}.exit"))).map_err(|err| {
        if err.kind() == io::ErrorKind::NotFound {
            missing()
        } else {
            internal(err)
        }
    })?;
    let completion: Completion =
        serde_json::from_reader(BufReader::new(marker.take(1024))).map_err(internal)?;
    let end = completion.offset;
    let file = open(&dir.join(format!("{id}.log"))).map_err(internal)?;
    if file.metadata().map_err(internal)?.len() != end {
        return Err(internal(
            "terminal log length differs from the recorded offset",
        ));
    }
    Ok((completion, file))
}
