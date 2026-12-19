#[tokio::test]
async fn unix_bind_replaces_only_a_stale_socket() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("file");
    std::fs::write(&file, b"keep").unwrap();
    assert!(server::bind_unix(&file).is_err());
    assert_eq!(std::fs::read(&file).unwrap(), b"keep");

    let socket = dir.path().join("sock");
    let listener = server::bind_unix(&socket).unwrap();
    assert!(server::bind_unix(&socket).is_err());
    tokio::net::UnixStream::connect(&socket).await.unwrap();
    drop(listener);

    let link = dir.path().join("link");
    std::os::unix::fs::symlink(&socket, &link).unwrap();
    assert!(server::bind_unix(&link).is_err());
    assert_eq!(std::fs::read_link(&link).unwrap(), socket);
    let _listener = server::bind_unix(&socket).unwrap();
    tokio::net::UnixStream::connect(&socket).await.unwrap();
}
