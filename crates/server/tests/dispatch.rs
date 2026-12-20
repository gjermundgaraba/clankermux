use proto::{
    ErrorCode, Limits,
    catalog::{Call, catalog},
};
use serde_json::{Value, json};
use testkit::{Client, start};

fn discovery() -> Value {
    serde_json::from_str(include_str!("../../../spec/V2/discovery.json")).unwrap()
}

#[tokio::test]
async fn empty_server_calls_match_the_model() {
    let server = start(Limits::default());
    let mut c = Client::connect(&server).await;
    let welcome = c.hello().await;
    let full = catalog(Some(&welcome.server.version));
    assert_eq!(full.protocol, welcome.version);
    assert_eq!(c.ok("describe", json!({})).await, json!(full));
    assert!(Call::parse("unknown", json!({})).is_none());
    assert_eq!(c.err("unknown", json!({})).await, ErrorCode::InvalidRequest);
    let spec = discovery();
    let cases = spec["invocations"].as_object().unwrap();
    assert_eq!(cases.len(), full.methods.len());
    for method in &full.methods {
        let name = &method.name;
        let named = c.ok("describe", json!({"method": name})).await;
        assert_eq!(named, json!(full.describe(name).unwrap()), "{name}");
        assert!(
            matches!(Call::parse(name, Value::Null), Some(Err(_))),
            "{name}"
        );
        assert_eq!(
            c.err(name, Value::Null).await,
            ErrorCode::InvalidRequest,
            "{name}"
        );
        let case = &cases[name];
        let params = &case["params"];
        assert!(
            matches!(Call::parse(name, params.clone()), Some(Ok(_))),
            "{name}"
        );
        match c.request(name, params.clone()).await {
            Ok(result) => assert_eq!(case.get("result"), Some(&result), "{name}"),
            Err(e) => assert_eq!(case.get("error"), Some(&json!(e.code)), "{name}"),
        }
    }
    assert_eq!(c.list().await.sessions, []);
}

#[tokio::test]
async fn oversized_catalog_is_replaced_after_dispatch() {
    let server = start(Limits {
        max_frame: 8192,
        ..Limits::default()
    });
    let mut c = Client::connect(&server).await;
    let welcome = c.hello().await;
    assert_eq!(welcome.limits.max_frame, 8192);
    let failure = c.request("describe", json!({})).await.unwrap_err();
    assert_eq!(failure.code, ErrorCode::LimitExceeded);
    let named = c.ok("describe", json!({"method":"describe"})).await;
    assert_eq!(
        named["method"]["errors"],
        discovery()["methods"]["describe"]["errors"]
    );
}
