(
  cd "$repo"
  cargo rustc --lib --locked --ignore-rust-version -p proto --features serde_json/raw_value \
    --message-format=json -- -Zalways-encode-mir -Cmetadata="$proto_hash-raw" >"$out/codec.json"
  cd "$out"
  jq -r 'select(.reason == "compiler-message") | .message.rendered' codec.json > codec.compiler
  if [[ -s codec.compiler ]]; then cat codec.compiler >&2; exit 1; fi
  python3 "$skill/Codec/inputs.py" "$repo" | tee -a diagnostics
  args=()
  for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
    args+=(-L "dependency=$dir")
  done
  for build in build codec; do
    externs=()
    for dep in schemars serde serde_json; do
      path=$(metadata "$dep" "$build")
      externs+=(--extern "$dep=$path")
    done
    rustc -Dwarnings -Zunpretty=expanded --crate-type lib --crate-name proto --edition 2024 \
      "${args[@]}" "${externs[@]}" proto/lib.rs > "$build.expanded"
  done
  cmp build.expanded codec.expanded
  mv codec.expanded expanded.rs
  python3 "$skill/Codec/codec.py"
  python3 "$skill/Codec/catalog.py"
  mkdir Num Codec Named
  cp "$skill"/Codec*.lean .
  cp "$skill"/Num/TypesExternal.lean Num/
  cp "$skill"/Codec/*External.lean Codec/
  cp "$skill"/Named/FunsExternal.lean Named/

  deps=()
  for dep in indexmap itoa memchr serde_core zmij; do
    path=$(metadata "$dep" codec)
    deps+=(--extern "$dep=$path")
  done
  OUT_DIR=$(jq -r 'select(.reason=="build-script-executed" and (.package_id|endswith("#serde_json@1.0.157")))|.out_dir' codec.json)
  export OUT_DIR
  extract Num --start-from crate::error::Error --opaque crate::error::Error \
    --start-from crate::number::_::as_i64 --start-from crate::number::_::as_u64 -- \
    --crate-type lib --crate-name serde_json --edition 2021 "${args[@]}" "${deps[@]}" \
    --cfg 'fast_arithmetic="64"' --cfg 'feature="alloc"' --cfg 'feature="default"' --cfg 'feature="indexmap"' \
    --cfg 'feature="raw_value"' --cfg 'feature="preserve_order"' --cfg 'feature="std"' serde_json-src/lib.rs
  unset OUT_DIR
  extract Codec --start-from crate::cancel::read --start-from crate::describe::read \
    --start-from=crate::{session,list,signal,label,subscribe,detach,follow}::read \
    --start-from crate::tail::read --start-from crate::record::read --start-from crate::pair \
    --start-from '{impl crate::Encode for crate::CancelParams}::serialize' \
    --start-from '{impl crate::Encode for crate::DescribeParams}::serialize' \
    --start-from '{impl crate::Encode for crate::ErrorMessage}::serialize' \
    --start-from '{impl crate::Encode for crate::Empty}::serialize' \
    --start-from '{impl crate::Encode for crate::Started}::serialize' \
    --start-from '{impl crate::Encode for crate::Tail}::serialize' \
    --opaque crate::sink --opaque crate::Writer --opaque crate::Encoded --opaque crate::Target \
    --opaque crate::Iter --opaque crate::step --include core::option::_::take --include core::option::_::default \
    --include core::ops::bit::_::not --include core::convert::num --include core::num::error --include core::result::_::map_err --include core::result::_::map -- \
    --crate-type lib --crate-name codec --edition 2024 -A dead_code -A non_camel_case_types -Dwarnings selected.rs
  extract Named --start-from crate::describe --start-from crate::predicate --include core::option::_::branch \
    -- --crate-type lib --crate-name named --edition 2024 -Dwarnings named.rs
  for model in Num Codec Named; do
    jq -e '.charon_version == "0.1.322" and .has_errors == false' "$model.llbc" >/dev/null
  done
  translate Num TypesExternal Types Funs
  translate Codec TypesExternal Types FunsExternal Funs
  translate Named Types FunsExternal Funs
  sha256sum expanded.rs selected.rs named.rs {Num,Codec,Named}.llbc {Num,Codec,Named}/{Types,Funs}.lean >> sources
)
