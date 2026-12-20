#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
lean_version=$(cat spec/lean-toolchain)
lean_version=${lean_version##*:v}
mkdir -p .evidence
mkdir .evidence/verify-clankermux-rust
cd .evidence/verify-clankermux-rust
base=$PWD
export RUSTUP_HOME=$base/rustup LEAN_NUM_THREADS=3 MATHLIB_CACHE_DIR=$base/cache
fetch() {
  curl -fsSL --retry 2 "$1" -o download
  echo "$2  download" | sha256sum -c -
  mkdir "$3"
  tar -xf download -C "$3" "${@:4}"
  rm download
}
fetch https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.11.23-2e3d448/aeneas-linux-x86_64.tar.gz \
  ec76ec16cf2e4d690ff997ca175056b225d671c174b1a6e83329eeb982ae0155 dist
fetch "https://github.com/leanprover/lean4/releases/download/v$lean_version/lean-$lean_version-linux.tar.zst" \
  2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb lean --strip-components=1
export PATH="$base/dist:$base/lean/bin:$PATH"
aeneas -version
charon version
lean --version
sed -n 's/^channel = "\(.*\)"/\1/p' dist/rust-toolchain > nightly
rustup toolchain install "$(cat nightly)" --profile minimal --component rustc-dev --component rust-src --no-self-update
lib=$base/dist/backends/lean
mkdir pkgs
while read -r name url rev; do
  mkdir "pkgs/$name"
  url=${url%.git}
  curl -fsSL --retry 2 "https://codeload.github.com/${url#https://github.com/}/tar.gz/$rev" | tar -xz -C "pkgs/$name" --strip-components=1
done < <(jq -r '.packages[]|[.name,.url,.rev]|@tsv' "$lib/lake-manifest.json")
cd pkgs/mathlib
mkdir -p .lake/packages
for f in "$base"/pkgs/*; do
  if [[ $f != "$PWD" ]]; then ln -s "$f" .lake/packages/; fi
done
jq --arg path "$base/pkgs/" '{version,packages:[.packages[]|del(.rev,.url,.inputRev,.subDir)|.type="path"|.dir=($path+.name)]}' lake-manifest.json > "$base/packages.json"
lake --packages="$base/packages.json" env printenv LEAN_PATH > "$base/leanpath"
rg '^(public )?(meta )?import (Mathlib|Batteries)\.' "$lib"/Aeneas* -I -g '*.lean' | sed 's/.*import //;s/ .*//' | sort -u > "$base/imports"
mapfile -t modules < "$base/imports"
lake --packages="$base/packages.json" exe cache get "${modules[@]}"
