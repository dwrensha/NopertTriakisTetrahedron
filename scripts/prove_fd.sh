#!/usr/bin/env bash
# Reproduce the kernel-only proof from source, without downloading any packs.
set -euo pipefail
cd "$(dirname "$0")/.."

mkdir -p .fd-data
cargo build --release --manifest-path search/Cargo.toml
OUT=.fd-data/tree.txt search/target/release/triakis-search
lake build fdKernelGen
.lake/build/bin/fdKernelGen .fd-data/tree.txt FDKernel 16 20
lake build FDKernel.Main
