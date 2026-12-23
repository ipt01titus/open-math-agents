#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean DX.lean
python3 audit.py
