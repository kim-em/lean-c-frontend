#!/usr/bin/env bash
# Build the host test tools at pinned commits into $TOOLS_DIR (default
# ~/.cache/lean-c-frontend-tools). See tests/THIRD_PARTY.md for the pins
# and licences. Re-running is cheap when the tools are already built.
set -euo pipefail
TOOLS_DIR="${TOOLS_DIR:-$HOME/.cache/lean-c-frontend-tools}"
CSMITH_COMMIT=0cdc710315cfee9035e22ef4363ca479270d1934
YARPGEN_COMMIT=95bbeab657f1dbcbc37d3b55c6f06455aed02b54
JOBS="${JOBS:-$(nproc)}"
mkdir -p "$TOOLS_DIR/bin" "$TOOLS_DIR/src"

fetch() {  # fetch <url> <commit> <dir>
  if [ ! -d "$3/.git" ]; then git clone -q "$1" "$3"; fi
  git -C "$3" fetch -q origin "$2" 2>/dev/null || git -C "$3" fetch -q origin
  git -C "$3" checkout -q "$2"
  [ "$(git -C "$3" rev-parse HEAD)" = "$2" ] || { echo "commit mismatch in $3"; exit 1; }
}

if [ "$(cat "$TOOLS_DIR/csmith.commit" 2>/dev/null)" != "$CSMITH_COMMIT" ]; then
  fetch https://github.com/csmith-project/csmith.git "$CSMITH_COMMIT" "$TOOLS_DIR/src/csmith"
  cmake -S "$TOOLS_DIR/src/csmith" -B "$TOOLS_DIR/src/csmith/build" \
    -DCMAKE_INSTALL_PREFIX="$TOOLS_DIR" -DCMAKE_BUILD_TYPE=Release > /dev/null
  cmake --build "$TOOLS_DIR/src/csmith/build" -j "$JOBS" > "$TOOLS_DIR/csmith-build.log" 2>&1
  cmake --install "$TOOLS_DIR/src/csmith/build" > /dev/null
  echo "$CSMITH_COMMIT" > "$TOOLS_DIR/csmith.commit"
fi

if [ "$(cat "$TOOLS_DIR/yarpgen.commit" 2>/dev/null)" != "$YARPGEN_COMMIT" ]; then
  fetch https://github.com/intel/yarpgen.git "$YARPGEN_COMMIT" "$TOOLS_DIR/src/yarpgen"
  cmake -S "$TOOLS_DIR/src/yarpgen" -B "$TOOLS_DIR/src/yarpgen/build" \
    -DCMAKE_BUILD_TYPE=Release > /dev/null
  cmake --build "$TOOLS_DIR/src/yarpgen/build" -j "$JOBS" > "$TOOLS_DIR/yarpgen-build.log" 2>&1
  cp "$TOOLS_DIR/src/yarpgen/build/yarpgen" "$TOOLS_DIR/bin/yarpgen"
  echo "$YARPGEN_COMMIT" > "$TOOLS_DIR/yarpgen.commit"
fi
echo "tools in $TOOLS_DIR/bin: $(ls "$TOOLS_DIR/bin" | tr '\n' ' ')"
