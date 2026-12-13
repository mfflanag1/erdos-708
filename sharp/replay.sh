#!/bin/sh
# Run from any directory. The optional two paths reuse a checkout and a Lake build
# from this exact revision. Without arguments the build starts in an empty folder.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rev=9726e364d0d1a15eb68c1f048c9fec614e08848c
mathlib=c5ea00351c28e24afc9f0f84379aa41082b1188f
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if [ "$#" -eq 0 ]; then
    tmp=$(mktemp -d)
    echo "Build directory $tmp"
    src="$tmp/paliy"
    work="$tmp/build"
    git clone --no-checkout https://github.com/DenisUkranian/erdos-708-research.git "$src"
    git -C "$src" checkout --detach "$rev"
    mkdir "$work"
elif [ "$#" -eq 2 ]; then
    src=$(CDPATH= cd -- "$1" && pwd)
    work=$(CDPATH= cd -- "$2" && pwd)
else
    echo "Usage: sh replay.sh [paliy-checkout existing-lake-project]" >&2
    exit 2
fi
test "$(git -C "$src" rev-parse HEAD)" = "$rev"
git -C "$src" diff --exit-code HEAD -- lean/src
cd "$work"
if [ "$#" -eq 0 ]; then
    echo 'leanprover/lean4:v4.30.0' > lean-toolchain
    cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package ep708wide where
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.30.0"
EOF
    for file in "$src"/lean/src/*.lean; do
        cp "$file" .
        printf 'lean_lib %s\n' "$(basename "$file" .lean)" >> lakefile.lean
    done
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
    lake exe cache get
fi
test "$(cat lean-toolchain)" = leanprover/lean4:v4.30.0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$mathlib"
for file in "$src"/lean/src/*.lean; do
    cmp "$file" "$(basename "$file")"
done
lean --version
lake build RootGap SquareRootLimit IntervalLevelCover
lake env lean -DwarningAsError=true "$here/CheckInputs.lean" > inputs.out
lake env lean -DwarningAsError=true "$here/Sharp.lean" > sharp.out
cat inputs.out sharp.out > replay.out
diff -u "$here/axioms.txt" replay.out
echo "All theorem axiom reports match."
