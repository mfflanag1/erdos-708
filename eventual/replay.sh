#!/bin/sh
# Create a fresh project. Optionally reuse pinned source repositories and a Mathlib package cache.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
base=$(mktemp -d)
echo "Replay directory $base"
paliy=9726e364d0d1a15eb68c1f048c9fec614e08848c
tripodo=9bd6d42bc80577ccd3edebdc87960b2f7c2cfb58
if [ -z "${PALIY_REPO:-}" ]; then
    PALIY_REPO="$base/paliy"
    git clone --no-checkout https://github.com/DenisUkranian/erdos-708-research.git "$PALIY_REPO"
fi
if [ -z "${TRIPODO_REPO:-}" ]; then
    TRIPODO_REPO="$base/tripodo"
    git clone --no-checkout https://github.com/jjtripodo-lgtm/erdos-708-sharp-blocks.git "$TRIPODO_REPO"
fi
git -C "$PALIY_REPO" archive -o "$base/sources.tar" "$paliy" lean/src
tar -xf "$base/sources.tar" -C "$base"
mkdir -p "$base/work/SharpBlocks"
cp "$base"/lean/src/*.lean "$base/work/"
cp proof/*.lean proof/lake-manifest.json proof/lean-toolchain "$base/work/"
for m in ColoredEnvelope ColoredFormula ColoredGraphSteps Envelope SimpleGraphEnvelope; do
    file="SharpBlocks/$m.lean"
    git -C "$TRIPODO_REPO" show "$tripodo:$file" > "$base/work/$file"
    python3 -c 'import pathlib,sys; p=pathlib.Path(sys.argv[1]); p.write_text(p.read_text().rstrip()+"\n")' "$base/work/$file"
done
cd "$base/work"
shasum -a 256 -c "$here/upstream.sha256"
patch -p1 < "$here/tripodo-430.patch"
shasum -a 256 -c "$here/patched.sha256"
shasum -a 256 -c "$here/build.sha256"
if [ -n "${LAKE_PACKAGES:-}" ]; then
    mkdir -p .lake
    ln -s "$LAKE_PACKAGES" .lake/packages
else
    lake exe cache get
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c5ea00351c28e24afc9f0f84379aa41082b1188f
lean --version
lake build SharpFinal EventualFinal EventualCheck
lake env lean EventualCheck.lean > "$base/axioms.txt"
diff -u "$here/axioms.txt" "$base/axioms.txt"
cat "$base/axioms.txt"
echo "Both theorem statements and all six axiom reports checked."
