#!/usr/bin/env bash
# Cuts the fonts of the page (steps/page/fonts/; docs/contracts/U17-page.md S3) from their pinned originals: the
# characters of each `unicode-range` in steps/page/sheet.css, Archivo at its normal width alone, JuliaMono under
# another name (its licence keeps the name for the original). A change of a range, a pin or a tool's version → run it
# again; the same inputs give the same bytes. Desktop: network + uv. Usage: bash tools/page-fonts.sh
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root"
out=steps/page/fonts
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

fetch() { # NAME URL SHA-256
    curl -sSfL --retry 3 -o "$tmp/$1" "$2"
    printf '%s  %s\n' "$3" "$tmp/$1" | sha256sum --check --quiet
}
archivo=https://raw.githubusercontent.com/google/fonts/56384eb502e39b51e8f286b4655f1414241b9e93/ofl/archivo
julia=https://raw.githubusercontent.com/cormullion/juliamono/v0.63.2
fetch archivo.ttf "$archivo/Archivo%5Bwdth%2Cwght%5D.ttf" 0e094a7d3c7c4c25cf1310c4b30014f1dae9332220b1c2c88f4fa996f0b05053
fetch Archivo-OFL.txt "$archivo/OFL.txt" 108b4e57c9c796d3d38d0428ca7ee39de47ad93187302718d9b2d8864b9b716b
fetch JuliaMono-LICENSE.txt "$julia/LICENSE" bae3beff9e15f1a680c2764c4bbdb25b995b9bf539aeaf8467482a495c75ad0c
fetch regular.woff2 "$julia/webfonts/JuliaMono-Regular.woff2" cd371c92e94978a6888b71e89a4b57f443604ad63595150511ceb7d5c354b857
fetch bold.woff2 "$julia/webfonts/JuliaMono-Bold.woff2" 9ffd596514e31ba6317fffbf367c51c4ff93f2a68a1499c3e80ac9309dcd68fa
fetch italic.woff2 "$julia/webfonts/JuliaMono-RegularItalic.woff2" 9c61ddc1b0bc237087e8aa7f5475312b5369c7cd1fa6b82f347beea19f14f26c

uvx --quiet --from fonttools==4.69.1 --with brotli==1.2.1 python - "$tmp" "$out" <<'EOF'
import pathlib
import re
import sys

from fontTools import subset
from fontTools.ttLib import TTFont
from fontTools.varLib import instancer

at, out = map(pathlib.Path, sys.argv[1:])
faces = re.findall(r"@font-face \{[^}]*url\(fonts/([^)]+)\)[^}]*unicode-range: ([^;]+);", (out.parent / "sheet.css").read_text())
SOURCES = {"archivo.woff2": "archivo.ttf", "sheet-mono-regular.woff2": "regular.woff2",
           "sheet-mono-bold.woff2": "bold.woff2", "sheet-mono-italic.woff2": "italic.woff2"}
assert dict(faces).keys() == SOURCES.keys(), faces
for name, ranges in faces:
    font = TTFont(at / SOURCES[name], recalcTimestamp=False)
    if "fvar" in font:
        instancer.instantiateVariableFont(font, {"wdth": 100}, inplace=True)
    else:
        style = {"regular": "Regular", "bold": "Bold", "italic": "Italic"}[name.split("-")[2].split(".")[0]]
        for row in font["name"].names:
            told = {1: "Sheet Mono", 2: style, 3: f"Sheet Mono {style}", 4: f"Sheet Mono {style}", 6: f"SheetMono-{style}",
                    16: "Sheet Mono", 17: style}.get(row.nameID)
            if told:
                row.string = told
    options = subset.Options(layout_features=["kern", "liga", "calt", "tnum", "lnum", "ccmp", "locl", "mark", "mkmk"],
                             name_IDs=[0, 1, 2, 3, 4, 5, 6, 13, 14], flavor="woff2", hinting=False)
    cut = subset.Subsetter(options)
    cut.populate(unicodes=subset.parse_unicodes(re.sub(r"U\+|\s", "", ranges)))
    cut.subset(font)
    subset.save_font(font, str(out / name), options)
EOF
cp -- "$tmp/Archivo-OFL.txt" "$tmp/JuliaMono-LICENSE.txt" "$out/"
