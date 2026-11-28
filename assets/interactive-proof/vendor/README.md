# Files of others in this folder

The pages of the site load nothing from the network. This folder holds two works of others that they use, as
released, each with its licence. They were fetched with curl on 2026-11-19 (UTC).

| What | Version | From | Licence | Files |
|---|---|---|---|---|
| KaTeX, typesets the formulas | 0.19.1 | `https://github.com/KaTeX/KaTeX/releases/download/v0.19.1/katex.tar.gz` (sha256 `751e29ffb0c5bc184f08692a0aa905ff86a59ced07f635a27e72a7b7bc53036c`), licence from `https://raw.githubusercontent.com/KaTeX/KaTeX/v0.19.1/LICENSE` | MIT (`katex/LICENSE`); the font faces SIL Open Font License 1.1, as each font file states | `katex/katex.min.js`, `katex/katex.min.css`, `katex/fonts/*.{woff2,woff,ttf}` (20 faces), `katex/README.md` |
| STIX Two Text, the text face | 2.13 b171 | `https://raw.githubusercontent.com/stipub/stixfonts/v2.13b171/fonts/static_otf_woff2/STIXTwoText-{Regular,Italic,SemiBold,Bold}.woff2`, licence from `.../v2.13b171/OFL.txt` | SIL Open Font License 1.1 (`stix/OFL.txt`) | `stix/STIXTwoText-Regular.woff2`, `-Italic`, `-SemiBold`, `-Bold` |

Of the KaTeX archive only the minified script and style sheet, the font faces and the README of the archive were
kept. No file was changed.

## Checksums (sha256)

```
fa140498b8cfc8302cbe5e7cb1bdbc1f952bc38b3fa258ede09e73edbf9a74bc  katex/katex.min.js
00e0b094171b07f58422075f469b4feac2b2f7bce1aeec943c08da4d697f4dcf  katex/katex.min.css
766ccc1f306c885aa45542a9846bbd0a505b27a0374f146778171c2254ce18e3  katex/LICENSE
d709865ddc3a546589dd9e83d8157e0a104d1ac6870763331badaa74014db563  stix/STIXTwoText-Regular.woff2
082f29daf0efdb1251fece727514b5bd9a12cf32af22990cf50c0c70ab6c2ddb  stix/STIXTwoText-Italic.woff2
90af809bebec509532250f34b3f37125c52e743bd8f3fa1d856ee0e9e5d4c155  stix/STIXTwoText-SemiBold.woff2
eb468f925eac6cc804ba57786743d6c0d6d2574891a90b8091a0d6774185044d  stix/STIXTwoText-Bold.woff2
0c8825913b60d858aacdb33c4ca6660a7d64b0d6464702efbb19313f5765861a  stix/OFL.txt
```

Check them with `sha256sum -c` from this folder after copying the block above into a file.
