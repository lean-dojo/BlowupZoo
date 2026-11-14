"""Readers for the certificate data of the original planar proof of the Boussinesq theorem, shared by
the chapter 06 figures.

The certificates of that proof are kept in the library BoussinesqBlowupOriginal, under
BoussinesqBlowup/Original/Num/Cert. A file that the default library kept unchanged has no copy
there and is read from BoussinesqBlowup/Num/Cert (`source`, `cert_files`).

The certificates are Lean files of literal integers. A `PieceCert` literal has the fields
`u0`, `len`, `lo`, `hi`, `cuts` (`BoussinesqBlowup.Num.Check`). `u0` and `len` are fixed-point
numbers over 2^60. `lo` and `hi` hold one polynomial per state component, a list of integer
coefficients over 2^60 in powers of (u - u0), exactly as `IPoly.evalR` reads them. An `HCell`
literal of `BoussinesqBlowup.Num.FlatStepTableData` is a tuple of three coefficient lists and
three error radii, with the cell variable y - k/128 (`BoussinesqBlowup.Num.FlatStepTable`).
Nothing here computes a certificate. It only decodes the integers that are in the files.
"""

from __future__ import annotations

import re
from pathlib import Path

import figstyle as fsy

LIBRARY = "BoussinesqBlowup"
SCALE = 2 ** 60


def source(rel: str) -> Path:
    """The file `rel` (relative to BoussinesqBlowup/) of the original planar proof."""
    return fsy.original_file(LIBRARY, rel)


def cert_files(family: str, pattern: str = "*.lean") -> list[Path]:
    """The files matching `pattern` in the certificate family `family` (a directory of Num/Cert, or
    "" for its top level) of the original planar proof, sorted by name."""
    rel = "Num/Cert" + ("/" + family if family else "")
    return [path for _, path in fsy.original_files(LIBRARY, rel, pattern)]


def cert_families() -> list[str]:
    """The certificate families of the original planar proof, the directories of Num/Cert."""
    return fsy.original_dirs(LIBRARY, "Num/Cert")

# A piece is a named `def NAME : PieceCert := { ... }` or an element of
# a list `def NAME : List PieceCert := [{ ... }, ...]`.
_PIECE = re.compile(
    r"\{ u0 := \(?(-?\d+)\)?, len := (\d+),\s*lo := #\[(.*?)\],\s*"
    r"hi := #\[(.*?)\],\s*cuts := \[(.*?)\] \}", re.S)
_NAMED = re.compile(r"def (\w+) : PieceCert :=\s*$")
_LIST = re.compile(r"def (\w+) : List Q?PieceCert := \[")


def _polys(s: str) -> list[list[int]]:
    return [[int(x) for x in re.findall(r"-?\d+", p)] for p in re.findall(r"\[(.*?)\]", s, re.S)]


def pieces(files) -> list[dict]:
    """Every PieceCert literal in the given files, sorted by its start time. A named piece keeps
    its name, a list element is named after its list and position."""
    out = []
    for f in files:
        text = Path(f).read_text()
        lists = [(m.start(), m.group(1)) for m in _LIST.finditer(text)]
        count: dict[str, int] = {}
        for m in _PIECE.finditer(text):
            u0, ln, lo, hi, cuts = m.groups()
            named = _NAMED.search(text[:m.start()][-200:])
            if named:
                name = named.group(1)
            else:
                owner = max((s for s in lists if s[0] < m.start()), default=(0, Path(f).stem))[1]
                count[owner] = count.get(owner, 0) + 1
                name = f"{owner}[{count[owner] - 1}]"
            out.append(dict(name=name, file=Path(f).name, u0=int(u0) / SCALE, len=int(ln) / SCALE,
                            lo=_polys(lo), hi=_polys(hi),
                            cuts=[int(c) / SCALE for c in re.findall(r"-?\d+", cuts)]))
    out.sort(key=lambda d: d["u0"])
    return out


def poly(coeffs, t):
    """IPoly.evalR: the sum of (c / 2^60) t^k."""
    acc = 0.0 * t
    for c in reversed(coeffs):
        acc = acc * t + c / SCALE
    return acc


def poly_d(coeffs, t):
    """IPoly.deriv followed by evalR."""
    return poly([k * c for k, c in enumerate(coeffs)][1:], t)


def fixed(n: int) -> float:
    return n / SCALE
