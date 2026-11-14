#!/usr/bin/env python3
"""Propose exact signed convolution tables; Lean checks inputs and products.

This uses integer multiplication, not a floating-point Fourier transform.
The emitted coefficients remain untrusted until the corresponding Lean
packed-product theorem has been checked.

On panel i the candidate Hermite cubic is written in powers of x - (i + 1/2)/800, with the four
integer coefficients of Certificates/SlopeResidual/candidates.json; Convolution/Coefficients.lean
gives their common denominator and meaning. The signed coefficients are packed in base 2^256 and
multiplied as integers. The script writes the Source, Kernel and Products candidates.json files
under ../Convolution, which the Table.lean modules there embed and check. The velocity and its
first two derivatives use nine degree pairs:

    python3 generate_products.py --pair 0,0 --pair 1,1 --pair 2,2 --pair 3,3 \
      --pair 1,0 --pair 2,1 --pair 3,2 --pair 2,0 --pair 3,1

Selected pairs keep the other existing columns, so regenerate all nine after changing the
coefficients or the moment tables. `--reuse-inputs` reads the existing Source and Kernel columns.
Like the other scripts here, it reads the data extracted into this repository
(Profiles/provenance.json records the public MATLAB inputs and their hashes) and never runs the
MATLAB sources; defaults are relative to the script, and `--help` lists the overrides.
"""

from argparse import ArgumentParser
from pathlib import Path

import re
import json


HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT = HERE.parents[4]
BITS = 256
BASE = 1 << BITS
SLOPE_CANDIDATES = ROOT / "DeGregorio/Certificates/SlopeResidual/candidates.json"


def slope_parameters(candidates=SLOPE_CANDIDATES):
    """Read the same exact scale and error budget as the Lean slope certificate."""
    parameters = json.loads(Path(candidates).read_text())["parameters"]
    result = {}
    for key in ("denominator", "residualBudget", "meshStepNumerator", "meshStepDenominator"):
        entry = parameters[key]
        if not isinstance(entry, str) or re.fullmatch(r"[0-9]+", entry) is None:
            raise ValueError(f"{candidates}: expected a nonnegative integer string in {key}")
        result[key] = int(entry)
    if result["denominator"] == 0 or result["meshStepDenominator"] == 0:
        raise ValueError("the fixed-point and mesh denominators must be positive")
    if 800 * result["meshStepNumerator"] != result["meshStepDenominator"]:
        raise ValueError("these canonical convolution proposals require mesh width 1/800")
    return result


def slope_arrays(candidates=SLOPE_CANDIDATES):
    """Read exact integer proposals; the Lean certificates establish their validity."""
    slope_parameters(candidates)
    data = json.loads(Path(candidates).read_text())
    arrays = []
    for key in ("values", "slopes"):
        entries = data[key]
        if len(entries) != 8001 or any(
            not isinstance(entry, str) or re.fullmatch(r"-?[0-9]+", entry) is None
            for entry in entries
        ):
            raise ValueError(f"{candidates}: expected 8001 decimal integer strings in {key}")
        arrays.append([int(entry) for entry in entries])
    return arrays


def source_arrays(candidates=SLOPE_CANDIDATES):
    values, slopes = slope_arrays(candidates)
    return [
        [
            (
                3200 * (values[i] + values[i + 1]) + slopes[i] - slopes[i + 1],
                7680000 * (values[i + 1] - values[i])
                - 1600 * (slopes[i] + slopes[i + 1]),
                2560000 * (slopes[i + 1] - slopes[i]),
                6553600000000 * (values[i] - values[i + 1])
                + 4096000000 * (slopes[i] + slopes[i + 1]),
            )[r]
            for i in range(8000)
        ]
        for r in range(4)
    ]


def kernel_array(r, moment_dir=OWNED / "MomentTable"):
    entries = read_column(moment_dir / "candidates.json", f"degree{r}", 16384)
    if any(entries[16000:]):
        raise ValueError("moment padding must be zero")
    entries = entries[:16000]
    centers = [v + 2 ** (8 + 5 * r) - 2**96 for v in entries]
    return [
        centers[abs(15999 - i)] * (-1 if i > 15999 and r % 2 else 1)
        for i in range(24000)
    ]


def pack(values):
    positive = b"".join(max(v, 0).to_bytes(BITS // 8, "little") for v in values)
    negative = b"".join(max(-v, 0).to_bytes(BITS // 8, "little") for v in values)
    return int.from_bytes(positive, "little") - int.from_bytes(negative, "little")


def product(a, b):
    word = pack(a) * pack(b)
    length = len(a) + len(b) - 1
    bias = int.from_bytes((BASE // 2).to_bytes(BITS // 8, "little") * length, "little")
    digits = (word + bias).to_bytes(length * (BITS // 8), "little")
    result = [
        int.from_bytes(digits[i : i + BITS // 8], "little") - BASE // 2
        for i in range(0, len(digits), BITS // 8)
    ]
    assert sum(map(abs, a)) * sum(map(abs, b)) + sum(map(abs, result)) < BASE
    assert pack(result) == pack(a) * pack(b)
    return result


def read_column(path, key, length):
    entries = json.loads(Path(path).read_text())[key]
    if len(entries) != length or any(
        not isinstance(entry, str) or re.fullmatch(r"-?[0-9]+", entry) is None
        for entry in entries
    ):
        raise ValueError(f"{path}: expected {length} decimal integer strings in {key}")
    return [int(entry) for entry in entries]


def padded(values, depth):
    if len(values) > 2**depth:
        raise ValueError("coefficient column exceeds its declared capacity")
    return [str(value) for value in values] + ["0"] * (2**depth - len(values))


def write_columns(path, columns):
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(columns, indent=2) + "\n"
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pair", action="append", default=[],
                        help="source,moment degrees in 0..3; repeatable (default: 0,0)")
    parser.add_argument("--reuse-inputs", action="store_true",
                        help="Use the existing Source and Kernel JSON proposals as the product inputs.")
    parser.add_argument("--slope-candidates", type=Path, default=SLOPE_CANDIDATES,
                        help="exact value/slope JSON proposals (default: SlopeResidual/candidates.json)")
    parser.add_argument("--moment-dir", type=Path, default=OWNED / "MomentTable",
                        help="moment input directory (default: ../MomentTable)")
    parser.add_argument("--output-dir", type=Path, default=OWNED / "Convolution",
                        help="JSON output directory; selected pairs preserve other existing columns.")
    args = parser.parse_args()
    source_path = args.output_dir / "Source/candidates.json"
    kernel_path = args.output_dir / "Kernel/candidates.json"
    if args.reuse_inputs:
        sources = [read_column(source_path, f"degree{r}", 8192) for r in range(4)]
        kernels = [read_column(kernel_path, f"degree{r}", 32768) for r in range(4)]
        if any(any(a[8000:]) for a in sources) or any(any(a[24000:]) for a in kernels):
            raise ValueError("source and kernel padding must be zero")
        sources = [a[:8000] for a in sources]
        kernels = [a[:24000] for a in kernels]
    else:
        sources = source_arrays(args.slope_candidates)
        kernels = [kernel_array(r, args.moment_dir) for r in range(4)]
    product_path = args.output_dir / "Products/candidates.json"
    columns = json.loads(product_path.read_text()) if product_path.exists() else {}
    for pair in args.pair or ["0,0"]:
        s, r = map(int, pair.split(","))
        if not (0 <= s <= 3 and 0 <= r <= 3):
            raise ValueError("source and moment degrees must be in 0..3")
        result = product(sources[s], kernels[r])
        columns[f"pair{s}{r}"] = padded(result, 15)
        mass = sum(map(abs, sources[s])) * sum(map(abs, kernels[r])) + sum(map(abs, result))
        print(f"pair{s}{r}: {len(result)} coefficients; mass bound {mass.bit_length()} bits",
              flush=True)
    if not args.reuse_inputs:
        write_columns(source_path, {f"degree{r}": padded(a, 13) for r, a in enumerate(sources)})
        write_columns(kernel_path, {f"degree{r}": padded(a, 15) for r, a in enumerate(kernels)})
    write_columns(product_path, columns)


if __name__ == "__main__":
    main()
