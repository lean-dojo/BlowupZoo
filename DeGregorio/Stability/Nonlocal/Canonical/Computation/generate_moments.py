"""Propose the canonical logarithmic moment tables.

The inputs are the exact dyadic logarithm proposals checked by the companion Lean certificates. All arithmetic
here is rational; each emitted enclosure is independently replayed in Lean.
This generator is not part of the trusted calculation.

On panel i, of width 1/800, the moments of degrees zero through three use the dyadic logarithm
endpoints of Certificates/Residual/LogTable/candidates.json. Run `python3 generate_moments.py`;
it writes ../MomentTable/candidates.json, which MomentTable/Table.lean embeds and checks.
`--log-candidates` and `--output-dir` override the input and the destination. The run can be
slow. After changing the moments, regenerate all nine product pairs with generate_products.py.
"""

import argparse
from fractions import Fraction as Q
from math import comb
from pathlib import Path

import json


DEGREGORIO = Path(__file__).resolve().parents[4]
OWNED = Path(__file__).resolve().parents[1]
SCALE = 2**96

def scaled(a, interval):
    values = [a * x for x in interval]
    return min(values), max(values)


def primitive(n, q, interval):
    lo, hi = scaled(q ** (n + 1) / (n + 1), interval)
    shift = q ** (n + 1) / (n + 1) ** 2
    return lo - shift, hi - shift


def moment(r, i, logs):
    d, w = Q(i, 800), Q(1, 1600)
    total = Q(0), Q(0)
    for s in range(r + 1):
        right = primitive(s, d + w, logs[i])
        left = primitive(s, d - w, logs[max(0, i - 1)])
        difference = right[0] - left[1], right[1] - left[0]
        term = scaled(comb(r, s) * (-d) ** (r - s), difference)
        total = total[0] + term[0], total[1] + term[1]
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log-candidates", type=Path,
                        default=DEGREGORIO / "Certificates/Residual/LogTable/candidates.json",
                        help="exact logarithm JSON proposals (default: LogTable/candidates.json)")
    parser.add_argument("--output-dir", type=Path, default=OWNED / "MomentTable",
                        help="JSON output directory (default: ../MomentTable)")
    args = parser.parse_args()
    entries = json.loads(args.log_candidates.read_text())["values"]
    if len(entries) != 16384 or any(
        not isinstance(entry, str) or not entry.isascii() or not entry.isdecimal()
        for entry in entries
    ):
        raise ValueError("expected 16384 nonnegative decimal integer strings in values")
    endpoints = [int(entry) for entry in entries]
    logs = [(Q(n, SCALE) - 8, Q(n + 8, SCALE) - 8) for n in endpoints]
    columns = {}
    for r in range(4):
        values = []
        radius = Q(2 ** (8 + 5 * r), SCALE)
        worst = Q(0)
        for i in range(16000):
            lo, hi = moment(r, i, logs)
            scaled_lo = (lo + 1) * SCALE
            lower = scaled_lo.numerator // scaled_lo.denominator
            assert lower >= 0
            assert Q(lower, SCALE) - 1 <= lo
            assert hi <= Q(lower, SCALE) - 1 + 2 * radius, (r, i)
            worst = max(worst, (hi - lo) / (2 * radius))
            values.append(lower)
        values.extend([0] * 384)
        columns[f"degree{r}"] = [str(value) for value in values]
        print(f"degree {r}: 16000 rational proposals; max radius usage {float(worst):.6f}",
              flush=True)

    args.output_dir.mkdir(parents=True, exist_ok=True)
    (args.output_dir / "candidates.json").write_text(json.dumps(columns, indent=2) + "\n")


if __name__ == "__main__":
    main()
