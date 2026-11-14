"""Reproduce the signed Gram rows and exact rounded integral proposals.

The JSON contains proposed integers only. Lean checks every row, denominator,
and matrix entry before using the continuum integral theorem.

Each row of the two CSV inputs holds a panel index, a validity flag and fourteen integers: the
lower and upper endpoints of the positive density weight and of six signed moments, in units of
2^-40. regular-proposals-complete.csv has the 7,920 ordinary rows (paper panels 16 to 7935) and
right-refined-proposals.csv the 63 rows of the right collar (panels 7936 to 7998). For each pair
of moments the script bounds their product divided by the weight, rounds outward to 2^-20 and
multiplies by the panel width, so the 36 block sums have denominator 800 * 2^20 = 838860800.
It compares their total with regular-integral-proposal.json before writing anything.
`python3 generate_regular_cells.py --write` writes ../GramIntegration/RegularCells/candidates.json,
which RegularCells/Candidates.lean embeds; without `--write` it only compares.
"""

import argparse
import csv
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "GramIntegration/RegularCells/candidates.json"


def read_rows(path, first_panel, count):
    with path.open() as source:
        records = list(csv.reader(source))
    if len(records) != count:
        raise ValueError(f"{path}: expected {count} panels, found {len(records)}")
    rows = []
    for panel, record in enumerate(records, first_panel):
        if len(record) != 16 or int(record[0]) != panel:
            raise ValueError(f"{path}: expected panel {panel} and fourteen endpoints")
        # The CSV flag is diagnostic; only Lean's replay proves the enclosure.
        entries = [int(entry) for entry in record[2:]]
        if any(a > b for a, b in zip(entries[::2], entries[1::2])):
            raise ValueError(f"{path}: reversed interval on panel {panel}")
        if entries[0] <= 0:
            raise ValueError(f"{path}: nonpositive proposed weight on panel {panel}")
        rows.append(entries)
    return rows


def block_sums(rows):
    sums = [(0, 0) for _ in range(36)]
    for row in rows:
        weight = row[:2]
        for j in range(6):
            for k in range(6):
                products = [a * b for a in row[2 + 2*j:4 + 2*j]
                            for b in row[2 + 2*k:4 + 2*k]]
                values = [Fraction(value, (2**20) * endpoint)
                          for value in (min(products), max(products)) for endpoint in weight]
                lo, hi = min(values), max(values)
                # Round each panel outward before summing, exactly as storedDensity does.
                ends = lo.numerator // lo.denominator, -((-hi.numerator) // hi.denominator)
                previous = sums[6*j + k]
                sums[6*j + k] = previous[0] + ends[0], previous[1] + ends[1]
    return sums


def candidate_data(ordinary, right, proposal):
    blocks = [block_sums(ordinary[80*b:80*(b+1)]) for b in range(99)]
    blocks.append(block_sums(right))
    total = [[[sum(block[6*j + k][t] for block in blocks) for t in range(2)]
              for k in range(6)] for j in range(6)]
    if total != proposal["regular_sum_units"]:
        raise ValueError("Rounded block sums differ from the proposed aggregate")
    return {
        "ordinaryRows": ordinary,
        "rightRows": right,
        "integralMatrices": [[{"fst": lo, "snd": hi} for lo, hi in block]
                             for block in blocks],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="write JSON; otherwise compare the complete candidate data")
    parser.add_argument("--ordinary-rows", type=Path,
                        default=HERE / "regular-proposals-complete.csv")
    parser.add_argument("--right-rows", type=Path,
                        default=HERE / "right-refined-proposals.csv")
    parser.add_argument("--proposal", type=Path, default=HERE / "regular-integral-proposal.json")
    parser.add_argument("--output", type=Path, default=OUT)
    args = parser.parse_args()
    data = candidate_data(read_rows(args.ordinary_rows, 16, 7920),
                          read_rows(args.right_rows, 0, 63),
                          json.loads(args.proposal.read_text()))
    if args.write:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    elif json.loads(args.output.read_text()) != data:
        raise ValueError(f"Candidate data differs in {args.output}")
    action = "Generated" if args.write else "Matched"
    print(f"{action} all 7,983 signed rows and 100 exact integral matrices.")


if __name__ == "__main__":
    main()
