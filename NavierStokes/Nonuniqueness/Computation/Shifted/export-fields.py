#!/usr/bin/env python3
"""Export the shifted odd fields (solver npz, 299 x 150) as stored-field JSON files (300 x 150,
top radial row zero), scaled by 2^-scale_bits, in the format of Computation/FiniteRank/field_words.py.

The top radial row is zero so that the weighted velocity tables fit the odd-sine tables of
K = 300. The stored fields are a quarter of the solved ones (--scale-bits 2): the doubled polar
stencil of the residual kernel's data must stay below 128, that is 2^44 at 2^37, and unscaled it
reaches 377. The numerators lie on the grids 2^-35 (radial, swirl) and 2^-30 (pressure), within
the bounds the Lean modules check. The pipeline of one endpoint, from this folder (DATA the source
data of Spectral/source-data.json, EIG ../BallEigenpairs/results/eig-besselbasis.mat, REFINED the
frozen candidate written by ../FiniteRank/finite-rank-fields.py --stage candidate):

    python3 -I shifted-fields.py --data DATA --eigen EIG --profile REFINED --mu 0.105 \\
        --space 299 150 --out OUT
    python3 -I export-fields.py --npz OUT/fields-mu0.10500-299x150.npz \\
        --out ../FiniteRank/Data/OddLower --scale-bits 2 --prec 35,35,30
    python3 -I shifted-tables.py --fields ../FiniteRank/Data/OddLower --mu 21/200 \\
        --out ../Determinant/Data/residual-p-lower
    python3 -I field-data-modules.py --tag Lower --write

and the same with 0.12, 3/25, OddUpper, residual-p-upper and Upper. The energy, remainder,
residual and determinant modules of each family come from energy-modules.py,
amplification-certificate.py, remainder-modules.py, residual-modules.py, residual-final.py,
residual-certificate.py, residual-bound-modules.py, vel-data-modules.py, vel-cross-centers.py and
det-modules.py, whose docstrings give their arguments.
"""
import argparse, hashlib, json, sys
from pathlib import Path
import numpy as np
REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "FiniteRank")); sys.path.insert(0, str(REPO / "Spectral"))
import field_words as fw
from spectral_basis import polar_from_radial
ap = argparse.ArgumentParser()
ap.add_argument("--npz", required=True); ap.add_argument("--out", required=True)
ap.add_argument("--scale-bits", type=int, default=2)
ap.add_argument("--prec", default="35,35,30")
a = ap.parse_args()
P = dict(zip(("u1", "u3", "p"), map(int, a.prec.split(","))))
z = np.load(a.npz)
out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
s = 2.0 ** (-a.scale_bits)
recs = {}
guards = {"u1": 38, "u3": 34, "p": 34}
for j in range(25):
    arr = {}
    for k in fw.STORED:
        A = z[f"{k}_{j}"]
        pad = np.zeros((300, 150)); pad[:A.shape[0], :A.shape[1]] = A
        arr[k] = pad * s
    assert np.all(arr["u1"][299] == 0)
    rec = fw.write_field(out / f"j{j:02d}.json", arr, P, 4)
    for k in fw.STORED:
        assert rec["arrays"][k]["maxNumeratorBits"] <= guards[k], (j, k, rec["arrays"][k])
    recs[f"j{j:02d}"] = rec
print(json.dumps({k: max(r["arrays"][k]["maxNumeratorBits"] for r in recs.values()) for k in fw.STORED}))
(out / "records.json").write_text(json.dumps(recs, indent=1))
