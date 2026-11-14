#!/usr/bin/env python3
"""Export the centres of the ball cross integrals of a family of frozen fields.

The centres `Ball.velCrossCenterNum lit a b`, `a, b < 25`, of the ball cross integrals
`∫_{B(0,32)} ⟪Q ψ̄_a, F_b⟫ ≈ -512 velCrossCenterNum lit a b / 2^60` from the literal `lit` of the
sum of the weighted pair rows of the 1280 nodes of the rule (`velCrossTotalLit` of the module
`VelCrossTotal`, which must be built), read by Lean (`lake env lean --stdin`, from the repository
root) and written as `{"vel_cross_center": [[...]]}`: for the family TAG (`Lower`, `Upper`) to
`Data/TAG/vel-cross-center.json`, for the stored odd fields of the route (`--tag Route`) to
`../Determinant/Data/det-neg-inputs.json`. They are the inputs of
`../Determinant/det-neg-certificate.py`. Without --write the script compares with the file on disk.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Shifted/vel-cross-centers.py --tag TAG [--write]
"""
import argparse, json, subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument('--tag', required=True, choices=['Route', 'Lower', 'Upper'])
ap.add_argument('--write', action='store_true')
a = ap.parse_args()
if a.tag == 'Route':
    module, lit = 'NavierStokes.Nonuniqueness.Ball.QGram.VelCrossTotal', 'Ball.velCrossTotalLit'
    out = HERE.parent / 'Determinant/Data/det-neg-inputs.json'
else:
    module = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{a.tag}.VelCrossTotal'
    lit = f'Shifted.{a.tag}.velCrossTotalLit'
    out = HERE / 'Data' / a.tag / 'vel-cross-center.json'
script = f"""import {module}
import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossGram
open NavierStokes.Nonuniqueness
#eval IO.println (toString ((List.range 25).map fun a ↦ (List.range 25).map fun b ↦
  Ball.velCrossCenterNum {lit} a b))
"""
res = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=script, capture_output=True,
                     text=True, check=True)
centers = json.loads(res.stdout.strip().splitlines()[-1])
assert len(centers) == 25 and all(len(r) == 25 for r in centers)
data = {'vel_cross_center': centers}
if a.write:
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(data))
    print('wrote', out)
else:
    same = out.exists() and json.loads(out.read_text()) == data
    print('data on disk', 'agree' if same else 'DIFFER')
    if not same:
        raise SystemExit(1)
