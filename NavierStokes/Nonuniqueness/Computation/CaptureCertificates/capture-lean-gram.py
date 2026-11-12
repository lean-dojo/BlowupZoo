#!/usr/bin/env python3
"""The gram field of the capture certificates: the dense check of
diag(g lambda~^2 - m h) - Hc for a centre Hc of H_ij = int_{B(0,32)} <Q psibar_i, Q psibar_j> on
the grid 2^-SH with the uniform error h = HN / HD, and the module Gram.lean with
`<sector>Gram_check` and `<sector>Capture_gram_of_entries` (the gram field from the entry bound
hH of the centre); with --mem THEOREM also the instance `<Sector>CaptureCertificate`.

Usage: capture-lean-gram.py SECTOR OUT REPO CENTRE.json [--lean NAME] [--mem THEOREM]
  [--import MODULE ...] [--dump SH HN HD]
CENTRE.json holds {"sH": SH, "hn": HN, "hd": HD, "H": [m*m integers, row-major]}. Without
--lean the centre is stored in Data/CaptureCertificates/<sector>-gram.hex; with --lean NAME the
check reads the integer entries `NAME i j` (for instance the stored centre of an enclosure
theorem), which must equal the entries of CENTRE.json. --mem THEOREM names a proof of
`∀ i j, |∫ ... - (Hn i j : ℝ) / 2 ^ SH| ≤ E` with E = HN / HD by norm_num. --import adds the
modules of NAME and THEOREM. --dump SH HN HD first writes CENTRE.json from `NAME i j`
(evaluated by `lake env lean --stdin` in REPO, so the modules must be built there).
The committed gram modules come from (in the repository root, for s in even, odd, with
HN = 4 * 2^58 + 10^6 = 1152921504607846976 even, 2^58 + 10^6 = 288230376152711744 odd)
  capture-lean-gram.py s OUT . s-centre.json --lean sGramCenterNum --mem sGram_mem
    --import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures
    --dump 60 HN 288230376151711744000000
"""
import json, math, os, subprocess, sys
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture_hex
sector, outd, repo, centref = sys.argv[1:5]
opts = sys.argv[5:]
lean_name = opts[opts.index('--lean') + 1] if '--lean' in opts else None
mem = opts[opts.index('--mem') + 1] if '--mem' in opts else None
extra_imports = [opts[i + 1] for i, o in enumerate(opts) if o == '--import']
s = sector; S = s.capitalize()
N, m = (1257, 19) if s == 'even' else (1260, 25)
grid = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Ball',
                                   'Data', 'Eigenvectors', 'grid.json')))
cmu = int(grid['precision']) + 12
Lam = [4095 * int(x) for x in grid['eig_val_' + s]]
if '--dump' in opts:
    k = opts.index('--dump')
    dsh, dhn, dhd = (int(x) for x in opts[k + 1:k + 4])
    src = ''.join(f'import {mod}\n' for mod in extra_imports) + (
        f'open NavierStokes.Nonuniqueness.Ball\n'
        f'#eval IO.println (", ".intercalate ((List.range {m}).flatMap fun i ↦\n'
        f'  (List.range {m}).map fun j ↦ if h : i < {m} ∧ j < {m} then\n'
        f'    toString ({lean_name} ⟨i, h.1⟩ ⟨j, h.2⟩) else "0"))\n')
    res = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=src, cwd=repo,
                         capture_output=True, text=True, check=True)
    vals = [v.strip() for v in res.stdout.strip().split(',')]
    assert len(vals) == m * m, res.stdout[:500] + res.stderr[:500]
    with open(centref, 'w') as f:
        json.dump({'sH': dsh, 'hn': dhn, 'hd': dhd, 'H': vals}, f)
Cj = json.load(open(centref))
sH, hn, hd = Cj['sH'], Cj['hn'], Cj['hd']
Hn = [[int(Cj['H'][i * m + j]) for j in range(m)] for i in range(m)]
gn, gd = (139, 25) if s == 'even' else (301, 50)
GR = 'gram' if s == 'even' else 'gramOdd'
Z = [[((gn * hd * 2 ** sH * Lam[i] ** 2 - m * hn * gd * 2 ** (sH + 2 * cmu)) if i == j else 0) -
      gd * hd * 2 ** (2 * cmu) * Hn[i][j] for j in range(m)] for i in range(m)]
sc = max(abs(x) for r in Z for x in r).bit_length() // 2 + 4
Af = np.array([[float(Fr(x, 2 ** (2 * sc))) for x in r] for r in Z])
ev = np.linalg.eigvalsh((Af + Af.T) / 2)
print(f'{s}: gram certificate min eig (scaled) {ev[0]:.3e} max {ev[-1]:.3e}')
assert ev[0] > 0
s2 = 2 * sc
Lc = np.linalg.cholesky((Af + Af.T) / 2 - 0.5 * ev[0] * np.eye(m))
dgl = np.diag(Lc)
Lu = Lc / dgl[None, :]
Ls = [[round(Fr(float(Lu[i][k])) * 2 ** s2) for k in range(m)] for i in range(m)]
ds = [round(Fr(float(dgl[k] ** 2)) * 2 ** s2) for k in range(m)]
Rm = [[2 ** (2 * s2) * Z[i][j] - sum(Ls[i][k] * ds[k] * Ls[j][k] for k in range(m))
       for j in range(m)] for i in range(m)]
assert all(sum(abs(Rm[i][j]) + abs(Rm[j][i]) for j in range(m) if j != i) <= 2 * Rm[i][i]
           for i in range(m)), 'dense check fails'
WL = max(abs(x) for x in [v for r in Ls for v in r] + ds).bit_length() + 2
WH = max(abs(x) for r in Hn for x in r).bit_length() + 2
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
moddir = os.path.join(repo, *pkg.split('.'))
datadir = os.path.join(repo, 'NavierStokes/Nonuniqueness/Ball/Data/CaptureCertificates')
os.makedirs(moddir, exist_ok=True); os.makedirs(datadir, exist_ok=True)
DATA = '../../Data/CaptureCertificates'
capture_hex.write_rows(f'{datadir}/{s}-gram-L.hex', Ls)
capture_hex.write_rows(f'{datadir}/{s}-gram-d.hex', [ds])
if lean_name is None:
    capture_hex.write_rows(f'{datadir}/{s}-gram.hex', Hn)
ns = f'{s}Gram'
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
imports = [f'{pkg}.E3', 'CAS.Numerics.CompactRows',
           'NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction'] + extra_imports
meta = [f'{pkg}.K6Params', 'PDE.Numerics.Certificates.CaptureCertificateChecks',
        'CAS.Numerics.PackedLDL', 'CAS.Numerics.Binary64',
        f'NavierStokes.Nonuniqueness.Ball.{S}EigenvectorData'] + extra_imports
body = ''
if lean_name is None:
    body += (f'/-- The stored centre of the Gram matrix `∫⟪Qψ̄_i, Qψ̄_j⟫` on the grid `2 ^ (-{sH})`. -/\n'
             f'def {ns}HT : Binary64WordTree {m} :=\n'
             f'  hex_rows% {WH} {m} (include_str "{DATA}/{s}-gram.hex")\n\n'
             f'/-- Entry `(i, j)` of the stored centre. -/\n'
             f'def {ns}H (i j : Fin {m}) : ℤ := signedSlot {WH} j.val ({ns}HT.getNat i.val)\n\n')
    H = f'{ns}H'
else:
    H = lean_name
body += (f'/-- The factor of the dense check. -/\n'
         f'def {ns}L : Binary64WordTree {m} :=\n'
         f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-gram-L.hex")\n\n'
         f'/-- The diagonal of the dense check. -/\n'
         f'def {ns}D : Binary64WordTree 1 :=\n'
         f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-gram-d.hex")\n\n'
         f'/-- Entry `(i, k)` of the factor `{ns}L` of the dense check, as a signed integer. -/\n'
         f'def {ns}Lf (i k : Fin {m}) : ℤ := signedSlot {WL} k.val ({ns}L.getNat i.val)\n'
         f'/-- Entry `k` of the diagonal `{ns}D` of the dense check, as a natural number. -/\n'
         f'def {ns}Df (k : Fin {m}) : ℕ := Int.toNat (signedSlot {WL} k.val ({ns}D.getNat 0))\n\n'
         f'/-- The {s} Gram field matrix passes the dense LDLᵀ residual test at scale `2^{s2}`\nand shift zero. Its center is `{H} / 2^{sH}`, with uniform error\n`{hn}/{hd}`,\nand target bound is `{gn}/{gd}` times the square of `Lam / 2^{cmu}`; the matrix includes\nthe dimension times the uniform error on its diagonal. -/\ntheorem {ns}_check : ∀ _i : Fin 1, ldltCheck (gramFieldMatrix {H} {s}K6Lam {sH} {cmu}\n'
         f'    {hn} {hd} {gn} {gd}) {ns}Lf {ns}Df {s2} 0 = true := by\n  cega [fast]\n\n')
body += f"""/-- **The gram field from an enclosure of the Gram matrix at the stored centre.** -/
theorem {s}Capture_gram_of_entries
    (hH : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x ({s}ApproximateEigenfunction i x),
        publishedCompensation.cartesianOperator x ({s}ApproximateEigenfunction j x)⟫) -
        ({H} i j : ℝ) / 2 ^ {sH}| ≤
          ({hn} : ℝ) / {hd})
    (c : Fin {m} → ℝ) :
    c ⬝ᵥ (ballProjectionGram {s}ApproximateEigenfunction {s}CaptureEigenvalue *ᵥ c) ≤
      (Frozen.{GR} : ℝ) * ∑ j, c j ^ 2 := by
  refine {s}Capture_gram_of_center hH (fun y ↦ ?_) c
  have h := gram_field_of_check (by norm_num) (by norm_num) ({ns}_check 0) y
  have hlam : ∀ j, {s}CaptureEigenvalue j = (({s}K6Lam j : ℤ) : ℝ) / 2 ^ {cmu} := fun j ↦ by
    rw [{s}CaptureEigenvalue_eq_numerator]; simp only [{s}K6Lam]
  simp only [hlam]
  have hg : (Frozen.{GR} : ℝ) = ({gn} : ℕ) / ({gd} : ℕ) := by norm_num [Frozen.{GR}]
  rw [hg]
  push_cast at h ⊢
  linarith
"""
if mem:
    hH = f'(fun i j ↦ ({mem} i j).trans_eq (by norm_num))'
    body += (f'\n/-- **The {s} capture certificate.** -/\n'
             f'instance : {S}CaptureCertificate :=\n'
             f'  ⟨{s}Capture_k6, {s}Capture_eps3, {s}Capture_eps4,\n'
             f'    {s}Capture_gram_of_entries {hH}⟩\n')
txt = HDR + ''.join(f'public import {x}\n' for x in imports) + ''.join(f'public meta import {x}\n' for x in meta)
txt += (f'\n/-!\n# The gram field of the {s} capture certificate\n\n'
        f'`{s}Capture_gram_of_entries` proves the `gram` field from an entrywise bound of the Gram matrix\n'
        f'`H_ij = ∫⟪Qψ̄_i, Qψ̄_j⟫` against a stored centre, through the dense check `{ns}_check` of\n'
        f'`diag(g λ̃² - {m} h) - Ĥ` and `{s}Capture_gram_of_center`.\n-/\n\n'
        '@[expose] public noncomputable section\n\nnamespace NavierStokes.Nonuniqueness.Ball\n\n'
        'open CAS.Numerics NavierStokes.Nonuniqueness NavierStokes.SpectralProfile Matrix\n'
        'open scoped RealInnerProductSpace\n\n' + body + '\nend NavierStokes.Nonuniqueness.Ball\n')
bad = [l for l in txt.split('\n') if len(l) > 100]
for l in bad:
    print('LONG', len(l), l)
assert not bad
open(os.path.join(moddir, 'Gram.lean'), 'w').write(txt)
print(s, 'gram module written', dict(WL=WL, WH=WH, s2=s2))
