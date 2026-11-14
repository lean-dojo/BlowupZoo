#!/usr/bin/env python3
"""The eps3 capture certificate: numerics, Lean modules and the field theorem.
Usage: capture-lean-eps3.py SECTOR OUT REPO NCHUNK
"""
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np
sector, outd, repo = sys.argv[1:4]
k6d = outd
nchunk = int(sys.argv[4])
s = sector; S = s.capitalize()
M = json.load(open(f'{k6d}/{s}-meta.json')); C = json.load(open(f'{outd}/{s}-center.json'))
T = json.load(open(f'{outd}/{s}-tables.json')); KL = json.load(open(f'{outd}/{s}-k6lean.json'))
E4L = json.load(open(f'{outd}/{s}-e4lean.json')); Em = json.load(open(f'{outd}/{s}-emit.json'))
N, m, w, tV, cp, q, cmu = M['N'], M['m'], M['w'], M['tV'], M['cp'], M['q'], M['cmu']
PM, Td = C['PM'], C['Td']
cg, sd = cp + q, 40
sh = cg + sd - tV
grid = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Ball', 'Data', 'Eigenvectors', 'grid.json')))
Cnum = [[int(grid['eig_vec_' + s][k * m + j]) for j in range(m)] for k in range(N)]
Lam = [4095 * int(x) for x in grid['eig_val_' + s]]
p, dg = T['p'], T['dg']
Vflat = [int(x) for x in json.load(open(f'{k6d}/{s}-V.json'))['V']]
Vt = [[Vflat[j * N + k] for j in range(m)] for k in range(N)]
X = [[Cnum[k][j] * 2 ** p[k] for j in range(m)] for k in range(N)]
Dg = [dg[k] + Td for k in range(N)]
Y = [[Vt[k][j] * 2 ** sh - Dg[k] * X[k][j] for j in range(m)] for k in range(N)]
G = [[sum(X[k][i] * Y[k][j] for k in range(N)) for j in range(m)] for i in range(m)]
zeta, Phi, epsS = Fr(M['za'], M['zb']), Fr(M['Phi']), Fr(M['epsS'])
nu = epsS * zeta ** 2 + Phi * zeta
nu = Fr(math.ceil(nu * 10 ** 12), 10 ** 12)
nun, nud = nu.numerator, nu.denominator
pn, pd = 31416 * (10 ** 8 - 1), 10 ** 12          # pi_hi (1 - eps3)
A1 = pd * nud * 2 ** cmu
B1 = 8 * pn * nud * 2 ** (2 * cg + sd)
C1 = 2 * nun * pd * 2 ** (2 * cg + sd + cmu)
Z = [[A1 * (G[i][j] + G[j][i]) - ((B1 * Lam[i] + C1) if i == j else 0) for j in range(m)] for i in range(m)]
sc = max(abs(x) for r in Z for x in r).bit_length() // 2 + 4
Af = np.array([[float(Fr(x, 2 ** (2 * sc))) for x in r] for r in Z])
ev = np.linalg.eigvalsh(Af)
print(f'{s}: eps3 certificate min eig (scaled) {ev[0]:.3e} max {ev[-1]:.3e}, nu {float(nu):.3e}')
assert ev[0] > 0
s2 = 2 * sc
Lc = np.linalg.cholesky(Af - 0.5 * ev[0] * np.eye(m))
dgl = np.diag(Lc)
Lu = Lc / dgl[None, :]
Ls = [[round(Fr(float(Lu[i][k])) * 2 ** s2) for k in range(m)] for i in range(m)]
ds = [round(Fr(float(dgl[k] ** 2)) * 2 ** s2) for k in range(m)]
Rm = [[2 ** (2 * s2) * Z[i][j] - sum(Ls[i][k] * ds[k] * Ls[j][k] for k in range(m)) for j in range(m)]
      for i in range(m)]
assert all(sum(abs(Rm[i][j]) + abs(Rm[j][i]) for j in range(m) if j != i) <= 2 * Rm[i][i] for i in range(m))
numbound = 99 if s == 'even' else 95
CB = numbound + PM
BV = 2 ** (M['bV'] - 1)
Dmax = Em['Dmax'] + Td
BY = BV * 2 ** sh + Dmax * 2 ** CB
assert max(abs(x) for r in Y for x in r) <= BY
wy = (2 * N * 2 ** CB * BY).bit_length() + 1
WL = max(abs(x) for x in [v for r in Ls for v in r] + ds).bit_length() + 2
ns, nk, cap = f'{s}E3', f'{s}K6', f'{s}Cap'
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
moddir = os.path.join(repo, *pkg.split('.'))
datadir = os.path.join(repo, 'NavierStokes/Nonuniqueness/Ball/Data/CaptureCertificates')
DATA = '../../Data/CaptureCertificates'
import capture_hex
capture_hex.write_rows(f'{datadir}/{s}-e3-L.hex', Ls)
capture_hex.write_rows(f'{datadir}/{s}-e3-d.hex', [ds])
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
def mod(name): return f'{pkg}.{name}'
def write(name, imports, doc, body, meta=False, noncomp=False, opens=''):
    mt = [x for x in imports if 'Tactic' not in x and 'ComputedLiteral' not in x] if meta else []
    txt = HDR + ''.join(f'public import {x}\n' for x in imports)
    txt += ''.join(f'public meta import {x}\n' for x in mt)
    sec = 'noncomputable section' if noncomp else 'section'
    txt += f'\n/-!\n{doc}\n-/\n\n@[expose] public {sec}\n\nnamespace NavierStokes.Nonuniqueness.Ball\n\n'
    txt += f'open CAS.Numerics{opens}\n\n' + body
    txt += '\nend NavierStokes.Nonuniqueness.Ball\n'
    bad = [(i, line) for i, line in enumerate(txt.split('\n')) if len(line) > 100]
    for i, line in bad:
        print('LONG', name, i, len(line), line)
    assert not bad
    open(os.path.join(moddir, f'{name}.lean'), 'w').write(txt)
Xf = f'(fun (i : Fin {m}) (k : Fin {N}) ↦ {nk}Cnum k i * 2 ^ {cap}P k)'
Y1 = f'(fun (k : Fin {N}) (j : Fin {m}) ↦ signedSlot {w} k.val ({nk}V.getNat j.val))'
Y2 = (f'(fun (k : Fin {N}) (j : Fin {m}) ↦\n      ((({cap}Dg k + {Td} : ℕ) : ℤ)) * ({nk}Cnum k j * 2 ^ {cap}P k))')
w1 = (2 * N * 2 ** CB * BV).bit_length() + 1
w2 = (2 * N * 2 ** CB * Dmax * 2 ** CB).bit_length() + 1
GI = [mod('K6Params'), 'CAS.Numerics.Tactic', 'CAS.Numerics.ComputedLiteral',
      'PDE.Numerics.Certificates.CaptureCertificateChecks', mod('Tables'), mod('A'), mod('K6U'),
      mod('K6V'), mod('K6Small'), f'NavierStokes.Nonuniqueness.Ball.{S}EigenvectorData',
      'CAS.Numerics.PackedLinearAlgebra', 'CAS.Numerics.PackedSlots',
      'CAS.Numerics.CompactRows', 'CAS.Numerics.Binary64']
body = (f'/-- The factor of the dense check. -/\n'
        f'def {ns}L : Binary64WordTree {m} :=\n'
        f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-e3-L.hex")\n\n'
        f'/-- The diagonal of the dense check. -/\n'
        f'def {ns}D : Binary64WordTree 1 :=\n'
        f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-e3-d.hex")\n\n'
        f'def {ns}Lf (i k : Fin {m}) : ℤ := signedSlot {WL} k.val ({ns}L.getNat i.val)\n'
        f'def {ns}Df (k : Fin {m}) : ℕ := Int.toNat (signedSlot {WL} k.val ({ns}D.getNat 0))\n')
for tag, wg, Y in (('1', w1, Y1), ('2', w2, Y2)):
    body += (f'\n/-- The Gram rows `{tag}`, computed during elaboration. -/\n'
             f'def {ns}G{tag}Lit : ℕ := computed_nat% (packSlots ({wg} * {m}) {m} fun i ↦\n'
             f'  if h : i < {m} then packedMatMulRow {wg}\n    {Xf}\n    {Y} ⟨i, h⟩\n  else 0)\n\n'
             f'/-- Row `i` of the Gram rows `{tag}`. -/\n'
             f'def {ns}G{tag}Rows (i : ℕ) : ℕ := slot ({wg} * {m}) i {ns}G{tag}Lit\n')
write('E3Data', GI, f'# The data of the {s} ε₃ certificate', body, meta=True)
cb = [round(m * c / nchunk) for c in range(nchunk + 1)]
for tag, wg, Y in (('1', w1, Y1), ('2', w2, Y2)):
    for c in range(nchunk):
        write(f'E3G{tag}{c}', [mod('E3Data')] + GI,
              f'# Gram rows `{tag}` `{cb[c]}` to `{cb[c + 1] - 1}` of the {s} ε₃ certificate',
              f'/-- The {s} ε₃ Gram table G{tag} equals its exact packed matrix product on global rows\n`{cb[c]} ≤ i < {cb[c + 1]}` within `Fin {m}`, with {wg}-bit slots. Table G1 is\n`Cᵀ V`; table G2 is `Cᵀ diag(Dg + Td) C`, with integer columns `C = Cnum * 2^p`. -/\ntheorem {ns}G{tag}Rows_eq_{c} : ∀ i : Fin {m}, {cb[c]} ≤ i.val → i.val < {cb[c + 1]} →\n'
              f'    {ns}G{tag}Rows i.val = packedMatMulRow {wg}\n    {Xf}\n    {Y} i := by\n'
              f'  cega [fast, batch := {m}]\n', meta=True)
Gm = (f'(fun i j ↦ signedSlot {w1} j.val ({ns}G1Rows i.val) * 2 ^ {sh} -\n'
      f'      signedSlot {w2} j.val ({ns}G2Rows i.val))')
chk = (f'set_option maxHeartbeats 1000000 in\n'
       f'-- The elaboration of the dense check of an `m × m` integer matrix with entries of about\n'
       f'-- `{2 * sc}` bits needs more than the default heartbeats.\n'
       f'/-- The {s} ε₃ matrix passes the dense LDLᵀ residual test at scale `2^{s2}` and shift\nzero. `gramCertMatrix` uses `A*(G+Gᵀ) - diag(B*Lam+C)`, with the displayed integer\nfactors encoding π upper bound `{pn}/{pd}` and margin `{nun}/{nud}`. -/\ntheorem {ns}_check : ∀ _i : Fin 1, ldltCheck (gramCertMatrix\n'
       f'    {Gm} {nk}Lam\n'
       f'    ({pd} * {nud} * 2 ^ {cmu})\n    (8 * {pn} * {nud} * 2 ^ (2 * {cg} + {sd}))\n'
       f'    (2 * {nun} * {pd} * 2 ^ (2 * {cg} + {sd} + {cmu})))\n'
       f'    {ns}Lf {ns}Df {s2} 0 = true := by\n  cega [fast]\n')
write('E3Check', [mod('E3Data')] + GI, f'# The dense check of the {s} ε₃ certificate', chk, meta=True)
wy = (w1, w2)
json.dump(dict(wy=wy, WL=WL, s2=s2, nun=nun, nud=nud, pn=pn, pd=pd, cb=cb, nchunk=nchunk, sh=sh),
          open(f'{outd}/{s}-e3lean.json', 'w'))
print(s, 'E3 modules written', dict(wy=wy, WL=WL, s2=s2))
# ---------------------------------------------------------------- the eps3 field
KL = json.load(open(f'{outd}/{s}-k6lean.json'))
kcb, knch, wz = KL['cb'], KL['nchunk'], KL['wz']
def join(name, cbs, nch):
    lines = ['fun j ↦ by']
    for c in range(nch - 1):
        lines.append(f'    rcases Nat.lt_or_ge j.val {cbs[c + 1]} with h{c} | h{c}')
        prev = '(Nat.zero_le _)' if c == 0 else f'h{c - 1}'
        lines.append(f'    · exact {name}_{c} j {prev} h{c}')
    lines.append(f'    exact {name}_{nch - 1} j {"h" + str(nch - 2) if nch > 1 else "(Nat.zero_le _)"} j.isLt')
    return '\n'.join(lines)
fr = lambda x: str(x).replace('/', ' / ')
epsS, Phi, eta = fr(M['epsS']), fr(M['Phi']), fr(M['eta'])
e4 = f'{s}E4'
asm = f"""set_option exponentiation.threshold 4096 in
/-- **The ε₃ field of the {s} capture certificate.** -/
theorem {s}Capture_eps3 (d : Fin {m} → ℝ) :
    0 ≤ d ⬝ᵥ (({s}CaptureCoefficientsᵀ * ballCompensationMatrix {s}TrialFunction *
      {s}CaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal {s}CaptureEigenvalue) *ᵥ
        d) := by
  have hζ' := sum_sq_le_of_gramCheck (c := {cp} + {q}) (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    (signedSlot_eq_gram_of_rows _ _ {e4}_Ct_le {e4}_Ct_le (w := {wz}) (by norm_num)
      ({join(f'{nk}GzRows_eq', kcb, knch)})) (by decide) ({nk}zeta_check 0)
  have hCr : ∀ (j : Fin {m}) (l : ℕ),
      (roundedColumn {nk}Cnum (fun k ↦ {cap}P k) ({cp} + {q}) {M["sC"]} j l).natAbs ≤
        {M["BB"]} := by
    intro j l
    unfold roundedColumn
    split_ifs with hl
    · have := natAll_spec ({nk}Cr_le ⟨l, hl⟩) j.isLt
      simp only [j.isLt, dite_true, Nat.ble_eq] at this
      exact this
    · simp
  have hΦ' := frobenius_le_of_productChecks (c := {cp} + {q}) (w := {w}) (αv := {M["alphav"]})
    (sA := {M["sA"]}) (sC := {M["sC"]}) (tV := {tV}) (gb := {M["gb"]}) (ab := {M["bA"]})
    (vb := {M["bV"]}) (BB := {M["BB"]}) (Arow := {cap}A.getNat) (Vcol := {nk}V.getNat)
    {nk}Cnum (fun k ↦ {cap}P k) (by decide) (by decide) (by decide) (by decide) (by decide)
    (forall_lt_of_forall_fin {cap}A_guard) (forall_lt_of_forall_fin {nk}V_guard) hCr
    (by decide) (by decide) (by decide)
    ({join(f'{nk}V_check', kcb, knch)})
    (η := {eta}) (Φ := {Phi})
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hDg : ∀ k : Fin {N}, ((({cap}Dg k + {Td} : ℕ) : ℤ)).natAbs ≤ {Dmax} := fun k ↦ by
    have := ({cap}ModeOk_spec k).2.2.2.2.1
    simp only [Int.natAbs_natCast]
    omega
  have hG1 := signedSlot_eq_gram_of_rows (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    (fun (k : Fin {N}) (j : Fin {m}) ↦ signedSlot {w} k.val ({nk}V.getNat j.val))
    {e4}_Ct_le {e4}_Vt_le (w := {wy[0]}) (by simp only [slotBias_eq]; norm_num)
    ({join(f'{ns}G1Rows_eq', cb, nchunk)})
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    (fun (k : Fin {N}) (j : Fin {m}) ↦
      ((({cap}Dg k + {Td} : ℕ) : ℤ)) * ({nk}Cnum k j * 2 ^ {cap}P k))
    {e4}_Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hDg k) ({e4}_Ct_le k j))
    (w := {wy[1]}) (by norm_num)
    ({join(f'{ns}G2Rows_eq', cb, nchunk)})
  have hcert := gram_cert_of_check (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    (fun (k : Fin {N}) (j : Fin {m}) ↦ signedSlot {w} k.val ({nk}V.getNat j.val))
    (fun k ↦ (({cap}Dg k + {Td} : ℕ) : ℤ)) {nk}Lam (cg := {cp} + {q}) (tV := {tV}) (c := {cmu})
    (sd := {sd}) (by norm_num) (pn := {pn}) (pd := {pd})
    (νn := {nun}) (νd := {nud})
    (G := fun i j ↦ signedSlot {wy[0]} j.val ({ns}G1Rows i.val) * 2 ^ {sh} -
      signedSlot {wy[1]} j.val ({ns}G2Rows i.val))
    (fun i j ↦ by
      rw [hG1, hG2, show ({cp} + {q} + {sd} - {tV} : ℕ) = {sh} by norm_num, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    (by norm_num) (by norm_num) ({ns}_check 0)
  refine {s}Capture_eps3_of_center (σ := {cap}Sigma) (a := {cap}Center)
    (mhi := fun k ↦ 5000 * ((({cap}Dg k + {Td} : ℕ) : ℝ) / 2 ^ 40))
    (V := fun k j ↦ (signedSlot {w} k.val ({nk}V.getNat j.val) : ℝ) / 2 ^ {tV})
    (ζ := ({M["za"]} : ℝ) / {M["zb"]}) (Φ := {Phi})
    (ν := ({nun} : ℝ) / {nud})
    (fun k ↦ by simp [{cap}Sigma]) {cap}Center_bound (by positivity) ?_ ?_ (by norm_num) ?_
    (by norm_num) ?_ d
  · intro v
    simp only [{e4}_coeff]
    simpa using hζ' v
  · intro k
    have h := {cap}MassShift k
    rw [abs_le] at h
    have hδ : (Frozen.deltaQ : ℝ) = 1 / 5000 := by norm_num [Frozen.deltaQ]
    rw [hδ] at h
    push_cast
    linarith [h.2]
  · simp only [{e4}_coeff, {cap}Center]
    simpa using hΦ'
  · intro u
    have h := hcert u
    have hlam : ∀ j, {s}CaptureEigenvalue j = (({nk}Lam j : ℤ) : ℝ) / 2 ^ {cmu} := fun j ↦ by
      rw [{s}CaptureEigenvalue_eq_numerator]; simp only [{nk}Lam]
    have hm : ∀ A B : Fin {N} → ℝ,
        (Frozen.deltaQ : ℝ) * ∑ k, 5000 * A k * B k = ∑ k, A k * B k := fun A B ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by norm_num [Frozen.deltaQ]; ring
    have hL : 0 ≤ ∑ j, (({nk}Lam j : ℤ) : ℝ) / 2 ^ {cmu} * u j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ by
        rw [← hlam]; exact mul_nonneg ({s}CaptureEigenvalue_pos j).le (sq_nonneg _)
    have hpi : 4 * Real.pi * (1 - (Frozen.eps3 : ℝ)) ≤ 4 * ({pn} / {pd} : ℝ) := by
      have := Real.pi_lt_d4
      norm_num [Frozen.eps3]
      nlinarith
    simp only [{e4}_coeff]
    simp only [Nat.cast_ofNat, Int.cast_natCast] at h
    rw [hm]
    simp only [hlam]
    nlinarith [h, mul_le_mul_of_nonneg_right hpi hL]
"""
imports = ([mod('E4'), mod('E3Check')] + [mod(f'E3G{t}{c}') for t in ('1', '2') for c in range(nchunk)] +
           ['NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction'])
write('E3', imports,
      f'# The ε₃ field of the {s} capture certificate\n\n'
      f'`{s}Capture_eps3` is the `eps3` field of `{S}CaptureCertificate`, from the dense check\n'
      f'`{ns}_check` of `C̃ᵀ Ṽ - C̃ᵀ diag(dg + {Td}) C̃ / 2 ^ 40 - 4 π (1 - ε₃) Λ̃ - ν I` at the\n'
      f'center, its Gram rows and the norms of the K₆ certificate, through\n'
      f'`{s}Capture_eps3_of_center`.',
      asm, noncomp=True, opens=' PDE.Analysis.Matrix NavierStokes.Nonuniqueness Matrix')
print('E3 assembly written')
