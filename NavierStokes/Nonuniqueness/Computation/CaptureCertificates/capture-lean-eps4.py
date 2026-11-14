#!/usr/bin/env python3
"""Lean modules of the eps4 capture certificate and its field theorem.
Usage: capture-lean-eps4.py SECTOR OUT REPO NCHUNK
"""
import json, math, os, sys
from fractions import Fraction as Fr
sector, outd, repo = sys.argv[1:4]
k6d = outd
nchunk = int(sys.argv[4])
s = sector; S = s.capitalize()
M = json.load(open(f'{k6d}/{s}-meta.json')); C = json.load(open(f'{outd}/{s}-center.json'))
E4 = json.load(open(f'{k6d}/{s}-e4num.json')); KL = json.load(open(f'{outd}/{s}-k6lean.json'))
Em = json.load(open(f'{outd}/{s}-emit.json'))
N, m, w, tV, cp, q, cmu = M['N'], M['m'], M['w'], M['tV'], M['cp'], M['q'], M['cmu']
PM = C['PM']
el, ei, eh, EN = E4['el'], E4['ei'], E4['eh'], E4['EN']
Ls, ds, s2 = E4['L4'], E4['d4'], E4['s2']
nun, nud, epsn, epsd, thn, thd = E4['nun'], E4['nud'], E4['epsn'], E4['epsd'], E4['thn'], E4['thd']
sl, si, se = E4['sl'], E4['si'], E4['se']
ns, nk, cap = f'{s}E4', f'{s}K6', f'{s}Cap'
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
moddir = os.path.join(repo, *pkg.split('.'))
datadir = os.path.join(repo, 'NavierStokes/Nonuniqueness/Ball/Data/CaptureCertificates')
DATA = '../../Data/CaptureCertificates'
HDR = open(os.path.join(os.path.dirname(__file__), 'hdr.txt')).read() if False else '''/-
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
numbound = 99 if s == 'even' else 95
LB = cmu + (4 if s == 'even' else 6)
CB = numbound + PM
Wv = 2 + max(max(abs(x) for x in el), max(ei), max(abs(x) for x in eh)).bit_length()
BE = 2 ** (Wv - 1)
BVv = 2 ** (M['bV'] - 1)
R = se + (cp + q) + cmu
sh = R - tV
wg = (2 * N * (BE * 2 ** CB) * 2 ** CB).bit_length() + 1
w1 = (2 * N * (BE * BVv) * BVv).bit_length() + 1
w2 = (2 * N * (BE * BE * BVv) * 2 ** CB).bit_length() + 1
w3 = (2 * N * (BE * BE ** 2 * 2 ** CB) * 2 ** CB).bit_length() + 1
WL = max(abs(x) for x in Ls + ds).bit_length() + 2
import capture_hex
capture_hex.write_rows(f'{datadir}/{s}-e4-ei.hex', [ei])
capture_hex.write_rows(f'{datadir}/{s}-e4-L.hex', [Ls[i * m:(i + 1) * m] for i in range(m)])
capture_hex.write_rows(f'{datadir}/{s}-e4-d.hex', [ds])
DI = ['CAS.Numerics.CompactRows', 'CAS.Numerics.Binary64']
body = (f'/-- The inverse energy weights `ei_k ≥ 2 ^ {sl + si} / el_k`. -/\n'
        f'def {ns}TI : Binary64WordTree 1 :=\n'
        f'  hex_rows% {Wv} {N} (include_str "{DATA}/{s}-e4-ei.hex")\n\n'
        f'/-- The factor of the dense check. -/\n'
        f'def {ns}L4 : Binary64WordTree {m} :=\n'
        f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-e4-L.hex")\n\n'
        f'/-- The diagonal of the dense check. -/\n'
        f'def {ns}D4 : Binary64WordTree 1 :=\n'
        f'  hex_rows% {WL} {m} (include_str "{DATA}/{s}-e4-d.hex")\n\n'
        f'def {ns}El (k : Fin {N}) : ℤ := ({cap}El k : ℤ)\n'
        f'def {ns}Ei (k : Fin {N}) : ℤ := signedSlot {Wv} k.val ({ns}TI.getNat 0)\n'
        f'def {ns}Eh (k : Fin {N}) : ℤ := ({cap}Eh k : ℤ)\n'
        f'def {ns}Lf (i k : Fin {m}) : ℤ := signedSlot {WL} k.val ({ns}L4.getNat i.val)\n'
        f'def {ns}Df (k : Fin {m}) : ℕ := Int.toNat (signedSlot {WL} k.val ({ns}D4.getNat 0))\n')
write('E4Data', [mod('K6Params')] + DI, f'# The data of the {s} residual certificate', body)
Ctf = f'(fun (k : Fin {N}) (j : Fin {m}) ↦ {nk}Cnum k j * 2 ^ {cap}P k)'
Vtf = f'(fun (k : Fin {N}) (j : Fin {m}) ↦ signedSlot {w} k.val ({nk}V.getNat j.val))'
XE = f'(fun (i : Fin {m}) (k : Fin {N}) ↦ {ns}El k * ({nk}Cnum k i * 2 ^ {cap}P k))'
X1 = f'(fun (i : Fin {m}) (k : Fin {N}) ↦ {ns}Ei k * signedSlot {w} k.val ({nk}V.getNat i.val))'
X2 = (f'(fun (i : Fin {m}) (k : Fin {N}) ↦\n      {ns}Ei k * {ns}Eh k * signedSlot {w} k.val ({nk}V.getNat i.val))')
X3 = (f'(fun (i : Fin {m}) (k : Fin {N}) ↦\n      {ns}Ei k * {ns}Eh k ^ 2 * ({nk}Cnum k i * 2 ^ {cap}P k))')
grams = [('GE', wg, XE, Ctf), ('G1', w1, X1, Vtf), ('G2', w2, X2, Ctf), ('G3', w3, X3, Ctf)]
GI = [mod('E4Data'), 'CAS.Numerics.Tactic', 'CAS.Numerics.ComputedLiteral',
      'PDE.Numerics.Certificates.ResidualCertificateChecks', 'PDE.Numerics.Certificates.CaptureCertificateChecks',
      mod('K6Params'), mod('Tables'), mod('A'), mod('K6U'), mod('K6V'), mod('K6Small'),
      f'NavierStokes.Nonuniqueness.Ball.{S}EigenvectorData',
      'CAS.Numerics.PackedLinearAlgebra', 'CAS.Numerics.PackedSlots']
for tag, wgt, X, Y in grams:
    write(f'E4Data{tag}', GI, f'# The Gram rows `{tag}` of the {s} residual certificate',
          f'/-- The Gram rows, computed during elaboration. -/\n'
          f'def {ns}{tag}Lit : ℕ := computed_nat% (packSlots ({wgt} * {m}) {m} fun i ↦\n'
          f'  if h : i < {m} then packedMatMulRow {wgt}\n    {X}\n    {Y} ⟨i, h⟩\n  else 0)\n\n'
          f'/-- Row `i` of the Gram rows. -/\n'
          f'def {ns}{tag}Rows (i : ℕ) : ℕ := slot ({wgt} * {m}) i {ns}{tag}Lit\n', meta=True)
cb = [round(m * c / nchunk) for c in range(nchunk + 1)]
for tag, wgt, X, Y in grams:
    for c in range(nchunk):
        write(f'E4{tag}{c}', [mod(f'E4Data{tag}')] + GI, f'# Gram rows `{tag}` `{cb[c]}` to `{cb[c + 1] - 1}`',
              f'/-- The {s} residual Gram table {tag} equals its exact packed product on global rows\n`{cb[c]} ≤ i < {cb[c + 1]}` within `Fin {m}`, in {wgt}-bit slots. The four tables are\n`GE=Cᵀ diag(El) C`, `G1=Vᵀ diag(Ei) V`, `G2=Vᵀ diag(Ei*Eh) C`, and\n`G3=Cᵀ diag(Ei*Eh^2) C`, using integer columns `C=Cnum*2^p` and decoded `V`. -/\ntheorem {ns}{tag}Rows_eq_{c} : ∀ i : Fin {m}, {cb[c]} ≤ i.val → i.val < {cb[c + 1]} →\n'
              f'    {ns}{tag}Rows i.val = packedMatMulRow {wgt}\n    {X}\n    {Y} i := by\n'
              f'  cega [fast, batch := {m}]\n', meta=True)
P_GE = f'(fun i j ↦ signedSlot {wg} j.val ({ns}GERows i.val))'
P_HR = (f'(residualGram (fun i j ↦ signedSlot {w1} j.val ({ns}G1Rows i.val))\n'
        f'      (fun i j ↦ signedSlot {w2} j.val ({ns}G2Rows i.val))\n'
        f'      (fun i j ↦ signedSlot {w3} j.val ({ns}G3Rows i.val)) {nk}Lam\n'
        f'      ({se} + ({cp} + {q}) + {cmu} - {tV}))')
chk = (f'set_option maxHeartbeats 1000000 in\n'
       f'-- The elaboration of the dense check of an `m × m` integer matrix with entries of about\n'
       f'-- `{2 * s2}` bits needs more than the default heartbeats.\n'
       f'/-- The {s} ε₄ matrix passes the dense LDLᵀ residual test at scale `2^{s2}` and shift\nzero. It is the displayed integer combination of `Λ GE Λ`, the weighted residual\nGram matrix, and `Λ^2`, encoding ε=`{epsn}/{epsd}`, θ=`{thn}/{thd}`, and\nmargin `{nun}/{nud}`; `Λ = diag(Lam)` uses numerator entries. -/\ntheorem {ns}_check : ∀ _i : Fin 1, ldltCheck (residualCertMatrix\n    {P_GE}\n    {P_HR} {nk}Lam\n'
       f'    ({epsn} ^ 2 * {thd} * {nud} * 2 ^ ({si} + 2 * ({se} + ({cp} + {q}) + {cmu})))\n'
       f'    ({epsd} ^ 2 * ({thd} + {thn}) * {nud} * 2 ^ (2 * {cmu} + {sl} + 2 * ({cp} + {q})))\n'
       f'    ({epsd} ^ 2 * {thd} * {nun} * 2 ^ ({sl} + 2 * ({cp} + {q}) + {si} +\n'
       f'      2 * ({se} + ({cp} + {q}) + {cmu}))))\n'
       f'    {ns}Lf {ns}Df {s2} 0 = true := by\n  cega [fast]\n\n'
       f'/-- At all {N} {s} modes, the lower-energy integer is positive and its product with\nthe inverse-energy integer is at least `2^{sl + si}`. The inverse numerator is at\nmost `{max(ei)}`; these are grid inequalities before conversion to real reciprocals. -/\ntheorem {ns}_inv : ∀ k : Fin {N}, 0 < {ns}El k ∧ 2 ^ {sl + si} ≤ {ns}Ei k * {ns}El k ∧\n'
       f'    {ns}Ei k ≤ {max(ei)} := by\n  cega [fast, batch := 128]\n\n'
       f'/-- The lower-energy, inverse-energy, and approximate-energy integers at all {N}\n{s} modes have absolute value at most `2^{Wv - 1}`. These are the slot-fit bounds\nfor the packed residual Gram products. -/\ntheorem {ns}_bounds : ∀ k : Fin {N}, ({ns}El k).natAbs ≤ 2 ^ {Wv - 1} ∧\n'
       f'    ({ns}Ei k).natAbs ≤ 2 ^ {Wv - 1} ∧ ({ns}Eh k).natAbs ≤ 2 ^ {Wv - 1} := by\n'
       f'  cega [fast, batch := 128]\n')
write('E4Check', [mod(f'E4Data{t}') for t, _, _, _ in grams] + GI, f'# The dense check of the {s} residual certificate',
      chk, meta=True)
json.dump(dict(wg=wg, w1=w1, w2=w2, w3=w3, WL=WL, Wv=Wv, cb=cb, nchunk=nchunk, CB=CB, LB=LB),
          open(f'{outd}/{s}-e4lean.json', 'w'))
print(s, 'E4 modules written', dict(wg=wg, w1=w1, w2=w2, w3=w3, WL=WL, Wv=Wv))

# ---------------------------------------------------------------- the eps4 field
def chunk_join(name):
    lines = ['fun j ↦ by']
    for c in range(nchunk - 1):
        lines.append(f'    rcases Nat.lt_or_ge j.val {cb[c + 1]} with h{c} | h{c}')
        prev = '(Nat.zero_le _)' if c == 0 else f'h{c - 1}'
        lines.append(f'    · exact {name}_{c} j {prev} h{c}')
    lines.append(f'    exact {name}_{nchunk - 1} j {"h" + str(nchunk - 2) if nchunk > 1 else "(Nat.zero_le _)"} j.isLt')
    return '\n'.join(lines)
KL = json.load(open(f'{outd}/{s}-k6lean.json'))
kcb, knch = KL['cb'], KL['nchunk']
def kjoin(name):
    lines = ['fun j ↦ by']
    for c in range(knch - 1):
        lines.append(f'    rcases Nat.lt_or_ge j.val {kcb[c + 1]} with h{c} | h{c}')
        prev = '(Nat.zero_le _)' if c == 0 else f'h{c - 1}'
        lines.append(f'    · exact {name}_{c} j {prev} h{c}')
    lines.append(f'    exact {name}_{knch - 1} j {"h" + str(knch - 2) if knch > 1 else "(Nat.zero_le _)"} j.isLt')
    return '\n'.join(lines)
wz = KL['wz']
fr = lambda x: str(x).replace('/', ' / ')
epsS, Phi, eta = fr(M['epsS']), fr(M['Phi']), fr(M['eta'])
eps4 = 'eps4Even' if s == 'even' else 'eps4Odd'
mulo_n, mulo_d = (44, 100) if s == 'even' else (46, 100)
asm = f"""/-- Dividing the {s} capture coefficient by its mode scale gives exactly
`(Cnum l j * 2^(p_l)) / 2^({cp}+{q})` in `ℝ`, for all {N} modes and {m} columns.
The mode scale itself uses an integer exponent difference, not natural subtraction. -/
theorem {ns}_coeff (l : Fin {N}) (j : Fin {m}) :
    {s}EigenvectorMatrix l j / {cap}Sigma l =
      (({nk}Cnum l j * 2 ^ {cap}P l : ℤ) : ℝ) / 2 ^ ({cp} + {q}) := by
  rw [show ((2 : ℝ) ^ ({cp} + {q})) = 2 ^ {cp} * 2 ^ {q} from pow_add _ _ _]
  simp only [{s}EigenvectorMatrix, Matrix.of_apply, {s}Eigenvectors,
    cast_binaryGridToRat_ninetySix, {cap}Sigma, {nk}Cnum]
  push_cast
  field_simp

/-- All {N} by {m} {s} scaled coefficient numerators `Cnum * 2^p` have absolute value
at most `2^{CB}`. The bound concerns integers before division by the coefficient scale. -/
theorem {ns}_Ct_le (k : Fin {N}) (j : Fin {m}) :
    ({nk}Cnum k j * 2 ^ {cap}P k).natAbs ≤ 2 ^ {CB} := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have h1 := natAbs_{s}EigenvectorNumerator_le k j
  have h2 := {nk}Pexp_le k
  calc _ ≤ 2 ^ {numbound} * 2 ^ {PM} :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ {CB} := by norm_num

/-- Every signed {w}-bit slot of the {m} {s} product columns, at rows below {N}, has
absolute value at most `slotBias {M["bV"]}`. This is the decoded integer consequence
of the product-column guard. -/
theorem {ns}_Vt_le (k : Fin {N}) (j : Fin {m}) :
    (signedSlot {w} k.val ({nk}V.getNat j.val)).natAbs ≤ slotBias {M["bV"]} :=
  natAbs_signedSlot_le_of_signedGuardCheck (by decide) ({nk}V_guard j) k.isLt

set_option exponentiation.threshold 4096 in
/-- **The ε₄ field of the {s} capture certificate.** -/
theorem {s}Capture_eps4 (b : Fin {m} → ℝ) :
    ∑ k, (∑ j, ballResidualMatrix {s}Root {s}TrialFunction {s}CaptureCoefficients
        {s}CaptureEigenvalue k j * (b j / {s}CaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight {s}Root {s}TrialFunction k ≤
      (Frozen.{eps4} : ℝ) ^ 2 * ∑ k, ballEnergyWeight {s}Root {s}TrialFunction k *
        ({s}CaptureCoefficients *ᵥ b) k ^ 2 := by
  have hζ' := sum_sq_le_of_gramCheck (c := {cp} + {q}) (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    (signedSlot_eq_gram_of_rows _ _ {ns}_Ct_le {ns}_Ct_le (w := {wz}) (by norm_num)
      ({kjoin(f'{nk}GzRows_eq')})) (by decide) ({nk}zeta_check 0)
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
    ({kjoin(f'{nk}V_check')})
    (η := {eta}) (Φ := {Phi})
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hcert' := residual_cert_of_check (fun (k : Fin {N}) (j : Fin {m}) ↦
      signedSlot {w} k.val ({nk}V.getNat j.val)) (fun k j ↦ {nk}Cnum k j * 2 ^ {cap}P k)
    {nk}Lam {ns}Eh {ns}El {ns}Ei (tV := {tV}) (cg := {cp} + {q}) (c := {cmu}) (se := {se})
    (sl := {sl}) (si := {si}) (by decide) (εn := {epsn}) (εd := {epsd}) (θn := {thn})
    (θd := {thd}) (νn := {nun}) (νd := {nud}) (by decide) (by decide) (by decide)
    (fun j ↦ mul_pos ({s}EigenvalueNumerator_pos j) (by norm_num))
    (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul ({ns}_bounds k).1 ({ns}_Ct_le k i))
      {ns}_Ct_le (w := {wg}) (by norm_num) ({chunk_join(f'{ns}GERows_eq')}))
    (residualGram_eq _
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul ({ns}_bounds k).2.1 ({ns}_Vt_le k i))
        {ns}_Vt_le (w := {w1}) (by simp only [slotBias_eq]; norm_num)
        ({chunk_join(f'{ns}G1Rows_eq')}))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.mul_le_mul (Nat.mul_le_mul ({ns}_bounds k).2.1 ({ns}_bounds k).2.2)
            ({ns}_Vt_le k i))
        {ns}_Ct_le (w := {w2}) (by simp only [slotBias_eq]; norm_num)
        ({chunk_join(f'{ns}G2Rows_eq')}))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul ({ns}_bounds k).2.1
            (Nat.pow_le_pow_left ({ns}_bounds k).2.2 2)) ({ns}_Ct_le k i))
        {ns}_Ct_le (w := {w3}) (by norm_num) ({chunk_join(f'{ns}G3Rows_eq')})))
    ({ns}_check 0)
  refine {s}Capture_eps4_of_center (σ := {cap}Sigma) (a := {cap}Center)
    (elo := fun k ↦ ({ns}El k : ℝ) / 2 ^ {sl}) (einv := fun k ↦ ({ns}Ei k : ℝ) / 2 ^ {si})
    (ehat := fun k ↦ ({ns}Eh k : ℝ) / 2 ^ {se})
    (V := fun k j ↦ (signedSlot {w} k.val ({nk}V.getNat j.val) : ℝ) / 2 ^ {tV})
    (θ := ({thn} : ℝ) / {thd}) (ζ := ({M["za"]} : ℝ) / {M["zb"]}) (Φ := {Phi})
    (εe := {EN} / 2 ^ 60) (μlo := {mulo_n} / {mulo_d}) (emax := ({max(ei)} : ℝ) / 2 ^ {si})
    (ν := ({nun} : ℝ) / {nud})
    (fun k ↦ by simp [{cap}Sigma]) {cap}Center_bound (by positivity) ?_ (by norm_num) ?_
    ?_ ?_ ?_ ?_ (by positivity) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ b
  · intro v
    simp only [{ns}_coeff]
    simpa using hζ' v
  · simp only [{ns}_coeff, {cap}Center]
    simpa using hΦ'
  · intro k
    have e : (({ns}El k : ℤ) : ℝ) = ({cap}El k : ℝ) := Int.cast_natCast _
    rw [e]
    exact {cap}El_le k
  · intro k; have := ({ns}_inv k).1; positivity
  · intro k
    have h := ({ns}_inv k).2.1
    have h' : ((2 : ℝ) ^ {sl + si}) ≤ ({ns}Ei k : ℝ) * {ns}El k := by exact_mod_cast h
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul, ← pow_add]
    exact h'
  · intro k
    have h := ({ns}_inv k).2.2
    have h' : ({ns}Ei k : ℝ) ≤ {max(ei)} := by exact_mod_cast h
    exact div_le_div_of_nonneg_right h' (by positivity)
  · intro k
    have e : (({ns}Eh k : ℤ) : ℝ) = ({cap}Eh k : ℝ) := Int.cast_natCast _
    rw [e]
    exact {cap}Eh_abs k
  · exact {s}CaptureEigenvalue_ge
  · norm_num
  · intro b'
    have h := hcert' b'
    simp only [{ns}_coeff, {s}CaptureEigenvalue_eq_numerator]
    simpa [Frozen.{eps4}, {nk}Lam] using h
"""
imports = ([mod('K6'), mod('E4Check')] + [mod(f'E4{t}{c}') for t, _, _, _ in grams for c in range(nchunk)] +
           ['NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction'])
write('E4', imports,
      f'# The ε₄ field of the {s} capture certificate\n\n'
      f'`{s}Capture_eps4` is the `eps4` field of `{S}CaptureCertificate`, from the dense check\n'
      f'`{ns}_check` of the residual certificate at the center, its Gram rows and the energy\n'
      f'weights `{cap}El_le`, `{cap}Eh_abs`, through `{s}Capture_eps4_of_center`.',
      asm, noncomp=True, opens=' PDE.Analysis.Matrix NavierStokes.Nonuniqueness Matrix')
print('E4 assembly written')
