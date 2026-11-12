#!/usr/bin/env python3
"""Lean modules of the K6 capture certificate and its field theorem.
Usage: capture-lean-k6.py SECTOR OUT REPO NSHARD NCHUNK
"""
# Lean modules of the K6 capture certificate (module style) from capture-k6 data.
import json, math, os, sys, shutil
sector, outd, repo = sys.argv[1:4]
k6d = outd
nshard, nchunk = int(sys.argv[4]), int(sys.argv[5])
s = sector; S = s.capitalize(); odd = s == 'odd'
M = json.load(open(f'{k6d}/{s}-meta.json')); C = json.load(open(f'{outd}/{s}-center.json'))
N, m, w = M['N'], M['m'], M['w']
P, tV, tW, sA, sC, cp, q, cg, cmu = M['P'], M['tV'], M['tW'], M['sA'], M['sC'], M['cp'], M['q'], M['cg'], M['cmu']
assert q == C['q']
ns, cap = f'{s}K6', f'{s}Cap'
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
moddir = os.path.join(repo, *pkg.split('.'))
datadir = os.path.join(repo, 'NavierStokes/Nonuniqueness/Ball/Data/CaptureCertificates')
DATA = '../../Data/CaptureCertificates'
for key in ('U', 'V', 't', 'Lz', 'dz', 'Lk', 'dk'):
    shutil.copy(f'{k6d}/{s}-{key}.hex', f'{datadir}/{s}-{key}.hex')
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
def mod(name): return f'{pkg}.{name}'
def write(name, imports, doc, body, meta=(), noncomp=False, opens=''):
    if meta:
        meta = list(dict.fromkeys(list(meta) + [x for x in imports
                                                 if 'Tactic' not in x and 'ComputedLiteral' not in x]))
    txt = HDR + ''.join(f'public import {x}\n' for x in imports)
    txt += ''.join(f'public meta import {x}\n' for x in meta)
    sec = 'noncomputable section' if noncomp else 'section'
    txt += f'\n/-!\n{doc}\n-/\n\n@[expose] public {sec}\n\nnamespace NavierStokes.Nonuniqueness.Ball\n\n'
    txt += f'open CAS.Numerics{opens}\n\n' + body
    txt += '\nend NavierStokes.Nonuniqueness.Ball\n'
    bad = [(i, line) for i, line in enumerate(txt.split('\n')) if len(line) > 100]
    for i, line in bad:
        print('LONG', name, i, len(line), line)
    assert not bad
    open(os.path.join(moddir, f'{name}.lean'), 'w').write(txt)
DATAIMP = ['CAS.Numerics.CompactRows', 'CAS.Numerics.Binary64']
for key, rows, mac in (('U', N, 'hex_lower_rows%'), ('V', m, 'hex_rows%')):
    write(f'K6{key}', DATAIMP, f'# The {"factor" if key == "U" else "product"} columns of the {s} K₆ certificate',
          f'/-- Stored rows `{key}` of the {s} K₆ certificate (`Data/CaptureCertificates/{s}-{key}.hex`). -/\n'
          f'def {ns}{key} : Binary64WordTree {rows} :=\n'
          f'  {mac} {w} {N} (include_str "{DATA}/{s}-{key}.hex")\n')
WL = max(abs(int(x)) for x in json.load(open(f'{k6d}/{s}-Lz.json'))['Lz'] +
         json.load(open(f'{k6d}/{s}-Lk.json'))['Lk'] + json.load(open(f'{k6d}/{s}-dz.json'))['dz'] +
         json.load(open(f'{k6d}/{s}-dk.json'))['dk']).bit_length() + 2
small = ''
for nm, key, rows, width, cols in (('T', 't', 1, 64, m), ('Lz', 'Lz', m, WL, m), ('Dz', 'dz', 1, WL, m),
                                   ('Lk', 'Lk', m, WL, m), ('Dk', 'dk', 1, WL, m)):
    small += (f'/-- Stored rows `{key}` of the {s} K₆ certificate. -/\n'
              f'def {ns}{nm} : Binary64WordTree {rows} :=\n'
              f'  hex_rows% {width} {cols} (include_str "{DATA}/{s}-{key}.hex")\n\n')
write('K6Small', DATAIMP, f'# The small tables of the {s} K₆ certificate', small)
params = dict(width=w, size=N, rank=N, matrixBits=M['mb'], factorBits=M['bL'],
              residualBits=M['rb'], scale=1, shift=M['b'], diagonalBound=1)
ptxt = '\n'.join(f'  {k} := {v}' for k, v in params.items())
body = (f'/-- The parameters of the packed LDLᵀ rows of the {s} K₆ certificate. -/\n'
        f'def {ns}Params : PackedLDLParams where\n{ptxt}\n\n'
        f'/-- The low-rank weights `t_j`. -/\n'
        f'def {ns}Tw (j : ℕ) : ℕ := Nat.sub (slot 64 j ({ns}T.getNat 0)) (slotBias 64)\n\n'
        f'/-- The eigenvector numerators. -/\n'
        f'def {ns}Cnum (k : Fin {N}) (j : Fin {m}) : ℤ := {s}EigenvectorNumerator k j\n\n'
        f'/-- The capture eigenvalue numerators `4095 n_j` on the grid `2 ^ (-{cmu})`. -/\n'
        f'def {ns}Lam (j : Fin {m}) : ℤ := {s}EigenvalueNumerator j * 4095\n\n'
        f'/-- The rows of `-c A + diag(g) + V diag(t) Vᵀ`. -/\n'
        f'def {ns}Mrow : ℕ → ℕ :=\n'
        f'  lowRankRow {w} {N} {m} {M["alpha"]} {M["c"]}\n    {cap}A.getNat {ns}V.getNat {ns}Tw {cap}G\n\n'
        f'/-- The unit diagonal of the factor. -/\n'
        f'def {ns}D (_ : ℕ) : ℕ := 1\n\n'
        f'/-- Entry `(i, k)` of the stored rows `{ns}Lz`, as a signed integer. -/\n'
        f'def {ns}Lzf (i k : Fin {m}) : ℤ := signedSlot {WL} k.val ({ns}Lz.getNat i.val)\n'
        f'/-- Entry `k` of the stored row `{ns}Dz`, as a natural number. -/\n'
        f'def {ns}Dzf (k : Fin {m}) : ℕ := Int.toNat (signedSlot {WL} k.val ({ns}Dz.getNat 0))\n'
        f'/-- Entry `(i, k)` of the stored rows `{ns}Lk`, as a signed integer. -/\n'
        f'def {ns}Lkf (i k : Fin {m}) : ℤ := signedSlot {WL} k.val ({ns}Lk.getNat i.val)\n'
        f'/-- Entry `k` of the stored row `{ns}Dk`, as a natural number. -/\n'
        f'def {ns}Dkf (k : Fin {m}) : ℕ := Int.toNat (signedSlot {WL} k.val ({ns}Dk.getNat 0))\n\n'
        f'/-- The {s} packed LDLᵀ parameters for {N} rows in {w}-bit slots satisfy the width,\nrank, and no-carry inequalities in `PackedLDLParams.valid`, before any row checks. -/\ntheorem {ns}Params_valid : {ns}Params.valid = true := by decide\n')
write('K6Params', [mod('A'), mod('K6U'), mod('K6V'), mod('K6Small'),
                   f'NavierStokes.Nonuniqueness.Ball.{S}EigenvectorData',
                   'CAS.Numerics.LowRankLDL'],
      f'# The parameters and rows of the {s} K₆ certificate', body)
bounds = [math.ceil(N * math.sqrt(k / nshard)) for k in range(nshard + 1)]
for k in range(nshard):
    a0, a1 = bounds[k], bounds[k + 1]
    write(f'K6Rows{k:02d}', [mod('K6Params'), 'CAS.Numerics.Tactic'],
          f'# Rows `{a0}` to `{a1 - 1}` of the {s} K₆ factor',
          f'/-- The {s} K₆ row checks hold at global rows `{a0} + i`, for local `i < {a1 - a0}`.\nEach check verifies matrix and factor guards, the triangular zero slots and unit\ndiagonal weight, and the guarded residual row of the shifted low-rank matrix. -/\ntheorem {ns}_rows_{k:02d} : ∀ i : Fin {a1 - a0},\n'
          f'    ldltRowCheck {ns}Params {ns}Mrow {ns}U.getNat {ns}D ({a0} + i.val) = true := by\n'
          f'  cega [fast, batch := {a1 - a0}]\n', meta=[mod('K6Params')])
ab, vb, T, G, BB, gb = M['bA'], M['bV'], M['T'], M['G'], M['BB'], M['gb']
chk = (f'/-- All {m} {s} product columns contain {N} signed slots of width {w} and pass the\n{vb}-bit guard, bounding every decoded slot by `slotBias {vb}` in absolute value. -/\ntheorem {ns}V_guard :\n    ∀ j : Fin {m}, signedGuardCheck {w} {vb} {N} ({ns}V.getNat j.val) = true := by\n'
       f'  cega [fast]\n\n'
       f'/-- Each of the {m} {s} nonnegative low-rank weights is at most `{T}` as an integer\nnumerator, before division by its binary scale. -/\ntheorem {ns}T_le : ∀ j : Fin {m}, {ns}Tw j.val ≤ {T} := by\n  cega [fast]\n\n'
       f'/-- Every one of the {N} {s} diagonal K₆ weight numerators is at most\n`{G}`. This integer table bound prevents carries in low-rank row combinations. -/\ntheorem {ns}G_le : ∀ i : Fin {N}, {cap}G i.val ≤ {G} := by\n  cega [fast, batch := 128]\n\n'
       f'/-- All {N} {s} mode exponents satisfy `p_a ≤ {C["PM"]}`. Thus the natural exponent\ndifferences in the packed frame multipliers agree with ordinary subtraction. -/\ntheorem {ns}Pexp_le : ∀ k : Fin {N}, {cap}P k ≤ {C["PM"]} := by\n  cega [fast, batch := 128]\n\n'
       f'/-- For every {s} row `l < {N}` and column `j < {m}`, rounding\n`Cnum l j * 2^(p_l)` right by {cg - sC} bits gives absolute integer numerator at most\n`{BB}`. The Boolean conjunction checks rounded integer coefficients. -/\ntheorem {ns}Cr_le : ∀ l : Fin {N},\n'
       f'    CAS.Numerics.natAll {m} (fun j ↦ if h : j < {m} then\n'
       f'      Nat.ble (roundShift {cg - sC} ({ns}Cnum l ⟨j, h⟩ * 2 ^ {cap}P l)).natAbs {BB}\n'
       f'        else true) = true := by\n'
       f'  cega [fast, batch := 64]\n\n'
       f'/-- The {m} {s} low-rank weights obey `Tw_j * Lam_j * (4*31416) ≤ 10000*2^({tW}+{cmu})`.\nHere `Lam_j / 2^{cmu}` is the capture eigenvalue; the inequality is checked in `ℤ`. -/\ntheorem {ns}T_weight : ∀ j : Fin {m}, ({ns}Tw j.val : ℤ) * {ns}Lam j * (4 * 31416) ≤\n'
       f'    10000 * 2 ^ ({tW} + {cmu}) := by\n  cega [fast]\n')
write('K6Checks', [mod('K6Params'), 'CAS.Numerics.Tactic',
                   'CAS.Numerics.TrigTable', 'CAS.Numerics.MatrixPositivity'],
      f'# Bound and guard checks of the {s} K₆ certificate', chk, meta=[mod('K6Params')])
cb = [round(m * c / nchunk) for c in range(nchunk + 1)]
def chunk_join(name):
    lines = ['fun j ↦ by']
    for c in range(nchunk - 1):
        lines.append(f'    rcases Nat.lt_or_ge j.val {cb[c + 1]} with h{c} | h{c}')
        prev = '(Nat.zero_le _)' if c == 0 else f'h{c - 1}'
        lines.append(f'    · exact {name}_{c} j {prev} h{c}')
    prev = '(Nat.zero_le _)' if nchunk == 1 else f'h{nchunk - 2}'
    lines.append(f'    exact {name}_{nchunk - 1} j {prev} j.isLt')
    return '\n'.join(lines)
vprop = (f'signedGuardCheck {w} {gb} {N} (productRow {w} {N} {M["alphav"]}\n'
         f'      (2 ^ ({sA} + {sC} - {tV})) {cap}A.getNat\n'
         f'      (roundedColumn {ns}Cnum (fun k ↦ {cap}P k) ({cp} + {q}) {sC} j)\n'
         f'      ({ns}V.getNat j.val)) = true')
for c in range(nchunk):
    write(f'K6VCheck{c}', [mod('K6Params'), 'CAS.Numerics.Tactic',
                           'PDE.Numerics.Certificates.CaptureCertificateChecks'],
          f'# The product check of the {s} K₆ certificate, columns `{cb[c]}` to `{cb[c + 1] - 1}`',
          f'/-- For {s} product columns `{cb[c]} ≤ j < {cb[c + 1]}` within `Fin {m}`, the packed\nproduct residual passes the {gb}-bit signed guard in {w}-bit slots. It combines\nthe rounded coefficient column with {N} center rows and subtracts the scaled product. -/\ntheorem {ns}V_check_{c} : ∀ j : Fin {m}, {cb[c]} ≤ j.val → j.val < {cb[c + 1]} →\n'
          f'    {vprop} := by\n  cega [fast, batch := {m}]\n', meta=[mod('K6Params')])
za, zb, ka, kb, sz, sk = M['za'], M['zb'], M['ka'], M['kb'], M['sz'], M['sk']
numbound = 99 if s == 'even' else 95
wz = (2 * N * (2 ** (numbound + C['PM'])) ** 2).bit_length() + 2
wk = (2 * N * 2 ** (2 * (vb - 1))).bit_length() + 2
Xz = f'(fun (i : Fin {m}) (k : Fin {N}) ↦ {ns}Cnum k i * 2 ^ {cap}P k)'
Yz = f'(fun (k : Fin {N}) (j : Fin {m}) ↦ {ns}Cnum k j * 2 ^ {cap}P k)'
Xk = f'(fun (i : Fin {m}) (k : Fin {N}) ↦ signedSlot {w} k.val ({ns}V.getNat i.val))'
Yk = f'(fun (k : Fin {N}) (j : Fin {m}) ↦ signedSlot {w} k.val ({ns}V.getNat j.val))'
gimp = [mod('K6Params'), 'CAS.Numerics.Tactic', 'CAS.Numerics.ComputedLiteral',
        'PDE.Numerics.Certificates.CaptureCertificateChecks']
for tag, wg, X, Y in (('z', wz, Xz, Yz), ('k', wk, Xk, Yk)):
    TT = 'Zeta' if tag == 'z' else 'Kappa'
    write(f'K6Gram{TT}Data', gimp, f'# The Gram rows `{tag}` of the {s} K₆ certificate',
          f'/-- The Gram rows, computed during elaboration. -/\n'
          f'def {ns}G{tag}Lit : ℕ := computed_nat% (packSlots ({wg} * {m}) {m} fun i ↦\n'
          f'  if h : i < {m} then packedMatMulRow {wg}\n'
          f'    {X}\n'
          f'    {Y} ⟨i, h⟩\n  else 0)\n\n'
          f'/-- Row `i` of the Gram rows. -/\n'
          f'def {ns}G{tag}Rows (i : ℕ) : ℕ := slot ({wg} * {m}) i {ns}G{tag}Lit\n', meta=[mod('K6Params')])
    for c in range(nchunk):
        write(f'K6Gram{TT}Rows{c}', [mod(f'K6Gram{TT}Data'), 'CAS.Numerics.Tactic'],
              f'# Gram rows `{cb[c]}` to `{cb[c + 1] - 1}` of the {s} K₆ certificate',
              f'/-- The {s} Gram rows `{cb[c]} ≤ i < {cb[c + 1]}` within `Fin {m}` equal their exact\npacked matrix products, in slots of {wg} bits. The zeta table uses columns\n`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/\ntheorem {ns}G{tag}Rows_eq_{c} : ∀ i : Fin {m}, {cb[c]} ≤ i.val → i.val < {cb[c + 1]} →\n'
              f'    {ns}G{tag}Rows i.val = packedMatMulRow {wg}\n'
              f'      {X}\n'
              f'      {Y} i := by\n'
              f'  cega [fast, batch := {m}]\n', meta=[mod(f'K6Gram{TT}Data')])
write('K6GramZetaCheck', [mod('K6GramZetaData'), 'CAS.Numerics.Tactic'],
      f'# The norm check of the {s} capture coefficients',
      f'/-- The {s} zeta Gram bound passes the dense LDLᵀ residual test at scale `2^{sz}`.\nIts integer matrix is `{za}^2 * 2^(2*({cp}+{q})) * I - {zb}^2 * Gz`; the check\nasserts diagonal dominance of the symmetrized factor residual at shift zero. -/\ntheorem {ns}zeta_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun _ ↦ 1)\n'
      f'    (fun i j ↦ signedSlot {wz} j.val ({ns}GzRows i.val))\n'
      f'    ({za} ^ 2) ({zb} ^ 2) (2 * ({cp} + {q}))) {ns}Lzf {ns}Dzf {sz} 0 = true := by\n'
      f'  cega [fast]\n', meta=[mod('K6GramZetaData')])
write('K6GramKappaCheck', [mod('K6GramKappaData'), 'CAS.Numerics.Tactic'],
      f'# The norm check of the scaled products of the {s} K₆ certificate',
      f'/-- The {s} kappa Gram bound passes the dense LDLᵀ residual test at scale `2^{sk}`.\nIts matrix is `{ka}^2 * 2^(2*{tV}) * diag(Lam^2) - {kb}^2 * 2^(2*{cmu}) * Gk`;\nthe check asserts symmetrized residual diagonal dominance at shift zero. -/\ntheorem {ns}kappa_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun j ↦ {ns}Lam j ^ 2)\n'
      f'    (fun i j ↦ signedSlot {wk} j.val ({ns}GkRows i.val))\n'
      f'    ({ka} ^ 2) ({kb} ^ 2 * 2 ^ (2 * {cmu})) (2 * {tV})) {ns}Lkf {ns}Dkf {sk} 0 = true := by\n'
      f'  cega [fast]\n', meta=[mod('K6GramKappaData')])
checks = (['K6Checks'] + [f'K6VCheck{c}' for c in range(nchunk)] +
          [f'K6Gram{TT}Rows{c}' for TT in ('Zeta', 'Kappa') for c in range(nchunk)] +
          ['K6GramZetaCheck', 'K6GramKappaCheck'])
json.dump(dict(bounds=bounds, WL=WL, wz=wz, wk=wk, checks=checks, cb=cb, nchunk=nchunk),
          open(f'{outd}/{s}-k6lean.json', 'w'))
print(s, 'K6 modules: rows', nshard, 'chunks', nchunk, 'WL', WL, 'wz', wz, 'wk', wk)
# ---------------------------------------------------------------- the K6 field
k6 = 'k6Even' if s == 'even' else 'k6Odd'
RP = f'ldltRowCheck {ns}Params {ns}Mrow {ns}U.getNat {ns}D i = true'
rows = [f'theorem {ns}_rows : ∀ i < {N},\n    {RP} := by',
        f'  have h0 : ∀ i < {bounds[1]},\n      {RP} :=\n'
        f'    forall_lt_of_forall_fin fun i ↦ by simpa using {ns}_rows_00 i']
for k in range(1, nshard):
    rows.append(f'  have h{k} : ∀ i < {bounds[k + 1]},\n      {RP} :=\n'
                f'    forall_lt_add_of_forall_fin h{k - 1} {ns}_rows_{k:02d}')
rows.append(f'  exact h{nshard - 1}')
rows = '\n'.join(rows)
fr = lambda x: str(x).replace('/', ' / ')
tauc, epsS, Phi, eta = fr(M['tauc']), fr(M['epsS']), fr(M['Phi']), fr(M['eta'])
asm = f"""/-- All rows of the {s} K₆ factor. -/
{rows}

/-- **The K₆ certificate at the center.** -/
theorem {ns}_of_center (S : Matrix (Fin {N}) (Fin {N}) ℝ) (e : Fin {N} → ℝ)
    (hS : PDE.Analysis.Matrix.BilinearBound
      (fun k l ↦ {cap}Sigma k * S k l * {cap}Sigma l - {cap}Center k l)
      ({epsS} : ℝ))
    (he : ∀ k, ({cap}G k.val : ℝ) / 2 ^ {P} ≤ (Frozen.{k6} : ℝ) * ({cap}Sigma k ^ 2 * e k))
    (x : Fin {N} → ℝ) :
    0 ≤ x ⬝ᵥ (((Frozen.{k6} : ℝ) • diagonal e - S + (S * {s}CaptureCoefficients) *
      diagonal (fun j ↦ ({s}CaptureEigenvalue j)⁻¹) * (S * {s}CaptureCoefficients)ᵀ) *ᵥ x) := by
  have hpi := eigenvectorNormalization_sq_le
  have hτ0 := eigenvectorNormalization_pos
  refine captureMatrix_nonneg_of_packedChecks {ns}Params S e {s}CaptureCoefficients
    {s}CaptureEigenvalue _ eigenvectorNormalization {ns}Cnum {ns}Lam (fun k ↦ {cap}P k)
    (c := 96)
    (cμ := {cmu}) (q := {q}) (Arow := {cap}A.getNat) (Vcol := {ns}V.getNat) (t := {ns}Tw)
    (g := {cap}G) (Urow := {ns}U.getNat) (d := {ns}D) (α := {M["alpha"]})
    (αv := {M["alphav"]}) (sA := {sA}) (sC := {sC}) (tV := {tV}) (tW := {tW})
    (gb := {M["gb"]}) (ab := {M["bA"]}) (vb := {M["bV"]}) (BB := {M["BB"]}) (T := {M["T"]})
    (G := {M["G"]}) (ζa := {za}) (ζb := {zb})
    (κa := {ka}) (κb := {kb})
    (wζ := {wz}) (wκ := {wk}) (sζ := {sz}) (sκ := {sk}) (Aζ := 2 ^ {numbound + C["PM"]})
    (Lζ := {ns}Lzf) (Lκ := {ns}Lkf) (dζ := {ns}Dzf) (dκ := {ns}Dkf)
    (τc := {tauc})
    (εS := {epsS}) (rowsζ := {ns}GzRows) (rowsκ := {ns}GkRows)
    (Φ := {Phi}) (η := {eta})
    hτ0 {s}CaptureCoefficients_eq_numerator {s}CaptureEigenvalue_eq_numerator
    (fun j ↦ mul_pos ({s}EigenvalueNumerator_pos j) (by norm_num))
    (by norm_num [Frozen.{k6}]) {ns}Params_valid (by decide)
    (by decide) {ns}_rows (forall_lt_of_forall_fin {cap}A_guard) (by decide)
    (forall_lt_of_forall_fin {ns}V_guard) (by decide) (forall_lt_of_forall_fin {ns}T_le)
    (forall_lt_of_forall_fin {ns}G_le) (by decide) (by decide) (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
    ({chunk_join(f'{ns}V_check')}) ?_ (by norm_num) ?_
    ?_ (by decide) ({chunk_join(f'{ns}GzRows_eq')}) (by decide) ({ns}zeta_check 0)
    (by decide) ({chunk_join(f'{ns}GkRows_eq')}) (by decide) ({ns}kappa_check 0) ?_
    hS he x
  · simp only [{ns}Params, slotBias_eq]; norm_num
  · intro j
    rw [{s}CaptureEigenvalue_eq_numerator]
    exact weight_le_of_check (mul_pos ({s}EigenvalueNumerator_pos j) (by norm_num))
      ({ns}T_weight j)
  · intro j l
    unfold roundedColumn
    split_ifs with hl
    · have := natAll_spec ({ns}Cr_le ⟨l, hl⟩) j.isLt
      simp only [j.isLt, dite_true, Nat.ble_eq] at this
      exact this
    · simp
  · simp only [{ns}Params, slotBias_eq]; norm_num
  · simp only [{ns}Params]; norm_num
  · intro k j
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have h1 := natAbs_{s}EigenvectorNumerator_le k j
    have h2 := {ns}Pexp_le k
    calc _ ≤ 2 ^ {numbound} * 2 ^ {C["PM"]} :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
      _ = 2 ^ {numbound + C["PM"]} := by norm_num
  · have h0 : (0 : ℝ) ≤ eigenvectorNormalization ^ 2 := sq_nonneg _
    nlinarith

/-- **The K₆ field of the {s} capture certificate.** -/
theorem {s}Capture_k6 : ∀ c : Fin {N} → ℝ, 0 ≤ c ⬝ᵥ
    (((Frozen.{k6} : ℝ) • diagonal (ballEnergyWeight {s}Root {s}TrialFunction) -
        ballShiftedMatrix {s}TrialFunction +
        (ballShiftedMatrix {s}TrialFunction * {s}CaptureCoefficients) *
          diagonal (fun j ↦ ({s}CaptureEigenvalue j)⁻¹) *
          (ballShiftedMatrix {s}TrialFunction * {s}CaptureCoefficients)ᵀ) *ᵥ c) :=
  {ns}_of_center _ _ {cap}Center_bound {cap}G_le
"""
imports = ([mod('K6Params'), mod('Center')] + [mod(f'K6Rows{k:02d}') for k in range(nshard)] +
           [mod(x) for x in checks] +
           ['NavierStokes.Nonuniqueness.Ball.CaptureCertificateInputs',
            'PDE.Numerics.Certificates.CaptureCertificateChecks'])
write('K6', imports,
      f'# The K₆ field of the {s} capture certificate\n\n'
      f'`{s}Capture_k6` is the `k6` field of `{S}CaptureCertificate`: the packed LDLᵀ rows of\n'
      f'`K₆ diag(e) - c + V diag(t) Vᵀ` at the center (`{ns}_rows`), the product and Gram checks and\n'
      f'the center bound `{cap}Center_bound`, through `captureMatrix_nonneg_of_packedChecks`.',
      asm, noncomp=True, opens=' NavierStokes.Nonuniqueness Matrix')
print('K6 assembly written')
