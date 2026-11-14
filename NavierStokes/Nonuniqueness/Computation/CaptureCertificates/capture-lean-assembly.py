#!/usr/bin/env python3
"""The center assembly module Center.lean of a sector: the bilinear bound of the scaled shifted
compensation matrix about its center. Usage: capture-lean-assembly.py SECTOR OUT REPO
"""
import json, os, sys
from fractions import Fraction as Fr
sector, outd, repo = sys.argv[1:4]
k6d = outd
S = sector.capitalize(); s = sector; odd = s == 'odd'
N, G = (1257, 96) if s == 'even' else (1260, 95)
C = json.load(open(f'{outd}/{s}-center.json')); K = json.load(open(f'{k6d}/{s}-meta.json'))
Em = json.load(open(f'{outd}/{s}-emit.json'))
q, PM, K0, Td, bA, Dmax = C['q'], C['PM'], C['K0'], C['Td'], K['bA'], Em['Dmax']
cw, MW, DW = K['w'], Em['MW'], Em['DW']
fr = lambda x: str(x).replace('/', ' / ')
X0, X1, X2 = fr(C['X0']), fr(C['X1']), fr(C['X2'])
epsS = fr(K['epsS'])
ns = f'{s}Cap'
K6N = 1089 if s == 'even' else 1113
PK = K['P']
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
RM = f'{s}RadialMode'
MG, AM = f'{s}NodeMag', f'{s}Amp'
txt = f'''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import {pkg}.MassAll
public import {pkg}.Modes
public import {pkg}.CenterAll
public import NavierStokes.Nonuniqueness.Ball.CaptureCenter
public import NavierStokes.Nonuniqueness.Ball.CaptureCenterInputs
public import NavierStokes.Nonuniqueness.Ball.CaptureTableBounds
public import NavierStokes.Nonuniqueness.Ball.{S}Capture

/-!
# The {s} center within its bilinear bound

`{ns}Center_bound`: the scaled shifted compensation matrix `σ (A + δ_Q M) σ` of the {s} trial
family is within the bilinear bound `{epsS}` of the center `{ns}Center`, from
the certified
entries of `{s}Q_mem` (four envelopes), the block checks of the center (`{ns}Center_all`), the
frame scales and squared norms of the modes (`{ns}Modes`, `{ns}Mass_all`) and the weight norms
(`{ns}Sum0`, `{ns}Sum1`, `{ns}Sum2`), through
`bilinearBound_shifted_sub_center`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix PDE.Fluid.Stokes.Ball Finset Real

/-- Each of the {N} {s} center rows occupies {N} slots of {cw} bits and passes the
{bA}-bit signed guard. This bounds decoded integer entries by `slotBias {bA}` before
conversion to the real center scale. -/
theorem {ns}A_guard :
    ∀ i : Fin {N}, signedGuardCheck {cw} {bA} {N} ({ns}A.getNat i.val) = true := by
  cega [fast, batch := 64]

/-- The checks of mode `a`, unfolded. -/
theorem {ns}ModeOk_spec (a : Fin {N}) :
    ({"a = 0 ∨ " if odd else ""}rhoCheck ({RM} a).kind ({RM} a).numerator ({ns}R a) 62 50 = true) ∧
      {ns}P a ≤ {PM} ∧ {ns}R a * 2 ^ ({PM} - {ns}P a) < 2 ^ {MW} ∧ {ns}Dg a < 2 ^ {DW} ∧
      {ns}Dg a ≤ {Dmax} ∧ {Td} ≤ {ns}Dg a ∧
      ({ns}Dg a - {Td}) * 5000 * 2 ^ (2 * {ns}P a) ≤ 2 ^ (2 * {q}) * {ns}Mlo a ∧
      2 ^ (2 * {q}) * {ns}Mhi a ≤ ({ns}Dg a + {Td}) * 5000 * 2 ^ (2 * {ns}P a) ∧
      {ns}G a * (2500 * 200) * 2 ^ 178 * 2 ^ (2 * {ns}P a) ≤
        {K6N} * 2 ^ (2 * {q} + {PK}) * {ns}Elo a ∧
      {ns}El a * (1 * 200) * 2 ^ 178 * 2 ^ (2 * {ns}P a) ≤
        1 * 2 ^ (2 * {q} + 40) * {ns}Elo a ∧
      2 ^ (2 * {q} + 60) * {ns}Ehi a ≤
        ({ns}Eh a * 2 ^ 20 + {Em["EN"]}) * 200 * 2 ^ 178 * 2 ^ (2 * {ns}P a) ∧
      {Em["EN"]} ≤ {ns}Eh a * 2 ^ 20 ∧
      ({ns}Eh a * 2 ^ 20 - {Em["EN"]}) * (1 * 200) * 2 ^ 178 * 2 ^ (2 * {ns}P a) ≤
        1 * 2 ^ (2 * {q} + 60) * {ns}Elo a := by
  have h := {ns}Modes a
  simp only [{ns}ModeOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq{",\n    Bool.or_eq_true, beq_iff_eq" if odd else ""}] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨{"h1.imp_left Fin.ext" if odd else "h1"}, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
'''

GO = 'oddGroupOf' if odd else 'evenGroupOf'
QE, QM, QA = f'{s}QEntry', f'{s}QMag', f'{s}QAmp'
RT, TF, RHO = f'{s}Root', f'{s}TrialFunction', f'{s}Rho'
if odd:
    root_mem = f"""  rcases eq_or_ne a 0 with rfl | ha
  · have hn := (oddRadialMode_spec 0).2.2.2 rfl
    rw [oddRoot_zero, hn]
    norm_num
  · exact root_bounds ((oddRadialMode_spec a).2.2.1 ha).2 (abs_oddRoot_sub_numerator_lt ha)"""
    T_ = json.load(open(f'{outd}/{s}-tables.json'))
    mlo0, mhi0 = T_['mlo'][0], T_['mhi'][0]
    mass_mem = f"""  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : {ns}Mlo ((0 : Fin {N}) : ℕ) = {mlo0} := by cega [fast]
    have h1 : {ns}Mhi ((0 : Fin {N}) : ℕ) = {mhi0} := by cega [fast]
    rw [ballMassMatrix_oddTrialFunction_zero, h0, h1]
    have := Real.pi_gt_d20
    have := Real.pi_lt_d20
    constructor <;> norm_num <;> linarith
  · have h := {ns}Mass_all a a.isLt
    have hv : a.val ≠ 0 := fun h' ↦ ha (Fin.ext h')
    exact oddMass_mem ha (h.resolve_left hv)"""
else:
    root_mem = f"""  exact root_bounds (evenRadialMode_spec a).2.2.2 (abs_evenRoot_sub_numerator_lt a)"""
    mass_mem = f"""  exact evenMass_mem ({ns}Mass_all a a.isLt)"""
main_txt = f"""
/-- The root of mode `a` lies in its root interval. -/
theorem {ns}Root_mem (a : Fin {N}) : 0 ≤ {RT} a ∧
    ((({RM} a).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 ≤ {RT} a ∧
      {RT} a ≤ ((({RM} a).numerator : ℝ) + 1) / 2 ^ 64 := by
{root_mem}

/-- The squared norm of mode `a` against its tabulated bounds. -/
theorem {ns}Mass_mem (a : Fin {N}) :
    ({ns}Mlo a : ℝ) / 2 ^ 40 ≤ ballMassMatrix {TF} a a ∧
      ballMassMatrix {TF} a a ≤ ({ns}Mhi a : ℝ) / 2 ^ 40 := by
{mass_mem}

/-- The diagonal mass shift `dg_a` within `{Td} / 2 ^ 40` of `δ_Q σ_a² M_aa`. -/
theorem {ns}MassShift (a : Fin {N}) :
    |(Frozen.deltaQ : ℝ) * {ns}Sigma a ^ 2 * ballMassMatrix {TF} a a -
      ({ns}Dg a : ℝ) / 2 ^ 40| ≤ ({Td} : ℝ) / 2 ^ 40 := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := {ns}ModeOk_spec a
  obtain ⟨hlo, hhi⟩ := {ns}Mass_mem a
  exact abs_massShift_sub_le h6 hlo hhi h7 h8

/-- The K₆ weights below `2 ^ {PK} K₆ σ² e`. -/
theorem {ns}G_le (a : Fin {N}) : ({ns}G a : ℝ) / 2 ^ {PK} ≤
    (Frozen.k6{S} : ℝ) * ({ns}Sigma a ^ 2 * ballEnergyWeight {RT} {TF} a) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := {ns}ModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := {ns}Root_mem a
  obtain ⟨hlo, -⟩ := {ns}Mass_mem a
  have h := energy_ge_of_check (cn := {K6N}) (cd := 2500) (s := {PK}) (by norm_num) hαlo hlo h9
  rw [show (Frozen.k6{S} : ℝ) = ({K6N} : ℕ) / (2500 : ℕ) by norm_num [Frozen.k6{S}]]
  exact h

/-- The lower energy weights of the residual certificate. -/
theorem {ns}El_le (a : Fin {N}) : ({ns}El a : ℝ) / 2 ^ 40 ≤
    {ns}Sigma a ^ 2 * ballEnergyWeight {RT} {TF} a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := {ns}ModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := {ns}Root_mem a
  obtain ⟨hlo, -⟩ := {ns}Mass_mem a
  have h := energy_ge_of_check (cn := 1) (cd := 1) (s := 40) (by norm_num) hαlo hlo h10
  rw [Nat.cast_one, div_one, one_mul] at h
  exact h

/-- The energy weights of the residual certificate within `{Em["EN"]} / 2 ^ 60`. -/
theorem {ns}Eh_abs (a : Fin {N}) :
    |{ns}Sigma a ^ 2 * ballEnergyWeight {RT} {TF} a -
      ({ns}Eh a : ℝ) / 2 ^ 40| ≤ ({Em["EN"]} : ℝ) / 2 ^ 60 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := {ns}ModeOk_spec a
  obtain ⟨hα0, hαlo, hαhi⟩ := {ns}Root_mem a
  obtain ⟨hlo, hhi⟩ := {ns}Mass_mem a
  have hM0 : (0 : ℝ) ≤ ballMassMatrix {TF} a a := le_trans (by positivity) hlo
  have hu := energy_le_of_check (s := 60) hα0 hαhi hM0 hhi h11
  have hl := energy_ge_of_check (cn := 1) (cd := 1) (s := 60) (by norm_num) hαlo hlo h13
  have hEN : (({ns}Eh a * 2 ^ 20 - {Em["EN"]} : ℕ) : ℝ) =
      ({ns}Eh a : ℝ) * 2 ^ 20 - {Em["EN"]} := by
    rw [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  rw [hEN, Nat.cast_one, div_one, one_mul] at hl
  unfold ballEnergyWeight {ns}Sigma
  have e1 := sub_div_two_pow_sixty ({ns}Eh a : ℝ) {Em["EN"]}
  have e2 := add_div_two_pow_sixty ({ns}Eh a : ℝ) {Em["EN"]}
  rw [abs_le]
  constructor <;> linarith
"""
txt += main_txt

if odd:
    rho_rel = f"""  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · have hr : {ns}R ((0 : Fin {N}) : ℕ) = {T_['r'][0]} := by cega [fast]
    rw [oddRho_zero, hr]
    have hp := Real.pi_gt_d20
    have hp' := Real.pi_lt_d20
    refine abs_sub_le_of_sq_mem (Real.sqrt_nonneg _) (by positivity) (by positivity)
      (by norm_num) ?_ ?_ <;> rw [Real.sq_sqrt (by positivity)] <;> norm_num <;> linarith
  · obtain ⟨h1, -⟩ := {ns}ModeOk_spec a
    exact abs_oddRho_sub_le ha (by norm_num) (h1.resolve_left ha)"""
else:
    rho_rel = f"""  intro a
  exact abs_evenRho_sub_le (by norm_num) ({ns}ModeOk_spec a).1"""
main2_txt = f"""
/-- The frame scales within relative `2 ^ (-50)` of their tabulated approximations. -/
theorem {ns}Rho_rel : ∀ a : Fin {N},
    |{RHO} a - ({ns}R a : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 50 * (({ns}R a : ℝ) / 2 ^ 62) := by
{rho_rel}

/-- The multipliers of the packed table. -/
theorem {ns}MTab_slot (a : Fin {N}) :
    slot {MW} a ({ns}MTab) = {ns}R a * 2 ^ ({PM} - {ns}P a) := by
  have h := slot_packed_eq (w := {MW}) (n := {N}) (f := fun k ↦ {ns}R k * 2 ^ ({PM} - {ns}P k))
    (fun k hk ↦ ({ns}ModeOk_spec ⟨k, hk⟩).2.2.1) a
  rw [← {ns}MTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- The diagonal mass shifts of the packed table. -/
theorem {ns}DgTab_slot (a : Fin {N}) : slot {DW} a ({ns}DgTab) = {ns}Dg a := by
  have h := slot_packed_eq (w := {DW}) (n := {N}) (f := {ns}Dg)
    (fun k hk ↦ ({ns}ModeOk_spec ⟨k, hk⟩).2.2.2.1) a
  rw [← {ns}DgTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- **The center entries.** The center rounds `σ_a σ_b ρ̂_a ρ̂_b E_ab / 2 ^ 35` plus the diagonal
mass shift to `2 ^ (-41)`. -/
theorem {ns}Center_entry (a b : Fin {N}) :
    |{ns}Sigma a * {ns}Sigma b * (({ns}R a : ℝ) / 2 ^ 62 * (({ns}R b : ℝ) / 2 ^ 62) *
        (({QE} a b : ℝ) / 2 ^ 35)) + (if a = b then ({ns}Dg a : ℝ) / 2 ^ 40 else 0) -
        {ns}Center a b| ≤ 1 / 2 ^ 41 := by
  obtain ⟨hgA, -, -, haA, hiA⟩ := {GO}_spec a
  obtain ⟨hgB, -, -, haB, hiB⟩ := {GO}_spec b
  have hent := centerEntryOk_of_blockCheck ({ns}Center_all _ hgA ⟨_, hgB⟩) haA hiA haB hiB
  have hint := centerEntryOk_spec hent
  rw [{ns}MTab_slot a, {ns}MTab_slot b] at hint
  have hd : (if (a : ℕ) = b then slotBias {cw} * 2 ^ {K0} + slot {DW} b ({ns}DgTab) * 2 ^ {K0}
      else slotBias {cw} * 2 ^ {K0}) =
      (slotBias {cw} + if a = b then {ns}Dg a else 0) * 2 ^ {K0} := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, {ns}DgTab_slot]; ring
    · have hab' : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
      simp only [hab, hab', ↓reduceIte]; ring
  rw [hd] at hint
  have hE : ((tileEntryBiased {s}LocTile {s}LocPos {s}LocSwap {s}TileW {s}TileS {s}TileLit
      ({GO} a) ({GO} b) ({s}Mode a).column ({s}Mode b).column : ℕ) : ℤ) - 2 ^ 63 =
        {QE} a b := ({s}QEntry_eq_tileEntry a b).symm
  have hc : ((slot {cw} a ({ns}A.getNat b) : ℕ) : ℤ) =
      signedSlot {cw} a ({ns}A.getNat b) + (slotBias {cw} : ℕ) := by
    simp only [signedSlot]; ring
  have h := abs_center_entry_le' (q := {q}) (P := {PM}) (K := {K0}) (by norm_num) (by norm_num)
    (({ns}ModeOk_spec a).2.1) (({ns}ModeOk_spec b).2.1) rfl hE hc hint
  have hdiag : (((if a = b then {ns}Dg a else 0 : ℕ)) : ℝ) / 2 ^ 40 =
      if a = b then ({ns}Dg a : ℝ) / 2 ^ 40 else 0 := by
    split_ifs <;> first | rfl | rw [Nat.cast_zero, zero_div]
  rw [hdiag] at h
  exact h
"""
txt += main2_txt

C_S = json.load(open(f'{outd}/{s}-center.json'))
main3_txt = f"""
/-- The products of the scaled frame approximations and the certified entries are bounded. -/
theorem {ns}Gamma (a b : Fin {N}) :
    |{ns}Sigma a * {ns}Sigma b * (({ns}R a : ℝ) / 2 ^ 62 * (({ns}R b : ℝ) / 2 ^ 62) *
      (({QE} a b : ℝ) / 2 ^ 35))| ≤
      1 / 2 ^ 41 + ({Dmax} : ℝ) / 2 ^ 40 + (slotBias {bA} : ℝ) / 2 ^ 40 := by
  have h := {ns}Center_entry a b
  have hd : |(if a = b then ({ns}Dg a : ℝ) / 2 ^ 40 else 0)| ≤ ({Dmax} : ℝ) / 2 ^ 40 := by
    have h5 := ({ns}ModeOk_spec a).2.2.2.2.1
    have : ({ns}Dg a : ℝ) ≤ {Dmax} := by exact_mod_cast h5
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; gcongr
    · rw [abs_zero]; positivity
  have hc : |{ns}Center a b| ≤ (slotBias {bA} : ℝ) / 2 ^ 40 := by
    have hg := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) ({ns}A_guard b) a.isLt
    have hg' : |(signedSlot {cw} a ({ns}A.getNat b) : ℝ)| ≤ (slotBias {bA} : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hg
    unfold {ns}Center
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    gcongr
  rw [abs_le] at h hd hc ⊢
  constructor <;> linarith [h.1, h.2, hd.1, hd.2, hc.1, hc.2]

/-- The weighted norm of the scaled frame scales. -/
theorem {ns}X0 : ∑ a : Fin {N}, ({ns}Sigma a * {RHO} a) ^ 2 ≤
    ({X0} : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := {N}) (q := {q}) (P := {PM}) (e := 0) (ρ := {RHO})
    (r := {ns}R) (p := {ns}P) (F := fun _ ↦ 1) (η := 1 / 2 ^ 50)
    (S := {C_S['S0']})
    (by positivity) (fun a ↦ ({ns}ModeOk_spec a).2.1) {RHO}_nonneg {ns}Rho_rel
    (by have := {ns}Sum0; simp only [one_pow, mul_one]; exact_mod_cast this)
  simp only [Nat.cast_one, pow_zero, div_one, mul_one] at h
  refine h.trans ?_
  norm_num

/-- The weighted norm with the node magnitudes. -/
theorem {ns}X1 : ∑ a : Fin {N}, ({ns}Sigma a * {RHO} a * ({QM} a : ℝ)) ^ 2 ≤
    ({X1} : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := {N}) (q := {q}) (P := {PM}) (e := 48) (ρ := {RHO})
    (r := {ns}R) (p := {ns}P) (F := {MG}) (η := 1 / 2 ^ 50)
    (S := {C_S['S1']})
    (by positivity) (fun a ↦ ({ns}ModeOk_spec a).2.1) {RHO}_nonneg {ns}Rho_rel
    (by exact_mod_cast {ns}Sum1)
  have e : ∀ a : Fin {N}, (({QM} a : ℚ) : ℝ) = ({MG} a : ℝ) / 2 ^ 48 := fun a ↦ by
    rw [{QM}, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- The weighted norm with the amplitude bounds. -/
theorem {ns}X2 : ∑ a : Fin {N}, ({ns}Sigma a * {RHO} a * ({QA} a : ℝ)) ^ 2 ≤
    ({X2} : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := {N}) (q := {q}) (P := {PM}) (e := 20) (ρ := {RHO})
    (r := {ns}R) (p := {ns}P) (F := {AM}) (η := 1 / 2 ^ 50)
    (S := {C_S['S2']})
    (by positivity) (fun a ↦ ({ns}ModeOk_spec a).2.1) {RHO}_nonneg {ns}Rho_rel
    (by exact_mod_cast {ns}Sum2)
  have e : ∀ a : Fin {N}, (({QA} a : ℚ) : ℝ) = ({AM} a : ℝ) / 2 ^ 20 := fun a ↦ by
    rw [{QA}, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- **The center bound.** -/
theorem {ns}Center_bound :
    BilinearBound (fun k l ↦ {ns}Sigma k * ballShiftedMatrix {TF} k l *
      {ns}Sigma l - {ns}Center k l) ({epsS} : ℝ) := by
  have hσ : ∀ a, 0 ≤ {ns}Sigma a := fun a ↦ by unfold {ns}Sigma; positivity
  have key := bilinearBound_shifted_sub_center (N := {N})
    (A := ballCompensationMatrix {TF}) (M := ballMassMatrix {TF})
    (Q := fun a b ↦ ({QE} a b : ℝ) / 2 ^ 35) (c := {ns}Center)
    (σ := {ns}Sigma) (ρ := {RHO})
    (ρh := fun a ↦ ({ns}R a : ℝ) / 2 ^ 62) (μ := fun a ↦ ({QM} a : ℝ))
    (ν := fun a ↦ ({QA} a : ℝ)) (dg := fun a ↦ ({ns}Dg a : ℝ) / 2 ^ 40)
    (δ := (Frozen.deltaQ : ℝ)) (εA := ({s}QEpsA : ℝ)) (εR := ({s}QEpsR : ℝ))
    (εN := ({s}QEpsN : ℝ)) (εB := ({s}QEpsB : ℝ)) (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41)
    (τd := ({Td} : ℝ) / 2 ^ 40)
    (Γ := 1 / 2 ^ 41 + ({Dmax} : ℝ) / 2 ^ 40 + (slotBias {bA} : ℝ) / 2 ^ 40)
    (X₀ := {X0}) (X₁ := {X1})
    (X₂ := {X2}) (s := 36) hσ {RHO}_nonneg
    (fun a ↦ by simp only [{QM}]; positivity) (fun a ↦ by simp only [{QA}]; positivity)
    (by norm_num [{s}QEpsA]) (by norm_num [{s}QEpsR])
    (by have : (0 : ℚ) ≤ {s}QEpsN := (by unfold {s}QEpsN; positivity); exact_mod_cast this)
    (by have : (0 : ℚ) ≤ {s}QEpsB := (by unfold {s}QEpsB {s}QEpsN; positivity)
        exact_mod_cast this)
    abs_{s}Compensation_sub_le
    (fun a b h ↦ ballMassMatrix_{s}TrialFunction_eq_zero h) (by positivity)
    (fun a ↦ by positivity) {ns}Rho_rel {ns}Center_entry {ns}Gamma {ns}MassShift
    {ns}X0 {ns}X1 {ns}X2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity)
  refine key.mono ?_
  norm_num [{s}QEpsA, {s}QEpsR, {s}QEpsN, {s}QEpsB, {s}WeightBound, slotBias_eq]
"""
txt += main3_txt


for i_, line in enumerate(txt.split('\n')):
    assert len(line) <= 100, (i_, len(line), line[:80])
open(os.path.join(repo, *pkg.split('.'), 'Center.lean'), 'w').write(txt + '\nend NavierStokes.Nonuniqueness.Ball\n')
print('written')
