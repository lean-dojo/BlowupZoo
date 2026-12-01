/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallStageCoefs
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSound
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRows
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSound

/-!
# The rounded first stage of a stored odd field at a ball node stands for its column sums

## Motivation

The kernel computes the rounded first stage `ballStage` of a stored odd field at the radius
`r = 32 u / v` (`Exact/OddFields/BallStagePrograms.lean`), for the cross matrix `X` behind
`Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44 and p. 46;
pp. 40 and 46 for `Θ_s^v`). How far is a rounded slot, on the grid `2^-(D-r)`, from `cos β`
times the column sum of the field at the compactified radius `β = arctan (r / 22)`, times the
scale of the first stage?

## The idea

The column sum of component `c` in the column `l` at any `β` is a sum over the terms of the
first stage: a numerator of the radial or the swirl array times the number of the term. The
terms `k < M` carry the columns `l ≥ 1` and the terms `k ≥ M` the column `0`; the polar sum
uses the divergence of the radial modes. With the numbers `ballMode`, which carry the factor
`cos β`, the sum is `cos β` times the column sum (`sum_stageData_mul_ballMode`). This holds
for every `β` and every number of radial modes.

One slot of the first stage is the exact integer combination of the numerators of its column
with the numbers of the program, and the two roundings move it by at most
`(1/2 + 2⁻⁶³) / 2^(D-r)` (`FiniteRank.abs_slot_sub_roundRow_le`). The numbers of the program
are within `ballStageWeight M / 2^62` of `ballMode` (`abs_ballCoef_sub_le`). So the slot is
within `(∑ₖ |Sₖ|) ballStageWeight M / 2^(D+62) + (1/2 + 2⁻⁶³) / 2^(D-r)` of the scaled column
sum, with the sum of the absolute numerators of the column over the terms
(`abs_columnValue_sub_ballStage_le`).

## Main results

* `stage_eq_stageWith` (scope: all arguments): `stage` of `StagePrograms.lean` is `stageWith`
  at the numbers of the mass rule.
* `ballStage_eq_stageWith` (all arguments): `ballStage` is `stageWith` at the numbers
  `ballCoef u v M c` and the offset of a node.
* `sum_stageData_mul_ballMode_zero`, `sum_stageData_mul_ballMode_one`,
  `sum_stageData_mul_ballMode_two`, `sum_stageData_mul_ballMode` (all stored odd fields with
  `M` radial modes and 150 columns with `FieldRows`, all `M`, all columns, all `β`): the column
  sums from the terms of the first stage.
* `abs_columnValue_sub_ballStage_le` (all such fields with `M ≤ 300`, all grids `2^-D`, widths
  `w = r + 127` with `1 ≤ r ≤ D`, bounds `d` with `4 (2M · 2^63) d < 2^w`, all nodes `0 < u`,
  `0 < v`, all components and columns): one rounded slot against the scaled column sum.
* Two `example`s: the statement of `sum_stageData_mul_stageMode` (`StageSound.lean`) in the
  branch `last = false` follows from `sum_stageData_mul_ballMode`, for all `N`, `M` and nodes
  `a` of the rule `N` with `cos β ≠ 0`; and the old statement itself, for 300 radial modes and
  the rows `a ≠ 303` of the mass rule.

## Relations

Uses `sum_signedSlot_stageData_mul`, `sum_signedSlot_stageData_two_mul`
(`Exact/OddFields/GradientRows.lean`: the data rows against any numbers, all `M`),
`four_mul_radialDivergence_radialMode`, `CandidateCoefficients.columnValue_one_eq`
(`ColumnSums.lean`), `stageScale_ne_zero`, `stageCount_le_two_mul` (`StageSound.lean`),
`stageData_lt`, `natAbs_signedSlot_stageData_le` (`StageSlots.lean`),
`FiniteRank.abs_slot_sub_roundRow_le` (`GradientSound.lean`), SymLean's
`natAbs_signedSlot_firstStage_le`, and `abs_ballCoef_sub_le`, `natAbs_ballCoef_sub_le`,
`ballMode_sin`, `ballMode_cos`, `ballMode_one_lt`, `ballMode_one_ge`,
`ballMode_eq_cos_mul_stageMode` (`BallStageCoefs.lean`). The twins are
`sum_stageData_mul_stageMode` (`StageSound.lean`, 300 radial modes, the rows of the mass rule),
`sum_stageData_mul_stageMode_zero`, `sum_stageData_mul_stageMode_two` (`GradientRows.lean`) and
`abs_sub_gradientStage_slot_le_sum` (`GradientSound.lean`), whose proof the last theorem
follows. `BallRowSound.lean` applies `abs_columnValue_sub_ballStage_le` to the 150 slots of a
component.

## What stays open

The first term of the bound has the sum of the absolute numerators of one column; a kernel
bound of these sums for stored fields is `stageAbsSumCheck` (`StageSound.lean`), which bounds
the sum over all columns. The statement at `β = π/2`, where the mass rule takes derivatives,
is not a case of this one and is not needed at a ball node, where `β < π/2`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (radialDivergence)
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (massRounded abs_slot_sub_roundRow_le)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)

/-! ### The programs -/

/-- The first stage `stage` of the mass rule (`StagePrograms.lean`) is `stageWith` at the
numbers `stageCoef` of the mass rule and their offset, for all arguments. By definition. -/
theorem stage_eq_stageWith (w r N M lit a : ℕ) (last : Bool) (rad sw : ℕ → ℕ) (c : ℕ) :
    stage w r N M lit a last rad sw c =
      stageWith w r M (stageOffset M last (Nat.beq c 1)) (stageCoef N M lit a last c) rad sw
        c :=
  rfl

/-- The first stage at a ball node is `stageWith` at the numbers `ballCoef u v M c` read from
the packed row and the offset of a node. By definition: the program passes the packed row as an
argument, and reading the slot `k` of it is `ballCoef u v M c k`. -/
theorem ballStage_eq_stageWith (w r u v M : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) :
    ballStage w r u v M rad sw c =
      stageWith w r M (stageOffset M false (Nat.beq c 1)) (ballCoef u v M c) rad sw c :=
  rfl

/-! ### Scalar steps -/

/-- A sum over `Fin n` of terms `f k / a * g k` is the sum over `range n` of `f k * g k`, over
`a`. -/
private theorem sum_fin_div_mul (n : ℕ) (f g : ℕ → ℝ) (a : ℝ) :
    ∑ k : Fin n, f k / a * g k = (∑ k ∈ range n, f k * g k) / a := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f k / a * g k) n, sum_div]
  exact sum_congr rfl fun k _ ↦ by ring

/-- `P (a x) / (a P) = x` for `P ≠ 0` and `a ≠ 0`. -/
private theorem mul_scale_div {P a x : ℝ} (hP : P ≠ 0) (ha : a ≠ 0) :
    P * (a * x) / (a * P) = x := by
  rw [div_eq_iff (mul_ne_zero ha hP)]
  ring

/-- `s g / P = a (s / (a P) g)` for `P ≠ 0` and `a ≠ 0`. -/
private theorem mul_div_scale {P a s g : ℝ} (hP : P ≠ 0) (ha : a ≠ 0) :
    s * g / P = a * (s / (a * P) * g) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = s / (a * P) := ⟨_, rfl⟩
  have hs : s = q * (a * P) := (div_eq_iff (mul_ne_zero ha hP)).mp hq.symm
  rw [← hq, div_eq_iff hP, hs]
  ring

/-- If `V = -μ⁻¹ S` and `μ ≠ 0` then `S = -μ V`. -/
private theorem eq_neg_mul_of_eq_neg_inv_mul {μ V S : ℝ} (hμ : μ ≠ 0) (h : V = -μ⁻¹ * S) :
    S = -μ * V := by
  rw [h, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hμ, one_mul]

/-! ### The column sums from the terms of the first stage -/

/-- **The radial column sum at any `β` from the terms of the first stage**, for a field with
`FieldRows` and any number `M` of radial modes: the sum over the `2M` terms of the slot `l` of
the radial data row times `ballMode M β 0 k` is `2^D` times the scale `2⁻¹⁰` times `cos β`
times the radial column sum. By `sum_signedSlot_stageData_mul`: the terms `k < M` carry the
sines of the columns `l ≥ 1` and the terms `k ≥ M` the cosines of the column `0`. -/
theorem sum_stageData_mul_ballMode_zero {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (l : Fin 150) (β : ℝ) :
    ∑ k ∈ range (stageCount M 0), (signedSlot w l (stageData w M rad sw 0 k) : ℝ) *
        ballMode M β 0 k =
      2 ^ D * (stageScale 0 l * (Real.cos β * B.columnValue 0 l β)) := by
  have hcount : stageCount M 0 = 2 * M := rfl
  have hscale : stageScale 0 (l : ℕ) = 1 / 2 ^ 10 := rfl
  have hv : B.columnValue 0 l β = ∑ m : Fin M, B.radial m l * radialMode l m β := by
    change radialEvaluation M l _ (fun m ↦ B.radial m l) = _
    simp only [radialEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
  have hg : ∀ m : Fin M, (if (l : ℕ) = 0 then ballMode M β 0 (M + m) else ballMode M β 0 m) =
      Real.cos β * radialMode l m β / 2 ^ 10 := fun m ↦ by
    by_cases hl0 : (l : ℕ) = 0
    · rw [ite_eq_left hl0,
        ballMode_cos (c := 0) β (by decide) (by decide) (Nat.le_add_right M m),
        Nat.add_sub_cancel_left, radialMode, ite_eq_left hl0, oddCosineMode]
      ring
    · rw [ite_eq_right hl0, ballMode_sin (c := 0) β (by decide) (Or.inr m.isLt), radialMode,
        ite_eq_right hl0, evenSineMode]
      ring
  have hsum : ∑ m : Fin M, B.radial m l *
      (if (l : ℕ) = 0 then ballMode M β 0 (M + m) else ballMode M β 0 m) =
      (∑ m : Fin M, B.radial m l * radialMode l m β) * (Real.cos β / 2 ^ 10) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m]
    ring
  rw [hcount, sum_signedSlot_stageData_mul hB (c := 0) (by decide) l (ballMode M β 0), hv, hsum,
    hscale]
  ring

/-- **The polar column sum at any `β` from the terms of the first stage**, for a field with
`FieldRows` and any number `M` of radial modes: the sum over the `2M` terms of the slot `l` of
the radial data row times `ballMode M β 1 k` is `2^D` times the scale `-(2l+1)(2l+2) / 2⁹`
times `cos β` times the polar column sum. The polar column sum is `-1/μ_l` times the radial
array against the divergence of the radial modes (`columnValue_one_eq`), and four times the
divergence of a mode is `fourDivergence` (`four_mul_radialDivergence_radialMode`). -/
theorem sum_stageData_mul_ballMode_one {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (l : Fin 150) (β : ℝ) :
    ∑ k ∈ range (stageCount M 1), (signedSlot w l (stageData w M rad sw 1 k) : ℝ) *
        ballMode M β 1 k =
      2 ^ D * (stageScale 1 l * (Real.cos β * B.columnValue 1 l β)) := by
  have hcount : stageCount M 1 = 2 * M := rfl
  have hscale : stageScale 1 (l : ℕ) = -angularEigenvalue l / 2 ^ 9 := rfl
  have hμ : angularEigenvalue l ≠ 0 := by
    have h : (0 : ℝ) < (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) := by positivity
    exact h.ne'
  have hS := eq_neg_mul_of_eq_neg_inv_mul hμ (B.columnValue_one_eq l β)
  have hg : ∀ m : Fin M, (if (l : ℕ) = 0 then ballMode M β 1 (M + m) else ballMode M β 1 m) =
      Real.cos β * (4 * radialDivergence (radialMode l m) β) / 2 ^ 11 := fun m ↦ by
    rw [four_mul_radialDivergence_radialMode]
    by_cases hl0 : (l : ℕ) = 0
    · rw [ite_eq_left hl0, ballMode_one_ge β rfl (Nat.le_add_right M m),
        Nat.add_sub_cancel_left, decide_eq_true hl0]
      ring
    · rw [ite_eq_right hl0, ballMode_one_lt β rfl m.isLt, decide_eq_false hl0]
      ring
  have hsum : ∑ m : Fin M, B.radial m l *
      (if (l : ℕ) = 0 then ballMode M β 1 (M + m) else ballMode M β 1 m) =
      (∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) β) *
        (4 * Real.cos β / 2 ^ 11) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m]
    ring
  rw [hcount, sum_signedSlot_stageData_mul hB (c := 1) (by decide) l (ballMode M β 1), hsum, hS,
    hscale]
  ring

/-- **The swirl column sum at any `β` from the terms of the first stage**, for a field with
`FieldRows` and any number `M` of radial modes: the sum over the `M` terms of the slot `l` of
the swirl row times `ballMode M β 2 k` is `2^D` times the scale `2⁻¹⁰` times `cos β` times the
swirl column sum. By `sum_signedSlot_stageData_two_mul`. -/
theorem sum_stageData_mul_ballMode_two {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (l : Fin 150) (β : ℝ) :
    ∑ k ∈ range (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        ballMode M β 2 k =
      2 ^ D * (stageScale 2 l * (Real.cos β * B.columnValue 2 l β)) := by
  have hcount : stageCount M 2 = M := rfl
  have hscale : stageScale 2 (l : ℕ) = 1 / 2 ^ 10 := rfl
  have hv : B.columnValue 2 l β = ∑ m : Fin M, B.swirl m l * evenSineMode m β := rfl
  have hsum : ∑ m : Fin M, B.swirl m l * ballMode M β 2 m =
      (∑ m : Fin M, B.swirl m l * evenSineMode m β) * (Real.cos β / 2 ^ 10) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [ballMode_sin (c := 2) β (by decide) (Or.inl rfl), evenSineMode]
    ring
  rw [hcount, sum_signedSlot_stageData_two_mul hB l (ballMode M β 2), hv, hsum, hscale]
  ring

/-- **The column sums at any `β` from the terms of the first stage.** For a stored odd field
with `M` radial modes and 150 columns with data rows `FieldRows`, every component `c`, every
column `l` and every `β`: the sum over the terms `k` of the signed slot `l` of the data row over
`stageScale c l · 2^D`, times the number `ballMode M β c k` of the term, is `cos β` times the
column sum `columnValue c l β`. By the three statements for the components. -/
theorem sum_stageData_mul_ballMode {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (c : Fin 3) (l : Fin 150) (β : ℝ) :
    ∑ k : Fin (stageCount M c),
        (signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
          ballMode M β c k = Real.cos β * B.columnValue c l β := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  refine (sum_fin_div_mul (stageCount M c)
    (fun k ↦ (signedSlot w l (stageData w M rad sw c k) : ℝ)) (ballMode M β c)
    (stageScale c l * 2 ^ D)).trans ?_
  fin_cases c
  · change (∑ k ∈ range (stageCount M 0), (signedSlot w l (stageData w M rad sw 0 k) : ℝ) *
        ballMode M β 0 k) / (stageScale 0 l * 2 ^ D) = Real.cos β * B.columnValue 0 l β
    rw [sum_stageData_mul_ballMode_zero hB l β]
    exact mul_scale_div h2D (stageScale_ne_zero 0 l)
  · change (∑ k ∈ range (stageCount M 1), (signedSlot w l (stageData w M rad sw 1 k) : ℝ) *
        ballMode M β 1 k) / (stageScale 1 l * 2 ^ D) = Real.cos β * B.columnValue 1 l β
    rw [sum_stageData_mul_ballMode_one hB l β]
    exact mul_scale_div h2D (stageScale_ne_zero 1 l)
  · change (∑ k ∈ range (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        ballMode M β 2 k) / (stageScale 2 l * 2 ^ D) = Real.cos β * B.columnValue 2 l β
    rw [sum_stageData_mul_ballMode_two hB l β]
    exact mul_scale_div h2D (stageScale_ne_zero 2 l)

/-- The statement of `sum_stageData_mul_stageMode` (`StageSound.lean`) in the branch
`last = false` is a case of `sum_stageData_mul_ballMode`, for every rule `N`, every number `M`
of radial modes and every node `a` with `cos(a π/(2N)) ≠ 0`: at `β = a π/(2N)` the number
`ballMode` is `cos β` times `stageMode`, and `cos β` cancels. -/
example {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ} {rad sw : ℕ → ℕ}
    (hB : FieldRows B D w d rad sw) (c : Fin 3) (l : Fin 150) (N a : ℕ)
    (hcos : Real.cos (a * Real.pi / (2 * N)) ≠ 0) :
    ∑ k : Fin (stageCount M c),
        (signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
          stageMode N M a false c k = B.columnValue c l (a * Real.pi / (2 * N)) := by
  refine mul_left_cancel₀ hcos ?_
  rw [← sum_stageData_mul_ballMode hB c l (a * Real.pi / (2 * N)), mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ballMode_eq_cos_mul_stageMode]
  ring

/-- The statement of `sum_stageData_mul_stageMode` (`StageSound.lean`) at a row `a ≠ 303` of the
mass rule, for the fields with 300 radial modes, is the case `β = a π/606` of
`sum_stageData_mul_ballMode`: there `cos β > 0`, and it cancels. The row `303` of the old
statement has the `β`-derivatives at `π/2` and is not a case. -/
example {B : CandidateCoefficients 300 150} {D w d : ℕ} {rad sw : ℕ → ℕ}
    (hB : FieldRows B D w d rad sw) (c : Fin 3) (l : Fin 150) (a : Fin 304)
    (ha : (a : ℕ) ≠ 303) :
    ∑ k : Fin (stageCount 300 c),
        (signedSlot w l (stageData w 300 rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
          stageMode 606 300 (2 * a) (Nat.beq a 303) c k = B.massColumn c l a := by
  have hlt : (a : ℕ) < 303 := by
    have h := a.isLt
    omega
  have hbeq : Nat.beq (a : ℕ) 303 = false :=
    Bool.eq_false_iff.mpr fun h ↦ ha (Nat.beq_eq.mp h)
  have hnode : (((2 * (a : ℕ) : ℕ) : ℝ)) * Real.pi / (2 * ((606 : ℕ) : ℝ)) =
      ((a : ℕ) : ℝ) * Real.pi / (2 * 303) := by
    push_cast
    ring
  have hcol : B.massColumn c l a =
      B.columnValue c l (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) := by
    unfold CandidateCoefficients.massColumn
    rw [ite_eq_right ha]
  have hcos : Real.cos (((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * ((606 : ℕ) : ℝ))) ≠ 0 := by
    rw [hnode]
    have hR : ((a : ℕ) : ℝ) < 303 := by exact_mod_cast hlt
    have h0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hπ := Real.pi_pos
    have hp := mul_pos (sub_pos.mpr hR) hπ
    have hn := mul_nonneg h0 hπ.le
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  rw [hbeq, hcol, ← hnode]
  refine mul_left_cancel₀ hcos ?_
  rw [← sum_stageData_mul_ballMode hB c l _, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ballMode_eq_cos_mul_stageMode]
  ring

/-! ### One rounded slot -/

/-- **One slot of the rounded first stage at a ball node.** For a stored odd field with
`M ≤ 300` radial modes and 150 columns with data rows `FieldRows` on the grid `2^-D` in slots of
width `w = r + 127`, `1 ≤ r ≤ D`, with a numerator bound `d` such that `4 (2M · 2^63) d < 2^w`,
every node `r = 32 u / v` with `0 < u`, `0 < v`, every component `c` and every column `l`: the
scale `stageScale c l` times `cos β` times the column sum `columnValue c l β` at
`β = ballBeta u v` is within
`(∑ₖ |Sₖ|) ballStageWeight M / 2^(D+62) + (1/2 + 2⁻⁶³) / 2^(D-r)` of the rounded slot `l` of
`ballStage` over `2^(D-r)`, with `Sₖ` the numerator of the slot `l` of the data row `k`. By
`FiniteRank.abs_slot_sub_roundRow_le` with the numbers `ballCoef u v M c`
(`abs_ballCoef_sub_le`, `natAbs_ballCoef_sub_le`) and `sum_stageData_mul_ballMode`; the proof
follows `abs_sub_gradientStage_slot_le_sum`. -/
theorem abs_columnValue_sub_ballStage_le {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d r : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hM : M ≤ 300) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D) (hd : 4 * (2 * M * 2 ^ 63) * d < 2 ^ w)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (c : Fin 3) (l : Fin 150) :
    |stageScale c l * (Real.cos (ballBeta u v) * B.columnValue c l (ballBeta u v)) -
        (massRounded (ballStage w r u v M rad sw c) l : ℝ) / 2 ^ (D - r)| ≤
      (∑ k : Fin (stageCount M c), |(signedSlot w l (stageData w M rad sw c k) : ℝ)|) *
          ballStageWeight M / 2 ^ (D + 62) + (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hn2M : stageCount M c ≤ 2 * M := stageCount_le_two_mul M c
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 2 ^ 63 := ⟨_, rfl⟩
  rw [← hρ] at hd
  have hD : ∀ m < stageCount M c, stageData w M rad sw c m < 2 ^ (w * 150) := fun m hm ↦
    stageData_lt hB.rad_lt hB.sw_lt hm
  have hRb : ∀ m < stageCount M c,
      ((ballCoef u v M c m : ℤ) - (stageOffset M false (Nat.beq c 1) : ℤ)).natAbs ≤ ρ :=
    fun m hm ↦ by
      rw [hρ]
      exact natAbs_ballCoef_sub_le hM hu hv c hm
  have hDb : ∀ m < stageCount M c, ∀ l < 150,
      (signedSlot w l (stageData w M rad sw c m)).natAbs ≤ d := fun m hm l hl ↦
    natAbs_signedSlot_stageData_le hB.rad_le hB.sw_le hm hl
  have hnρ : stageCount M c * ρ * d ≤ 2 * M * ρ * d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn2M)
  have h₁' : 2 * (∑ _m ∈ range (stageCount M c), ρ) * d < 2 ^ w := by
    rw [sum_const, card_range, smul_eq_mul]
    calc 2 * (stageCount M c * ρ) * d = 2 * (stageCount M c * ρ * d) := by ring
      _ ≤ 2 * (2 * M * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ ≤ 4 * (2 * M * ρ * d) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 4 * (2 * M * ρ) * d := by ring
      _ < 2 ^ w := hd
  have h₁'' : 2 * stageCount M c * ρ * d < 2 ^ w := by
    calc 2 * stageCount M c * ρ * d = 2 * (stageCount M c * ρ * d) := by ring
      _ ≤ 2 * (2 * M * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ ≤ 4 * (2 * M * ρ * d) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 4 * (2 * M * ρ) * d := by ring
      _ < 2 ^ w := hd
  have h₂ : 2 * M * ρ * d < 2 ^ (r + 125) := by
    have e : 2 ^ w = 4 * 2 ^ (r + 125) := by
      rw [← hrw]
      ring
    have h4 : 4 * (2 * M * ρ * d) < 4 * 2 ^ (r + 125) := by
      calc 4 * (2 * M * ρ * d) = 4 * (2 * M * ρ) * d := by ring
        _ < 2 ^ w := hd
        _ = 4 * 2 ^ (r + 125) := e
    exact Nat.lt_of_mul_lt_mul_left h4
  have hfit : (signedSlot w l (packedRowCombination w 150 (stageCount M c)
      (stageOffset M false (Nat.beq c 1)) (ballCoef u v M c) (stageData w M rad sw c))).natAbs <
      2 ^ (r + 125) :=
    lt_of_le_of_lt ((natAbs_signedSlot_firstStage_le hD hRb hDb h₁'' l.isLt).trans hnρ) h₂
  have hcoef : ∀ m < stageCount M c,
      |((ballCoef u v M c m : ℝ) - (stageOffset M false (Nat.beq c 1) : ℝ)) / 2 ^ 62 -
        ballMode M (ballBeta u v) c m| ≤ ballStageWeight M * (1 / 2 ^ 62) := fun m hm ↦
    abs_ballCoef_sub_le hM hu hv c hm
  have key := abs_slot_sub_roundRow_le (ballCoef u v M c) (stageData w M rad sw c)
    (fun _ ↦ ρ) (ballMode M (ballBeta u v) c) (fun _ ↦ ballStageWeight M) hcoef hD hRb hDb hr
    hrw hrD h₁' l.isLt hfit
  rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ (signedSlot w l (stageData w M rad sw c k) : ℝ) * ballMode M (ballBeta u v) c k)
      (stageCount M c),
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ |(signedSlot w l (stageData w M rad sw c k) : ℝ)| * ballStageWeight M)
      (stageCount M c),
    ← sum_mul] at key
  have hsum : (∑ k : Fin (stageCount M c),
      (signedSlot w l (stageData w M rad sw c k) : ℝ) * ballMode M (ballBeta u v) c k) / 2 ^ D =
      stageScale c l * (Real.cos (ballBeta u v) * B.columnValue c l (ballBeta u v)) := by
    rw [← sum_stageData_mul_ballMode hB c l (ballBeta u v), mul_sum, sum_div]
    exact sum_congr rfl fun k _ ↦ mul_div_scale h2D (stageScale_ne_zero c l)
  rw [hsum] at key
  rw [ballStage_eq_stageWith]
  exact key

end NavierStokes.Nonuniqueness.Exact.OddFields
