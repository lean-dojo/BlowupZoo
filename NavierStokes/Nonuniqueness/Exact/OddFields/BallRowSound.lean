/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallStageSound
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowExact
public import NavierStokes.Nonuniqueness.Determinant.OddBallTablesSpec
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRows
public import PDE.Analysis.Approximation.LagrangeBounds

/-!
# The table rows of a stored odd field at a node of the ball rule: the facts for the kernel

## Motivation

The cross matrix `X` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 40 and 46) pairs the fields `Q ψ̄_a` with the 25 odd inverse fields `Φ_b`
over the ball of radius 32. The node kernel of the ball rule takes `-2^-σ Φ_b` at a node as six
packed rows (`ballTableRows`, `BallRowPrograms.lean`), and its node theorem asks six facts of
them. How far are the trigonometric sums of these rows from the exact frame components of the
field, and do the rows fit their slots?

## The idea

The rows are the elementary rows of 150 integers `R_j`, the signed slots of a coefficient row
(`ballAngCoef`), in the part of the component: a cosine row for the radial component and sine
rows for the polar component and the swirl. So the trigonometric sum of a row is
`-∑_j (R_j / 2^47) Θ_j(θ)` with the modes `Θ_j` of level 8, as for level 8's odd tables. The
support, the symmetry and the trigonometric sum of such rows do not depend on what the integers
are, so they are stated once, for any integers (`oddRowCoef`); the rows of this module and
level 8's `oddBallTc` are cases.

The exact function is `-(∑_j a_j Θ_j(θ)) / 2^σ` with the coefficients `a_j = thetaCoef`
(`BallRowExact.lean`): `a_j = ∑_l y_l κ_lj` with the scaled column sums `y_l` and the conversion
numbers `κ_lj = ballConv`. The program forms `R_j` in three steps, and each has its error.

* The first stage gives integers `x_l` with `|y_l - x_l / 2^(D-r)| ≤ ε_l`
  (`abs_columnValue_sub_ballStage_le`, `BallStageSound.lean`).
* The packed product with the stored columns gives the integer `I_j = ∑_l x_l K_jl` exactly
  (level 8's `signedSlot_massCombination`), and `K_jl` is within one unit of `2^g κ_lj`. So
  `∑_j |I_j / 2^(D-r+g) - a_j|` is at most `(2^10 + 150 / 2^g) ∑_l ε_l + (150 / 2^g) ∑_l |y_l|`
  (`sum_abs_conv_sub_le`), because the absolute values of a stored column add up to at most
  `2^(g+10) + 150`.
* The rounding by `2^sh`, `sh + 47 = (D - r) + g + σ`, moves each coefficient by at most `1/2`
  on the grid `2^-47` (`abs_ballAngCoef_sub_le`).

The sums `∑_l ε_l` and `∑_l |y_l|` are bounded by the sum `S` of the absolute numerators of the
data, which the kernel adds (`stageAbsSumCheck`). Together these are at most `ballRowError`.
The test `ballTableAbsOk` bounds `∑_j (|R_j| + 1)` by a cap, which gives the fit of the rows
and a bound of the exact function.

## Main results

* `oddRowCoef` (definition), `oddRowCoef_eq_zero_of_le`, `abs_oddRowCoef_sub_reflect_le`,
  `tableTrig_oddRowCoef` (scope: all integer coefficients `κ : Fin 3 → ℕ → ℤ`, all components,
  all `θ`): the slot functions of the six rows of an odd table, their support, their exact
  symmetry and their trigonometric sum.
* `oddBallTc_eq_oddRowCoef` and three `example`s (all nodes, all fields): level 8's `oddBallTc`
  is `oddRowCoef` at its coefficients for a field `a < 25`, and level 8's three statements
  follow from the general ones.
* `ballAngCoef`, `ballRowCoef`, `ballRowError` (definitions), `ballRowCoef_eq_oddRowCoef`,
  `ballRowError_nonneg` (all arguments): the integers of a coefficient row, the slot functions
  of the six rows as `oddRowCoef` at these integers, the error and its sign.
* `rowPackOf_eq`, `zPack_neg_sum_oddElemRow`, `rowPackOf_ball_eq_zPack` (scope: all slot
  widths, offsets, slots and frequencies; all coefficients and all frequencies in `(0, 300]`;
  all coefficient rows of 256-bit slots): the packed row is the packed slot function.
* `ballTableRows_get`, `ballRowCoef_eq_zero_of_le`, `abs_ballRowCoef_sub_reflect_le` (all
  nodes, columns and data rows; all coefficient rows): the rows of the kernel, their support
  and their exact symmetry; the last two are cases of the statements for `oddRowCoef`.
* `zFits_ballRowCoef` (all nodes and data that pass `ballTableAbsOk` with a cap at most
  `2^126`): the rows fit signed slots of 128 bits.
* `tableTrig_ballRowCoef`, `abs_tableTrig_ballRowCoef_le` (all coefficient rows, all `θ`): the
  trigonometric sum of the rows, a case of `tableTrig_oddRowCoef`, and its bound by the cap.
* `abs_ballAngCoef_sub_le` (all stored columns with `BallConvRows`, all shifts
  `37 ≤ sh < 368`, all first-stage rows): a coefficient against the integer of the packed
  product over `2^sh`.
* `sum_abs_conv_sub_le`, `abs_neg_sum_sub_le`, `abs_div_sub_div_le` (all real numbers): the
  three steps of the error in real numbers.
* `abs_tableTrig_ballRowCoef_sub_le`, `abs_ballTableExact_le` (all stored odd fields of scale
  22 with `M ≤ 300` radial modes and 150 columns with `FieldRows`, all stored columns with
  `BallConvRows`, all shifts `37 ≤ sh < 368` with `sh + 47 = (D - r) + g + σ`, all bounds `S`
  of the sums of the absolute numerators, all nodes): the rows against the exact function, and
  the bound of the exact function.
* `stage_abs_sum_le_of_check` (all widths and rows that pass `stageAbsSumCheck`, `M = 300`):
  the hypothesis on `S` from the kernel check.

## Relations

The statements for `oddRowCoef` are the general forms of level 8's
`Determinant.oddBallTc_eq_zero_of_le`, `abs_oddBallTc_sub_reflect_le`, `tableTrig_oddBallTc`
(`Determinant/OddBallTablesSpec.lean`); three `example`s with the types of level 8's theorems
prove the links, and level 8's module is not changed. The even family has the general form in
`InverseResidual.tableRowCoef` (`Exact/InverseResidual/TableRowSound.lean`). The proofs about
the packed rows follow `Determinant.oddBallRowPack_eq`, `oddBallTables_get`,
`zFits_oddBallTc` and use level 8's lemmas of `oddElemRow`. A sum of products with factors of
absolute value at most one is bounded by PDEAtlas's `PDE.Analysis.Approximation.abs_sum_mul_le`
(`abs_tableTrig_ballRowCoef_le`, `abs_neg_sum_sub_le`). The first stage is
`abs_columnValue_sub_ballStage_le`,
`sum_stageData_mul_ballMode` (`BallStageSound.lean`) and `abs_ballMode_le`
(`BallStageCoefs.lean`). The packed product is `FiniteRank.signedSlot_massCombination`,
`abs_sum_mul_le_of_bounds` (`Profile/FiniteRank/MassGramRows.lean`); the rounding is
`FiniteRank.slot_roundRowOf` (`Exact/Trial/MassRows.lean`) with SymLean's
`roundSlotBiased_fits`, `abs_roundSlotBiased_sub_le`. The exact side is
`ballTableExact_eq_sum` (`BallRowExact.lean`). `Exact/OddFields/BallCrossNode.lean` uses these
statements as the six table hypotheses of `Forcing.nodeOut_cs_cross`.

## What stays open

The shift is asked to be at least 37, so that level 8's bound `2^290` of the packed product
fits the rounding; the bound from the sums of the columns would allow every shift from 1 on.
The bound `ballRowError` is one number for all components and all `θ`, and it is not the number
that the proof reaches: its bracket is larger by `300 E / 2^g`, with `E` the error of the 150
slots of the first stage (see its docstring). `stage_abs_sum_le_of_check` is a statement about
the first-stage data `stageData` alone, the unscaled form of
`sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck` (`StageSound.lean`), whose last
two steps are the same argument; its place is next to `stageAbsSum_le_of_stageAbsSumCheck`
there, under a name built from these declarations, and the scaled statement does not use it.
`rowPackOf_eq` is the general form of level 8's `oddBallRowPack_eq`; that link is not in the
module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Ball (TableRows tableTrig trigSum trigFun trigArg)
open NavierStokes.Nonuniqueness.Determinant (oddElemRow sum_oddElemRow_trig sum_oddElemRow_pack
  oddElemRow_reflect oddElemRow_eq_zero_of_le abs_oddElemRow_le oddBallPN_sub oddBallFreq
  oddBallFreq_pos oddBallFreq_le oddThetaMode oddThetaMode_eq_trigFun not_decide_eq_zero
  oddBallRowPack ballBeta oddBallTc oddBallCoef oddBallTc_eq_zero_of_le
  abs_oddBallTc_sub_reflect_le tableTrig_oddBallTc)

/-! ### The slot function of an odd table row, for any coefficients -/

/-- The slot function of the row `(i, τ)` of a table with the coefficients `κ i l` of the odd
angular modes: the elementary rows of minus the coefficients in the part of the component
(cosine for the radial component, sine otherwise), `0` in the other part. Level 8's `oddBallTc`
and `ballRowCoef` are its cases. -/
def oddRowCoef (κ : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  if τ = decide (i ≠ 0) then
    -∑ l ∈ Finset.range 150, κ i l * oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q
  else 0

/-- Every row vanishes from the slot 601 on, for all coefficients: an elementary row of a
frequency at most 300 does. -/
theorem oddRowCoef_eq_zero_of_le (κ : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : 601 ≤ q) : oddRowCoef κ i τ q = 0 := by
  rw [oddRowCoef]
  split_ifs
  · rw [sum_eq_zero fun l hl ↦ by
      rw [oddElemRow_eq_zero_of_le _ (oddBallFreq_le (mem_range.mp hl)) hq, mul_zero], neg_zero]
  · rfl

/-- **The rows are symmetric or antisymmetric about the slot 300**, for all coefficients: the
reflection hypothesis of the table kernel with the defect `0`. An elementary cosine row is
symmetric and an elementary sine row antisymmetric (`oddElemRow_reflect`). -/
theorem abs_oddRowCoef_sub_reflect_le (κ : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    |(oddRowCoef κ i τ q : ℝ) - (if τ then -(oddRowCoef κ i τ (600 - q) : ℝ)
      else (oddRowCoef κ i τ (600 - q) : ℝ))| ≤ 0 := by
  have hel : ∀ l < 150, oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) (600 - q) =
      if (i : ℕ) = 0 then oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q
      else -oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q := by
    intro l _
    rw [oddElemRow_reflect _ (oddBallFreq_pos _ _) hq]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  have e : oddRowCoef κ i τ (600 - q) =
      if τ then -oddRowCoef κ i τ q else oddRowCoef κ i τ q := by
    rw [oddRowCoef, oddRowCoef]
    by_cases h : τ = decide (i ≠ 0)
    · rw [ite_eq_left h, ite_eq_left h, sum_congr rfl fun l hl ↦ by rw [hel l (mem_range.mp hl)]]
      subst h
      by_cases hi : (i : ℕ) = 0
      · have hi' : i = 0 := Fin.ext hi
        simp [hi']
      · have hi' : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
        simp [hi, hi', sum_neg_distrib]
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  rw [e]
  cases τ <;> simp

/-- **The trigonometric sum of the rows** is minus the sum of the coefficients on the grid
`2^-47` against the angular modes, for all coefficients and all `θ`: an elementary row gives
twice its mode (`sum_oddElemRow_trig`), and the rows are on the grid `2^-48`. -/
theorem tableTrig_oddRowCoef (κ : Fin 3 → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    tableTrig (oddRowCoef κ) i θ =
      -∑ l ∈ range 150, (κ i l : ℝ) / 2 ^ 47 * oddThetaMode i l θ := by
  set τ₀ := decide (i ≠ 0) with hτ₀
  have hact : trigSum 300 (fun q ↦ (oddRowCoef κ i τ₀ q : ℝ) / 2 ^ 48) τ₀ θ =
      -∑ l ∈ range 150, (κ i l : ℝ) / 2 ^ 47 * oddThetaMode i l θ := by
    unfold trigSum
    rw [show 2 * 300 + 1 = 601 from rfl]
    have hterm : ∀ q, (oddRowCoef κ i τ₀ q : ℝ) / 2 ^ 48 * trigFun τ₀ (trigArg 300 q θ) =
        ∑ l ∈ range 150, -(κ i l : ℝ) / 2 ^ 48 *
          ((oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q : ℝ) *
            trigFun τ₀ (trigArg 300 q θ)) := by
      intro q
      rw [oddRowCoef, ite_eq_left hτ₀]
      push_cast
      rw [neg_div, sum_div, neg_mul, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun l _ ↦ by ring
    rw [sum_congr rfl fun q _ ↦ hterm q, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [← mul_sum, hτ₀, ← not_decide_eq_zero,
      sum_oddElemRow_trig _ (oddBallFreq_pos _ _) (oddBallFreq_le (mem_range.mp hl)),
      not_decide_eq_zero, ← oddThetaMode_eq_trigFun]
    ring
  have hzero : trigSum 300 (fun q ↦ (oddRowCoef κ i (!τ₀) q : ℝ) / 2 ^ 48) (!τ₀) θ = 0 := by
    unfold trigSum
    refine sum_eq_zero fun q _ ↦ ?_
    have h0 : oddRowCoef κ i (!τ₀) q = 0 := by
      rw [oddRowCoef]
      refine ite_eq_right (fun h ↦ ?_)
      rw [← hτ₀] at h
      cases hd : τ₀ <;> simp [hd] at h
    change (oddRowCoef κ i (!τ₀) q : ℝ) / 2 ^ 48 * trigFun (!τ₀) (trigArg 300 q θ) = 0
    rw [h0]
    simp
  unfold tableTrig
  cases hd : τ₀
  · rw [hd] at hact hzero
    simp only [Bool.not_false] at hzero
    rw [hact, hzero, add_zero]
  · rw [hd] at hact hzero
    simp only [Bool.not_true] at hzero
    rw [hact, hzero, zero_add]

/-- Level 8's slot function `oddBallTc` of a field `a < 25` is `oddRowCoef` at its coefficients
`oddBallCoef`, for all nodes. -/
theorem oddBallTc_eq_oddRowCoef {a : ℕ} (ha : a < 25) (u v : ℕ) :
    oddBallTc u v a = oddRowCoef fun i l ↦ oddBallCoef i u v (150 * a + l) := by
  funext i τ q
  rw [oddBallTc, oddRowCoef]
  by_cases hτ : τ = decide (i ≠ 0)
  · rw [ite_eq_left (⟨ha, hτ⟩ : a < 25 ∧ τ = decide (i ≠ 0)), ite_eq_left hτ]
  · rw [ite_eq_right (fun h : a < 25 ∧ τ = decide (i ≠ 0) ↦ hτ h.2), ite_eq_right hτ]

/-- Level 8's `oddBallTc_eq_zero_of_le` is `oddRowCoef_eq_zero_of_le` for a field `a < 25`; for
the other fields its rows are zero. The type is that of level 8's theorem. -/
example : type_of% @oddBallTc_eq_zero_of_le := by
  intro u v a i τ q hq
  by_cases ha : a < 25
  · rw [oddBallTc_eq_oddRowCoef ha]
    exact oddRowCoef_eq_zero_of_le _ i τ hq
  · rw [oddBallTc, ite_eq_right (fun h : a < 25 ∧ τ = decide (i ≠ 0) ↦ ha h.1)]

/-- Level 8's `abs_oddBallTc_sub_reflect_le` is `abs_oddRowCoef_sub_reflect_le` for a field
`a < 25`; for the other fields its rows are zero. The type is that of level 8's theorem. -/
example : type_of% @abs_oddBallTc_sub_reflect_le := by
  intro u v a i τ q hq
  by_cases ha : a < 25
  · rw [oddBallTc_eq_oddRowCoef ha]
    exact abs_oddRowCoef_sub_reflect_le _ i τ hq
  · have h0 : ∀ x : ℕ, oddBallTc u v a i τ x = 0 := fun x ↦ by
      rw [oddBallTc, ite_eq_right (fun h : a < 25 ∧ τ = decide (i ≠ 0) ↦ ha h.1)]
    rw [h0, h0]
    cases τ <;> simp

/-- Level 8's `tableTrig_oddBallTc` is `tableTrig_oddRowCoef` at its coefficients. The type is
that of level 8's theorem. -/
example : type_of% @tableTrig_oddBallTc := by
  intro a ha u v i θ
  rw [oddBallTc_eq_oddRowCoef ha]
  exact tableTrig_oddRowCoef _ i θ

/-! ### The slot functions and the error -/

/-- The integer `l` of a coefficient row: the signed slot `149 - l` of 256 bits. -/
def ballAngCoef (P l : ℕ) : ℤ := signedSlot 256 (149 - l) P

/-- The slot function of the row `(i, τ)` of the table of a field with the coefficient rows
`C`: `oddRowCoef` at the integers `ballAngCoef (C i) l` of the coefficient rows. So the rows are
the elementary rows of minus the coefficients in the part of the component (cosine for the
radial component, sine otherwise), and `0` in the other part. Twin of `oddBallTc`. -/
def ballRowCoef (C : Fin 3 → ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  oddRowCoef (fun k l ↦ ballAngCoef (C k) l) i τ q

/-- The error of the rows against the exact function, for the sum `S` of the absolute
numerators of the data: the rounding of 150 coefficients on the grid `2^-47`, the error of the
first stage against the conversion numbers, and the rounding of the conversion numbers. With
`E` the error of the 150 slots of the first stage and `Y = S · stageWeight M / 2^D` the bound of
the scaled column sums, it is `150/2^48 + ((2^10 + 300/2^g) E + 150 (Y + E)/2^g) / 2^σ`. It is
not the sharpest number of the proof: `abs_tableTrig_ballRowCoef_sub_le` reaches
`(2^10 + 150/2^g) E + 150 Y/2^g` in the bracket, which is smaller by `300 E/2^g`. -/
def ballRowError (S M D r g σ : ℕ) : ℝ :=
  150 / 2 ^ 48 +
    ((2 ^ 10 + 300 / 2 ^ g) * ((S : ℝ) * ballStageWeight M / 2 ^ (D + 62) +
        150 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r)) +
      150 * ((S : ℝ) * stageWeight M / 2 ^ D + (S : ℝ) * ballStageWeight M / 2 ^ (D + 62) +
        150 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r)) / 2 ^ g) / 2 ^ σ

/-- The error of the table rows is nonnegative, for all arguments: every term of
`ballRowError` is a quotient of nonnegative numbers. -/
theorem ballRowError_nonneg (S M D r g σ : ℕ) : 0 ≤ ballRowError S M D r g σ := by
  unfold ballRowError ballStageWeight stageWeight
  positivity

/-- The integer of a coefficient row is the slot of 256 bits less `2^255`. -/
theorem ballAngCoef_eq (P l : ℕ) : ballAngCoef P l = (slot 256 (149 - l) P : ℤ) - 2 ^ 255 := by
  have hb : slotBias 256 = 2 ^ 255 := slotBias_succ 255
  rw [ballAngCoef, signedSlot, hb, Nat.cast_pow, Nat.cast_ofNat]

/-- The slot function with the integers `ballAngCoef` of the coefficient row, written out. By
definition. -/
theorem ballRowCoef_eq (C : Fin 3 → ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) :
    ballRowCoef C i τ q = if τ = decide (i ≠ 0) then
      -∑ l ∈ range 150, ballAngCoef (C i) l *
        oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q
    else 0 := rfl

/-- The slot functions of a field are `oddRowCoef` at the integers of its coefficient rows. By
definition. -/
theorem ballRowCoef_eq_oddRowCoef (C : Fin 3 → ℕ) :
    ballRowCoef C = oddRowCoef fun k l ↦ ballAngCoef (C k) l :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl

/-! ### The packed rows -/

/-- **The packed row is the sum of the packed elementary rows of its coefficients**, for every
slot width, offset, slot function and frequency function: the coefficient `l` is the slot
`idx l` less the offset, and the row holds minus the coefficients. General form of
`oddBallRowPack_eq`. -/
theorem rowPackOf_eq (wd bias : ℕ) (idx freq : ℕ → ℕ) (P : ℕ) (c : Bool) :
    rowPackOf wd bias idx freq P c = ∑ l ∈ range 150, -((slot wd (idx l) P : ℤ) - bias) *
      ((2 : ℤ) ^ (128 * (300 + freq l)) +
        (if c then 1 else -1) * (2 : ℤ) ^ (128 * (300 - freq l))) := by
  have hsub : ∀ x y : ℕ, ((Nat.sub x y : ℕ) : ℤ) - ((Nat.sub y x : ℕ) : ℤ) = x - y := by
    intro x y
    simp only [Nat.sub_eq]
    omega
  unfold rowPackOf
  rw [show ∀ x y : ℤ, Int.sub x y = x - y from fun _ _ ↦ rfl, Int.ofNat_eq_natCast,
    Int.ofNat_eq_natCast, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [oddBallPN_sub, hsub]

/-- Level 8's packed row of an odd table is `rowPackOf` at the slots of 256 bits of the window
of the field, the offset `2^90` and the frequencies of the component. -/
example (P k a : ℕ) (c : Bool) :
    oddBallRowPack P k a c =
      rowPackOf 256 (2 ^ 90) id (oddBallFreq k) (CAS.Numerics.slotWindow 256 (150 * a) 150 P) c :=
  rfl

/-- **The packed slot function of coefficients on elementary rows**, for all integers `κ l`,
all frequencies in `(0, 300]` and both kinds of rows: the row of the slots
`-∑_l κ_l · oddElemRow c (freq l) q` packs to the sum of minus the coefficients times the two
monomials of their frequencies. -/
theorem zPack_neg_sum_oddElemRow {freq : ℕ → ℕ} (hf0 : ∀ l, 0 < freq l)
    (hf : ∀ l < 150, freq l ≤ 300) (κ : ℕ → ℤ) (c : Bool) :
    zPack 128 601 (fun q ↦ -∑ l ∈ range 150, κ l * oddElemRow c (freq l) q) =
      ∑ l ∈ range 150, -κ l * ((2 : ℤ) ^ (128 * (300 + freq l)) +
        (if c then 1 else -1) * (2 : ℤ) ^ (128 * (300 - freq l))) := by
  unfold zPack
  calc ∑ q ∈ range 601, (-∑ l ∈ range 150, κ l * oddElemRow c (freq l) q) * 2 ^ (128 * q)
      = ∑ l ∈ range 150, ∑ q ∈ range 601, -κ l *
          (oddElemRow c (freq l) q * 2 ^ (128 * q)) := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [neg_mul, sum_mul, ← sum_neg_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        ring
    _ = _ := sum_congr rfl fun l hl ↦ by
        rw [← mul_sum, sum_oddElemRow_pack _ (hf0 l) (hf l (mem_range.mp hl))]

/-- **The packed row of a coefficient row is its packed slot function**, for every coefficient
row of 256-bit slots, all frequencies in `(0, 300]` and both kinds of rows, with the integers
`ballAngCoef`. By `rowPackOf_eq` and `zPack_neg_sum_oddElemRow`. -/
theorem rowPackOf_ball_eq_zPack {freq : ℕ → ℕ} (hf0 : ∀ l, 0 < freq l)
    (hf : ∀ l < 150, freq l ≤ 300) (P : ℕ) (c : Bool) :
    rowPackOf 256 (2 ^ 255) (Nat.sub 149) freq P c =
      zPack 128 601 fun q ↦ -∑ l ∈ range 150, ballAngCoef P l * oddElemRow c (freq l) q := by
  have hκ : ∀ l : ℕ, (slot 256 (Nat.sub 149 l) P : ℤ) - ((2 ^ 255 : ℕ) : ℤ) =
      ballAngCoef P l := fun l ↦ by
    rw [ballAngCoef_eq, Nat.sub_eq, Nat.cast_pow, Nat.cast_ofNat]
  rw [rowPackOf_eq, zPack_neg_sum_oddElemRow hf0 hf]
  exact sum_congr rfl fun l _ ↦ by rw [hκ]

/-- **The packed rows are those of the kernel**: the row `(i, τ)` of `ballTableRows` is the
packed slot function `ballRowCoef` of the three coefficient rows, for all nodes, columns and
data rows. Twin of `oddBallTables_get`. -/
theorem ballTableRows_get (w r sh u v M : ℕ) (col : ℕ → ℕ → ℕ) (rad sw : ℕ → ℕ) (i : Fin 3)
    (τ : Bool) :
    (ballTableRows w r sh u v M col rad sw).get i τ =
      zPack 128 601 (ballRowCoef (fun k : Fin 3 ↦
        ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i τ) := by
  have key : ∀ k : Fin 3, ∀ τ : Bool, (ballTableRows w r sh u v M col rad sw).get k τ =
      if τ = decide (k ≠ 0) then
        rowPackOf 256 (2 ^ 255) (Nat.sub 149) (oddBallFreq k)
          (ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) (decide ((k : ℕ) = 0))
      else 0 := by
    intro k τ
    rw [ballTableRows, ballTableRowsOf]
    fin_cases k <;> cases τ <;> simp [TableRows.get]
  rw [key]
  by_cases hτ : τ = decide (i ≠ 0)
  · have e : ballRowCoef (fun k : Fin 3 ↦
        ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i τ =
        fun q ↦ -∑ l ∈ range 150,
          ballAngCoef (ballCoefRow sh (col i) (ballStage w r u v M rad sw i)) l *
            oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q :=
      funext fun q ↦ by rw [ballRowCoef_eq, ite_eq_left hτ]
    rw [ite_eq_left hτ, e, rowPackOf_ball_eq_zPack (fun l ↦ oddBallFreq_pos _ l)
      (fun l hl ↦ oddBallFreq_le hl)]
  · have e : ballRowCoef (fun k : Fin 3 ↦
        ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i τ = fun _ ↦ 0 :=
      funext fun q ↦ by rw [ballRowCoef_eq, ite_eq_right hτ]
    rw [ite_eq_right hτ, e]
    simp only [zPack, zero_mul, sum_const_zero]

/-- Every row vanishes from the slot 601 on, for all coefficient rows. The case of
`oddRowCoef_eq_zero_of_le` at the integers of the coefficient rows. -/
theorem ballRowCoef_eq_zero_of_le (C : Fin 3 → ℕ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : 601 ≤ q) : ballRowCoef C i τ q = 0 := by
  rw [ballRowCoef_eq_oddRowCoef]
  exact oddRowCoef_eq_zero_of_le _ i τ hq

/-- **The rows are symmetric or antisymmetric about the slot 300**, for all coefficient rows:
the reflection hypothesis of the table kernel with the defect `0`. The case of
`abs_oddRowCoef_sub_reflect_le` at the integers of the coefficient rows. -/
theorem abs_ballRowCoef_sub_reflect_le (C : Fin 3 → ℕ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    |(ballRowCoef C i τ q : ℝ) - (if τ then -(ballRowCoef C i τ (600 - q) : ℝ)
      else (ballRowCoef C i τ (600 - q) : ℝ))| ≤ 0 := by
  rw [ballRowCoef_eq_oddRowCoef]
  exact abs_oddRowCoef_sub_reflect_le _ i τ hq

/-! ### The sizes of the coefficients -/

/-- **The absolute values of the integers of a coefficient row add up to at most `ballAbsOf`**,
for every coefficient row: the program adds `|R_l| + 1` over the 150 slots, in the other
order. -/
theorem sum_natAbs_ballAngCoef_le (P : ℕ) :
    ∑ l ∈ range 150, (ballAngCoef P l).natAbs ≤ ballAbsOf P := by
  have hb : slotBias 256 = 2 ^ 255 := slotBias_succ 255
  have e : ∀ l : ℕ, (signedSlot 256 l P).natAbs ≤
      Nat.sub (slot 256 l P) (2 ^ 255) + Nat.sub (2 ^ 255) (slot 256 l P) + 1 := fun l ↦ by
    rw [← hb]
    unfold signedSlot
    simp only [Nat.sub_eq]
    omega
  calc ∑ l ∈ range 150, (ballAngCoef P l).natAbs
      = ∑ l ∈ range 150, (signedSlot 256 (150 - 1 - l) P).natAbs := rfl
    _ = ∑ l ∈ range 150, (signedSlot 256 l P).natAbs :=
        sum_range_reflect (fun l ↦ (signedSlot 256 l P).natAbs) 150
    _ ≤ ∑ l ∈ range 150,
          (Nat.sub (slot 256 l P) (2 ^ 255) + Nat.sub (2 ^ 255) (slot 256 l P) + 1) :=
        sum_le_sum fun l _ ↦ e l
    _ = ballAbsOf P := (natSum_eq_sum 150 _).symm

/-- The real form of `sum_natAbs_ballAngCoef_le`. -/
theorem sum_abs_ballAngCoef_le (P : ℕ) :
    ∑ l ∈ range 150, |(ballAngCoef P l : ℝ)| ≤ (ballAbsOf P : ℝ) := by
  have e : ∀ l : ℕ, |(ballAngCoef P l : ℝ)| = (((ballAngCoef P l).natAbs : ℕ) : ℝ) := fun l ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [sum_congr rfl fun l _ ↦ e l, ← Nat.cast_sum]
  exact Nat.cast_le.mpr (sum_natAbs_ballAngCoef_le P)

/-- **A passing test bounds the three sums**: for all nodes, columns and data rows that pass
`ballTableAbsOk` with the cap `cap`, the sum `ballAbsOf` of the coefficient row of every
component is at most `cap`. -/
theorem ballAbsOf_le_of_ballTableAbsOk {w r sh u v M cap : ℕ} {col : ℕ → ℕ → ℕ}
    {rad sw : ℕ → ℕ} (habs : ballTableAbsOk w r sh u v M col rad sw cap = true) (k : Fin 3) :
    ballAbsOf (ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) ≤ cap := by
  simp only [ballTableAbsOk, Bool.and_eq_true, Nat.ble_eq] at habs
  obtain ⟨⟨h0, h1⟩, h2⟩ := habs
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h3 k with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- **The rows fit in signed slots of 128 bits**, for all nodes, columns and data rows that
pass `ballTableAbsOk` with a cap of at most `2^126`: a slot of a row is at most the sum of the
absolute values of the 150 coefficients, because an elementary row has entries of absolute
value at most one. Twin of `zFits_oddBallTc`. -/
theorem zFits_ballRowCoef {w r sh u v M cap : ℕ} {col : ℕ → ℕ → ℕ} {rad sw : ℕ → ℕ}
    (hcap : cap ≤ 2 ^ 126) (habs : ballTableAbsOk w r sh u v M col rad sw cap = true)
    (i : Fin 3) (τ : Bool) :
    ZFits 128 601 (ballRowCoef (fun k : Fin 3 ↦
      ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i τ) := by
  intro q _
  have hcap' : (cap : ℤ) ≤ 2 ^ 126 := by exact_mod_cast hcap
  have hb : |ballRowCoef (fun k : Fin 3 ↦
      ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i τ q| ≤ (cap : ℤ) := by
    rw [ballRowCoef_eq]
    split_ifs with hτ
    · rw [abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ range 150,
            |ballAngCoef (ballCoefRow sh (col i) (ballStage w r u v M rad sw i)) l *
              oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q|
          ≤ ∑ l ∈ range 150,
              |ballAngCoef (ballCoefRow sh (col i) (ballStage w r u v M rad sw i)) l| :=
            sum_le_sum fun l _ ↦ by
              rw [abs_mul]
              calc _ ≤ |ballAngCoef (ballCoefRow sh (col i)
                      (ballStage w r u v M rad sw i)) l| * 1 :=
                    mul_le_mul_of_nonneg_left (abs_oddElemRow_le _ (oddBallFreq_pos _ _) q)
                      (abs_nonneg _)
                _ = _ := mul_one _
        _ = ((∑ l ∈ range 150, (ballAngCoef (ballCoefRow sh (col i)
              (ballStage w r u v M rad sw i)) l).natAbs : ℕ) : ℤ) := by
            rw [Nat.cast_sum]
            exact sum_congr rfl fun l _ ↦ Int.abs_eq_natAbs _
        _ ≤ (cap : ℤ) := by
            exact_mod_cast (sum_natAbs_ballAngCoef_le _).trans
              (ballAbsOf_le_of_ballTableAbsOk habs i)
    · simp
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  norm_num
  constructor <;> linarith

/-! ### The trigonometric sums of the rows -/

/-- **The trigonometric sum of the rows** is minus the sum of the integers of the coefficient
row on the grid `2^-47` against the angular modes, for all coefficient rows and all `θ`. The
case of `tableTrig_oddRowCoef` at the integers of the coefficient rows. -/
theorem tableTrig_ballRowCoef (C : Fin 3 → ℕ) (i : Fin 3) (θ : ℝ) :
    tableTrig (ballRowCoef C) i θ =
      -∑ l ∈ range 150, (ballAngCoef (C i) l : ℝ) / 2 ^ 47 * oddThetaMode i l θ := by
  rw [ballRowCoef_eq_oddRowCoef]
  exact tableTrig_oddRowCoef _ i θ

/-- **The trigonometric sum of the rows is at most the cap on the grid `2^-47`**, for every
coefficient row whose sum `ballAbsOf` is at most `cap`, and all `θ`: a mode is at most one, so
the sum is at most the sum of the absolute coefficients (PDEAtlas's `abs_sum_mul_le`). -/
theorem abs_tableTrig_ballRowCoef_le (C : Fin 3 → ℕ) (i : Fin 3) (θ : ℝ) {cap : ℕ}
    (h : ballAbsOf (C i) ≤ cap) : |tableTrig (ballRowCoef C) i θ| ≤ (cap : ℝ) / 2 ^ 47 := by
  have hm : ∀ l, |oddThetaMode i l θ| ≤ 1 := fun l ↦ by
    unfold oddThetaMode
    exact PDE.Analysis.abs_trigMode_le_one _ _
  have h47 : (0 : ℝ) < 2 ^ 47 := by positivity
  have hcap : (ballAbsOf (C i) : ℝ) ≤ cap := Nat.cast_le.mpr h
  rw [tableTrig_ballRowCoef, abs_neg]
  calc |∑ l ∈ range 150, (ballAngCoef (C i) l : ℝ) / 2 ^ 47 * oddThetaMode i l θ|
      ≤ (∑ l ∈ range 150, |(ballAngCoef (C i) l : ℝ) / 2 ^ 47|) * 1 :=
        PDE.Analysis.Approximation.abs_sum_mul_le (range 150)
          (fun l ↦ (ballAngCoef (C i) l : ℝ) / 2 ^ 47) (fun l ↦ oddThetaMode i l θ)
          (fun l _ ↦ hm l)
    _ = (∑ l ∈ range 150, |(ballAngCoef (C i) l : ℝ)|) / 2 ^ 47 := by
        rw [mul_one, sum_div]
        exact sum_congr rfl fun l _ ↦ by rw [abs_div, abs_of_pos h47]
    _ ≤ (cap : ℝ) / 2 ^ 47 :=
        div_le_div_of_nonneg_right ((sum_abs_ballAngCoef_le (C i)).trans hcap) h47.le

/-! ### The rounding of a coefficient -/

set_option exponentiation.threshold 400 in
-- the statement of level 8's bound of the packed product has the closed power `2 ^ 290`
/-- **A coefficient is within one half of the integer of the packed product over `2^sh`**, for
all stored columns with `BallConvRows`, every shift `37 ≤ sh < 368`, every first-stage row
`X`, every component and every mode: the integer is `∑_l' x_l' K_jl'` with the rounded slots
`x` of the first stage. The packed product is exact (`signedSlot_massCombination`), it is at
most `2^290` in absolute value (`abs_sum_mul_le_of_bounds`), so the rounding by `2^sh` fits 256
bits (`roundSlotBiased_fits`) and moves it by at most `1/2`
(`abs_roundSlotBiased_sub_le`). -/
theorem abs_ballAngCoef_sub_le {g sh : ℕ} {K : ℕ → ℕ → ℕ → ℤ} {col : ℕ → ℕ → ℕ}
    (hK : BallConvRows g K col) (hsh₁ : 37 ≤ sh) (hsh₂ : sh < 368) (X : ℕ) {c : ℕ}
    (hc : c < 3) {j : ℕ} (hj : j < 150) :
    |(ballAngCoef (ballCoefRow sh (col c) X) j : ℝ) -
        ((∑ l' ∈ range 150, massRounded X l' * K c j l' : ℤ) : ℝ) / 2 ^ sh| ≤ 1 / 2 := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = packedRowCombination massWidth 150 150 (slotBias 67)
      (fun l ↦ slot massWidth l (massSpread X)) (col c) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = slot massWidth (149 - j) H := ⟨_, rfl⟩
  have hw : sh < massWidth := hsh₂
  have hcomb : ((x : ℤ) - slotBias massWidth : ℝ) =
      ((∑ l' ∈ range 150, massRounded X l' * K c j l' : ℤ) : ℝ) := by
    have h := signedSlot_massCombination (H := X) (hK.lt c hc) (hK.slot_eq c hc) (hK.le c hc) hj
    rw [← hH, signedSlot, ← hx] at h
    rw [← h, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hI : |((∑ l' ∈ range 150, massRounded X l' * K c j l' : ℤ) : ℝ)| ≤ 2 ^ 290 := by
    have h := (Int.cast_le (R := ℝ)).mpr (abs_sum_mul_le_of_bounds (H := X) (hK.le c hc) hj)
    rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] at h
  have hz : |(x : ℝ) - slotBias massWidth| < 2 ^ (sh + 254) := by
    have e : (x : ℝ) - slotBias massWidth = ((x : ℤ) - slotBias massWidth : ℝ) := by
      rw [Int.cast_natCast]
    rw [e, hcomb]
    exact hI.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hlo, hlt⟩ := roundSlotBiased_fits (w := massWidth) (o := 256) (b := 254) hw
    (by norm_num) hz
  have h1 := abs_roundSlotBiased_sub_le (o := 256) (by omega : 1 ≤ sh) hw hlo
  have hslot : slot 256 (149 - j) (ballCoefRow sh (col c) X) =
      roundSlotBiased massWidth 256 sh x := by
    rw [ballCoefRow, slot_roundRowOf massWidth 256 sh 8 150 _ (l := 149 - j) (by omega)
      (by norm_num), ← hH, ← hx, Nat.mod_eq_of_lt hlt]
  have e2 : (ballAngCoef (ballCoefRow sh (col c) X) j : ℝ) =
      ((roundSlotBiased massWidth 256 sh x : ℤ) - slotBias 256 : ℝ) := by
    rw [ballAngCoef, signedSlot, hslot, Int.cast_sub, Int.cast_natCast (slotBias 256)]
  rw [hcomb] at h1
  rw [e2]
  exact h1

/-! ### The three steps of the error in real numbers -/

/-- **The error of a conversion with rounded slots and rounded numbers**, for all real numbers:
if `|y_l - x_l / T| ≤ ε_l`, `|K_jl - G κ_lj| ≤ 1` and `∑_j |K_jl| ≤ A` for every `l`, with
`T, G > 0`, then `∑_j |(∑_l x_l K_jl) / (T G) - ∑_l y_l κ_lj|` is at most
`(A / G) ∑_l ε_l + (n / G) ∑_l |y_l|`. A term is `(x_l / T - y_l) K_jl / G` plus
`y_l (K_jl - G κ_lj) / G`. -/
theorem sum_abs_conv_sub_le {n : ℕ} (x y ε : Fin n → ℝ) (Kr κ : Fin n → Fin n → ℝ) {T G A : ℝ}
    (hG : 0 < G) (hxy : ∀ l, |y l - x l / T| ≤ ε l) (hK : ∀ j l, |Kr j l - G * κ l j| ≤ 1)
    (hsum : ∀ l, ∑ j, |Kr j l| ≤ A) :
    ∑ j, |(∑ l, x l * Kr j l) / (T * G) - ∑ l, y l * κ l j| ≤
      A / G * ∑ l, ε l + n / G * ∑ l, |y l| := by
  have hterm : ∀ j l, |x l * Kr j l / (T * G) - y l * κ l j| ≤
      ε l * (|Kr j l| / G) + |y l| * (1 / G) := by
    intro j l
    have e1 : (Kr j l - G * κ l j) / G = Kr j l / G - κ l j := by
      rw [sub_div, mul_div_cancel_left₀ _ hG.ne']
    have e : x l * Kr j l / (T * G) - y l * κ l j =
        (x l / T - y l) * (Kr j l / G) + y l * ((Kr j l - G * κ l j) / G) := by
      rw [e1]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos hG, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hxy l) (div_nonneg (abs_nonneg _) hG.le)
    · rw [abs_mul, abs_div, abs_of_pos hG]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK j l) hG.le)
        (abs_nonneg _)
  have hj : ∀ j, |(∑ l, x l * Kr j l) / (T * G) - ∑ l, y l * κ l j| ≤
      ∑ l, (ε l * (|Kr j l| / G) + |y l| * (1 / G)) := by
    intro j
    rw [sum_div, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ hterm j l)
  calc ∑ j, |(∑ l, x l * Kr j l) / (T * G) - ∑ l, y l * κ l j|
      ≤ ∑ j, ∑ l, (ε l * (|Kr j l| / G) + |y l| * (1 / G)) := sum_le_sum fun j _ ↦ hj j
    _ = ∑ l, ∑ j, (ε l * (|Kr j l| / G) + |y l| * (1 / G)) := sum_comm
    _ = ∑ l, (ε l * ((∑ j, |Kr j l|) / G) + |y l| * (n / G)) := by
        refine sum_congr rfl fun l _ ↦ ?_
        rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ ∑ l, (ε l * (A / G) + |y l| * (n / G)) := by
        refine sum_le_sum fun l _ ↦ add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hsum l) hG.le)
          ((abs_nonneg _).trans (hxy l))
    _ = A / G * ∑ l, ε l + n / G * ∑ l, |y l| := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]
        ring

/-- **Two sums of modes with nearby coefficients**, for all real numbers and modes of absolute
value at most one: `|-∑_j (R_j / p) Θ_j + (∑_j a_j Θ_j) / q|` is at most
`∑_j |a_j / q - R_j / p|`. The two sums are one sum of the differences of the coefficients
against the modes, and that is PDEAtlas's `abs_sum_mul_le` with the bound `1`. -/
theorem abs_neg_sum_sub_le {n : ℕ} (R a Θ : Fin n → ℝ) (p q : ℝ) (hΘ : ∀ j, |Θ j| ≤ 1) :
    |(-∑ j, R j / p * Θ j) - -(∑ j, a j * Θ j) / q| ≤ ∑ j, |a j / q - R j / p| := by
  have e : (-∑ j, R j / p * Θ j) - -(∑ j, a j * Θ j) / q =
      ∑ j, (a j / q - R j / p) * Θ j := by
    rw [neg_div, sub_neg_eq_add, sum_div, neg_add_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e]
  exact (PDE.Analysis.Approximation.abs_sum_mul_le univ (fun j ↦ a j / q - R j / p) Θ
    (fun j _ ↦ hΘ j)).trans (le_of_eq (mul_one _))

/-- **One coefficient on two grids**, for all real numbers with `p, Q > 0` and
`P p = T G Q`: if `|R - I / P| ≤ 1/2`, then `|a / Q - R / p|` is at most
`1/2 / p + |I / (T G) - a| / Q`. -/
theorem abs_div_sub_div_le {R I a P T G Q p : ℝ} (hp : 0 < p) (hQ : 0 < Q)
    (hPp : P * p = T * G * Q) (hR : |R - I / P| ≤ 1 / 2) :
    |a / Q - R / p| ≤ 1 / 2 / p + |I / (T * G) - a| / Q := by
  have e1 : I / P / p = I / (T * G) / Q := by rw [div_div, div_div, hPp]
  have e : a / Q - R / p = -((R - I / P) / p) - (I / (T * G) - a) / Q := by
    rw [sub_div, sub_div, e1]
    ring
  rw [e]
  calc |-((R - I / P) / p) - (I / (T * G) - a) / Q|
      ≤ |-((R - I / P) / p)| + |(I / (T * G) - a) / Q| := abs_sub _ _
    _ = |R - I / P| / p + |I / (T * G) - a| / Q := by
        rw [abs_neg, abs_div, abs_div, abs_of_pos hp, abs_of_pos hQ]
    _ ≤ 1 / 2 / p + |I / (T * G) - a| / Q :=
        add_le_add (div_le_div_of_nonneg_right hR hp.le) le_rfl

/-! ### The rows against the exact function -/

/-- The compactified radius of the node `r = 32 u / v` of a field of scale 22 is
`ballBeta u v`. -/
theorem arctan_node_eq_ballBeta {M : ℕ} (B : CandidateCoefficients M 150) (hs : B.scale = 22)
    (u v : ℕ) : Real.arctan (32 * (u : ℝ) / v / B.scale) = ballBeta u v := by
  rw [hs, ballBeta]
  congr 1
  ring

/-- **A scaled column sum is at most the sum of the absolute numerators of its column times
`stageWeight M / 2^D`**, for every stored odd field with `FieldRows`, every component, column
and `β`: the scaled column sum is the sum of the numerators over `2^D` against the numbers
`ballMode` (`sum_stageData_mul_ballMode`), which are at most `stageWeight M`
(`abs_ballMode_le`). -/
theorem abs_stageScale_mul_cos_mul_columnValue_le {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (c : Fin 3) (l : Fin 150)
    (β : ℝ) :
    |stageScale c l * (Real.cos β * B.columnValue c l β)| ≤
      (∑ k : Fin (stageCount M c), |(signedSlot w l (stageData w M rad sw c k) : ℝ)|) *
        stageWeight M / 2 ^ D := by
  have hs := stageScale_ne_zero c l
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  have hW : (4 * (M : ℝ) + 10) / 2 ^ 11 ≤ stageWeight M := by
    rw [stageWeight]
    linarith
  have e : ∀ s m : ℝ, stageScale c l * (s / (stageScale c l * 2 ^ D) * m) = s / 2 ^ D * m := by
    intro s m
    calc stageScale c l * (s / (stageScale c l * 2 ^ D) * m)
        = stageScale c l / stageScale c l * (s / 2 ^ D * m) := by ring
      _ = s / 2 ^ D * m := by rw [div_self hs, one_mul]
  rw [← sum_stageData_mul_ballMode hB c l β, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  rw [e, abs_mul, abs_div, abs_of_pos h2D]
  calc |(signedSlot w l (stageData w M rad sw c k) : ℝ)| / 2 ^ D * |ballMode M β c k|
      ≤ |(signedSlot w l (stageData w M rad sw c k) : ℝ)| / 2 ^ D * stageWeight M :=
        mul_le_mul_of_nonneg_left ((abs_ballMode_le β k.isLt).trans hW)
          (div_nonneg (abs_nonneg _) h2D.le)
    _ = |(signedSlot w l (stageData w M rad sw c k) : ℝ)| * stageWeight M / 2 ^ D := by ring

/-- **The trigonometric sums of the rows against the exact function.** For a stored odd field
of scale 22 with `M ≤ 300` radial modes and 150 columns with data rows `FieldRows` on the grid
`2^-D` in slots of width `w = r + 127`, stored columns with `BallConvRows` on the grid `2^-g`,
a shift `37 ≤ sh < 368` with `sh + 47 = (D - r) + g + σ`, a bound `S` of the sums of the
absolute numerators of the three components, and every node `r = 32 u / v`: the trigonometric
sum of the rows of every component is within `ballRowError S M D r g σ` of
`ballTableExact σ u v`, at every `θ`. The three steps are `abs_neg_sum_sub_le`,
`abs_div_sub_div_le` with `abs_ballAngCoef_sub_le`, and `sum_abs_conv_sub_le` with the first
stage (`abs_columnValue_sub_ballStage_le`). -/
theorem abs_tableTrig_ballRowCoef_sub_le {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d r g σ sh S : ℕ} {rad sw : ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℤ} {col : ℕ → ℕ → ℕ}
    (hB : FieldRows B D w d rad sw) (hs : B.scale = 22) (hM : M ≤ 300) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D) (hd : 4 * (2 * M * 2 ^ 63) * d < 2 ^ w)
    (hK : BallConvRows g K col) (hsh : sh + 47 = (D - r) + g + σ) (hsh₁ : 37 ≤ sh)
    (hsh₂ : sh < 368)
    (hS : ∀ c : Fin 3, ∑ l : Fin 150, ∑ k : Fin (stageCount M c),
      |(signedSlot w l (stageData w M rad sw c k) : ℝ)| ≤ S)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (i : Fin 3) (θ : ℝ) :
    |tableTrig (ballRowCoef fun k : Fin 3 ↦
        ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i θ -
      B.ballTableExact σ u v i θ| ≤ ballRowError S M D r g σ := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ballStage w r u v M rad sw i := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ballBeta u v := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ (D - r) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ g := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    positivity
  have h47 : (0 : ℝ) < 2 ^ 47 := by positivity
  have hσ : (0 : ℝ) < 2 ^ σ := by positivity
  -- the two sides as sums of modes
  have htrig := tableTrig_ballRowCoef (fun k : Fin 3 ↦
    ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i θ
  have hex : B.ballTableExact σ u v i θ =
      -(∑ j : Fin 150, B.thetaCoef β i j * oddThetaMode i j θ) / 2 ^ σ := by
    rw [ballTableExact_eq_sum, arctan_node_eq_ballBeta B hs, hβ]
  rw [htrig, hex, ← hX, ← Fin.sum_univ_eq_sum_range
    (fun l ↦ (ballAngCoef (ballCoefRow sh (col i) X) l : ℝ) / 2 ^ 47 * oddThetaMode i l θ) 150]
  -- the first step: the coefficients
  have hΘ : ∀ j : Fin 150, |oddThetaMode i j θ| ≤ 1 := fun j ↦ by
    unfold oddThetaMode
    exact PDE.Analysis.abs_trigMode_le_one _ _
  have step1 := abs_neg_sum_sub_le
    (fun j : Fin 150 ↦ (ballAngCoef (ballCoefRow sh (col i) X) j : ℝ))
    (fun j : Fin 150 ↦ B.thetaCoef β i j) (fun j : Fin 150 ↦ oddThetaMode i j θ) (2 ^ 47)
    (2 ^ σ) hΘ
  refine step1.trans ?_
  -- the second step: the rounding of each coefficient
  have hPp : (2 : ℝ) ^ sh * 2 ^ 47 = T * G * 2 ^ σ := by
    rw [hT, hG, ← pow_add, ← pow_add, ← pow_add, hsh]
  have hI : ∀ j : Fin 150,
      ((∑ l' ∈ range 150, massRounded X l' * K i j l' : ℤ) : ℝ) =
        ∑ l : Fin 150, (massRounded X l : ℝ) * (K i j l : ℝ) := fun j ↦ by
    rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range
      (fun l' ↦ ((massRounded X l' * K i j l' : ℤ) : ℝ)) 150]
    exact sum_congr rfl fun l _ ↦ Int.cast_mul _ _
  have step2 : ∀ j : Fin 150,
      |B.thetaCoef β i j / 2 ^ σ - (ballAngCoef (ballCoefRow sh (col i) X) j : ℝ) / 2 ^ 47| ≤
        1 / 2 / 2 ^ 47 + |(∑ l : Fin 150, (massRounded X l : ℝ) * (K i j l : ℝ)) / (T * G) -
          B.thetaCoef β i j| / 2 ^ σ := fun j ↦ by
    have hR := abs_ballAngCoef_sub_le hK hsh₁ hsh₂ X i.isLt j.isLt
    rw [hI j] at hR
    exact abs_div_sub_div_le h47 hσ hPp hR
  -- the third step: the conversion
  have hxy : ∀ l : Fin 150,
      |stageScale i l * (Real.cos β * B.columnValue i l β) - (massRounded X l : ℝ) / T| ≤
        (∑ k : Fin (stageCount M i), |(signedSlot w l (stageData w M rad sw i k) : ℝ)|) *
          ballStageWeight M / 2 ^ (D + 62) + (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := fun l ↦ by
    rw [hβ, hX, hT]
    exact abs_columnValue_sub_ballStage_le hB hM hr hrw hrD hd hu hv i l
  have hsum : ∀ l : Fin 150, ∑ j : Fin 150, |(K i j l : ℝ)| ≤ G * 2 ^ 10 + 150 := fun l ↦ by
    have h := hK.sum_le i i.isLt l l.isLt
    have h' : ((∑ j ∈ range 150, (K i j l).natAbs : ℕ) : ℝ) ≤
        ((2 ^ (g + 10) + 150 : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ (((K i j l).natAbs : ℕ) : ℝ)) 150] at h'
    have e : ∀ j : Fin 150, |(K i j l : ℝ)| = (((K i j l).natAbs : ℕ) : ℝ) := fun j ↦ by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [sum_congr rfl fun j _ ↦ e j, hG]
    refine h'.trans (le_of_eq ?_)
    push_cast
    ring
  have hnear : ∀ j l : Fin 150, |(K i j l : ℝ) - G * ballConv i l j| ≤ 1 := fun j l ↦ by
    rw [hG]
    exact hK.near i l j
  have step3 := sum_abs_conv_sub_le (fun l : Fin 150 ↦ (massRounded X l : ℝ))
    (fun l : Fin 150 ↦ stageScale i l * (Real.cos β * B.columnValue i l β))
    (fun l : Fin 150 ↦
      (∑ k : Fin (stageCount M i), |(signedSlot w l (stageData w M rad sw i k) : ℝ)|) *
        ballStageWeight M / 2 ^ (D + 62) + (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r))
    (fun j l : Fin 150 ↦ (K i j l : ℝ)) (fun l j : Fin 150 ↦ ballConv i l j) (T := T) hG0 hxy
    hnear hsum
  -- the two sums of the data
  have hbW : (0 : ℝ) ≤ ballStageWeight M := by
    rw [ballStageWeight]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (S : ℝ) * ballStageWeight M / 2 ^ (D + 62) +
      150 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (S : ℝ) * stageWeight M / 2 ^ D := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hεsum : ∑ l : Fin 150,
      ((∑ k : Fin (stageCount M i), |(signedSlot w l (stageData w M rad sw i k) : ℝ)|) *
        ballStageWeight M / 2 ^ (D + 62) + (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r)) ≤ E := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
      ← sum_mul, hE]
    refine add_le_add ?_ (le_of_eq ?_)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hS i) hbW) (by positivity)
    · rw [Nat.cast_ofNat]
      ring
  have hysum : ∑ l : Fin 150, |stageScale i l * (Real.cos β * B.columnValue i l β)| ≤ Y := by
    have hW0 : (0 : ℝ) ≤ stageWeight M := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_stageWeight M)
    calc ∑ l : Fin 150, |stageScale i l * (Real.cos β * B.columnValue i l β)|
        ≤ ∑ l : Fin 150,
            (∑ k : Fin (stageCount M i), |(signedSlot w l (stageData w M rad sw i k) : ℝ)|) *
              stageWeight M / 2 ^ D :=
          sum_le_sum fun l _ ↦ abs_stageScale_mul_cos_mul_columnValue_le hB i l β
      _ = (∑ l : Fin 150, ∑ k : Fin (stageCount M i),
            |(signedSlot w l (stageData w M rad sw i k) : ℝ)|) * stageWeight M / 2 ^ D := by
          rw [← sum_div, ← sum_mul]
      _ ≤ Y := by
          rw [hY]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hS i) hW0) (by positivity)
  -- the total
  have hconv : ∑ j : Fin 150,
      |(∑ l : Fin 150, (massRounded X l : ℝ) * (K i j l : ℝ)) / (T * G) - B.thetaCoef β i j| ≤
        (G * 2 ^ 10 + 150) / G * E + 150 / G * Y := by
    refine step3.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hεsum (div_nonneg (by positivity) hG0.le)
    · rw [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hysum (div_nonneg (by norm_num) hG0.le)
  have hAG : (G * 2 ^ 10 + 150) / G = 2 ^ 10 + 150 / G := by
    rw [add_div, mul_div_cancel_left₀ _ hG0.ne']
  have hfinal : (2 ^ 10 + 150 / G) * E + 150 / G * Y ≤
      (2 ^ 10 + 300 / G) * E + 150 * (Y + E) / G := by
    have h1 : (2 ^ 10 + 300 / G) * E + 150 * (Y + E) / G -
        ((2 ^ 10 + 150 / G) * E + 150 / G * Y) = 300 / G * E := by ring
    have h2 : 0 ≤ 300 / G * E := mul_nonneg (div_nonneg (by norm_num) hG0.le) hE0
    linarith
  calc ∑ j : Fin 150,
        |B.thetaCoef β i j / 2 ^ σ - (ballAngCoef (ballCoefRow sh (col i) X) j : ℝ) / 2 ^ 47|
      ≤ ∑ j : Fin 150, (1 / 2 / 2 ^ 47 +
          |(∑ l : Fin 150, (massRounded X l : ℝ) * (K i j l : ℝ)) / (T * G) -
            B.thetaCoef β i j| / 2 ^ σ) := sum_le_sum fun j _ ↦ step2 j
    _ = 150 / 2 ^ 48 + (∑ j : Fin 150,
          |(∑ l : Fin 150, (massRounded X l : ℝ) * (K i j l : ℝ)) / (T * G) -
            B.thetaCoef β i j|) / 2 ^ σ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
          Nat.cast_ofNat]
        ring
    _ ≤ 150 / 2 ^ 48 + ((2 ^ 10 + 300 / G) * E + 150 * (Y + E) / G) / 2 ^ σ := by
        rw [hAG] at hconv
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (hconv.trans hfinal) hσ.le)
    _ = ballRowError S M D r g σ := by
        rw [ballRowError, hE, hY, hG]
        ring

/-- **The exact function is at most the cap on the grid `2^-47` plus the error of the rows**,
under the hypotheses of `abs_tableTrig_ballRowCoef_sub_le` and a passing test
`ballTableAbsOk` with the cap `cap`: the trigonometric sum of the rows is at most
`cap / 2^47` (`abs_tableTrig_ballRowCoef_le`). Twin of `abs_nodeTableExact_le`. -/
theorem abs_ballTableExact_le {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d r g σ sh S cap : ℕ} {rad sw : ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℤ} {col : ℕ → ℕ → ℕ}
    (hB : FieldRows B D w d rad sw) (hs : B.scale = 22) (hM : M ≤ 300) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D) (hd : 4 * (2 * M * 2 ^ 63) * d < 2 ^ w)
    (hK : BallConvRows g K col) (hsh : sh + 47 = (D - r) + g + σ) (hsh₁ : 37 ≤ sh)
    (hsh₂ : sh < 368)
    (hS : ∀ c : Fin 3, ∑ l : Fin 150, ∑ k : Fin (stageCount M c),
      |(signedSlot w l (stageData w M rad sw c k) : ℝ)| ≤ S)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (habs : ballTableAbsOk w r sh u v M col rad sw cap = true) (i : Fin 3) (θ : ℝ) :
    |B.ballTableExact σ u v i θ| ≤ (cap : ℝ) / 2 ^ 47 + ballRowError S M D r g σ := by
  have h1 := abs_tableTrig_ballRowCoef_sub_le hB hs hM hr hrw hrD hd hK hsh hsh₁ hsh₂ hS hu hv
    i θ
  have h2 := abs_tableTrig_ballRowCoef_le (fun k : Fin 3 ↦
    ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i θ
    (ballAbsOf_le_of_ballTableAbsOk habs i)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = tableTrig (ballRowCoef fun k : Fin 3 ↦
      ballCoefRow sh (col k) (ballStage w r u v M rad sw k)) i θ := ⟨_, rfl⟩
  rw [← ht] at h1 h2
  calc |B.ballTableExact σ u v i θ| = |t - (t - B.ballTableExact σ u v i θ)| := by
        rw [sub_sub_cancel]
    _ ≤ |t| + |t - B.ballTableExact σ u v i θ| := abs_sub _ _
    _ ≤ (cap : ℝ) / 2 ^ 47 + ballRowError S M D r g σ := add_le_add h2 h1

/-! ### The sum of the absolute numerators from the kernel check -/

/-- **A passing check of the data gives the hypothesis on `S`**, for all widths and rows that
pass `stageAbsSumCheck w S`, with 300 radial modes: for every component the sum over the 150
columns and the terms of the first stage of the absolute numerators is at most `S`. By
`sum_sum_abs_signedSlot_stageData_eq` and `stageAbsSum_le_of_stageAbsSumCheck`. The statement
is about the first-stage data `stageData` only, with no table row in it: it is the unscaled
form of `sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck` (`StageSound.lean`), whose
last two steps are this argument. -/
theorem stage_abs_sum_le_of_check {w S : ℕ} {rad sw : ℕ → ℕ}
    (h : stageAbsSumCheck w S rad sw = true) (c : Fin 3) :
    ∑ l : Fin 150, ∑ k : Fin (stageCount 300 c),
      |(signedSlot w l (stageData w 300 rad sw c k) : ℝ)| ≤ S := by
  rw [sum_sum_abs_signedSlot_stageData_eq w rad sw c]
  exact Nat.cast_le.mpr (stageAbsSum_le_of_stageAbsSumCheck h c)

end NavierStokes.Nonuniqueness.Exact.OddFields
