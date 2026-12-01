/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientProjection
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientFinal
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowConstant
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import Upstream.SymLean.Numerics.SandwichLDL

/-!
# The gradient form from the stored values at the November sizes, and the 25 odd inverse fields

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through Remark 8
(p. 33), a matrix above the Gram matrix `D_φ i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of
the 25 odd inverse fields in the order of quadratic forms, and a bound of the number
`d₀ = ‖∇v̄‖²` of the eigenfunction. Both come from stored values of the 77 batches of the
gradient rows. Which numbers do the 77 checks give for a family of stored odd fields, and which
integer matrix for the 25 fields?

## The idea

The general bound of the gradient form from the stored values of the batches
(`sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored`) is applied once, for every family of
stored odd fields with 300 by 150 modes and the scale 22 whose rounded rows are on the grid
`2⁻⁵²`: the trapezoid rule with 306 intervals read from the words of the rule 612, the table
`oddReciprocalTable`, 77 batches of four rows and `η = 2⁻¹⁰` in the Young step. A slot of a
rounded row over `2⁵²` is within `gradientSlotError` of the exact slot, which is the rational
number `gradDeltaOf D d` for data on the grid `2^-D` with numerators at most `d`; any rational
number `δ` above that error may take its place. With `rowFormFiveConstant 150 ≤ 2³¹` and
`π ≤ 3.141593`, the gradient form of `n` fields is at most `κ₁ cᵀ G c + κ₂ |c|²` for the stored
matrix `G` (the sum of the stored values of the batches), with `κ₁ ≈ 0.0888 / 2¹⁰⁴` and
`κ₂ = gradKappa₂Of n δ`. The number `π` enters the bound as a factor of a bracket whose sign is
not known in advance. If the gradient form is not negative, the bracket is not negative, and
`π` may be replaced by a larger number. So the sign of the form is a hypothesis of the general
statement.

For the 25 odd inverse fields the data are on the grid `2⁻¹¹¹` with numerators at most `2¹¹⁰`
(`fieldRows`), in slots of 186 bits rounded by `2⁵⁹`. The slot error is `gradDelta ≈ 8.2·10⁻¹⁶`,
`κ₂ ≈ 2.8·10⁻⁴`, and the form is an integral of squares. The rational matrix `κ₁ G + κ₂ I` is
rounded down on the grid `2⁻³⁰` and 25 units are added on the diagonal (`floorUpper`).

## Main results

* `gradEta`, `gradDeltaOf`, `gradDelta`, `gradKappa₁`, `gradKappa₂Of`, `gradKappa₂`: the
  constants, as rational numbers; `gradDelta` is `gradDeltaOf 111 (2^110)` and `gradKappa₂` is
  `gradKappa₂Of 25 gradDelta`.
* `gradientSlotError_nonneg` (scope: all sizes and all weights `Wt ≥ 0`): the slot error is not
  negative.
* `gradientSlotError_eq_gradDeltaOf` (all grids `2^-D`, all roundings `2^r` with `D - r = 52`,
  all numerator bounds `d`): the slot error of fields with 300 radial modes is `gradDeltaOf D d`.
* `sum_integral_fderiv_le_storedGram` (scope: all families of `n` stored odd fields with 300 by
  150 modes of scale 22; all data rows `FieldRows` on a grid `2^-D` in slots of width
  `w = r + 127` with `D - r = 52`, `1 ≤ r ≤ D` and a numerator bound that meets the two fit
  conditions; all rational `δ` above the slot error; all stored values that pass the 77 checks;
  all `c` at which the gradient form is not negative):
  `∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k v_i, ∂_k v_j⟩ ≤ κ₁ cᵀ G c + gradKappa₂Of n δ · |c|²`.
* `integral_sum_inner_fderiv_le_storedGram` (the same scope, for one stored odd field `B`):
  `∫ ∑_k ⟨∂_k B, ∂_k B⟩ ≤ κ₁ G + gradKappa₂Of 1 δ`, with `G` the stored total of the 77 batches.
  The bounds of the eigenfunction (`EigenGradientFinal.lean`) and of the trial of (4.87)
  (`AuxiliaryGradientFinal.lean`) are its cases.
* `gradientCheck_eq` (all `n`, all rows `rad`, `sw`, all batches and stored values): the check
  of a batch in terms of the general programs.

The others are for one example, the November data, and all stored values `sums` that pass the
77 checks `gradientCheck 25 rad sw`.

* `sum_integral_fderiv_rawInverseOdd_nonneg` (all `c`): the gradient form is not negative.
* `sum_integral_fderiv_rawInverseOdd_le`:
  `∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ ≤ κ₁ cᵀ G c + κ₂ |c|²`.
* `gradUpperQ`, `sum_integral_fderiv_rawInverseOdd_le_gradUpperQ`: the rational upper matrix
  `κ₁ G + κ₂ I` and the same bound as a form of that matrix.
* `gradVz`, `sum_integral_fderiv_rawInverseOdd_le_gradVz`: the integer matrix `gradVz sums` on
  the grid `2⁻³⁰`, and `∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ ≤ cᵀ (gradVz sums / 2³⁰) c` for every `c`.

## Relations

`sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored` (`Exact/OddFields/GradientFinal.lean`),
`FiniteRank.storedGram` (`Exact/OddFields/GradientTotal.lean`), `gradientSlotError`
(`GradientSound.lean`), `gradientWeight` (`GradientCoefs.lean`), `gradientWeight_nonneg`
(`GradientModeRows.lean`), `slopeWeightMax` (`GradientPrograms.lean`),
`rowFormFiveConstant_le_two_pow` (`GradientRowConstant.lean`), `fieldRows` (`Bounds.lean`),
`gradientCheck`, `oddReciprocalTable_check` (`GradientPrograms.lean` of this folder),
`wordsSound_trigTableLiteral612` (`Profile/FiniteRank/InteractionTables.lean`),
`November.integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd`
(`Exact/Candidates/OddGradientProjection.lean`) for the sign of the form,
`FiniteRank.dotProduct_smul_add_diagonal_mulVec` (`Exact/Trial/MassFinal.lean`), and
`CAS.Numerics.floorUpper` with `dotProduct_mulVec_le_floorUpper` (staged in
`Upstream/SymLean/Numerics/SandwichLDL.lean`). The twin for the mass form is `MassFinal.lean`
of this folder. The 77 checks of the 25 fields are the family `GradRows00.lean` to
`GradRows76.lean` with `GradSums.lean`. `November.dotProduct_gramGradOdd_mulVec_le_of_raw`
(`Exact/Candidates/OddGradientProjection.lean`) turns an upper matrix of `D_φ` into one of the
Gram matrix `D⊥` of the projected fields, which is what (4.82) needs.
`ExactCert/OddMatrix/GradientTest.lean` evaluates `gradUpperQ` in the kernel, so `gradKappa₁`
and `gradKappa₂` are closed rational numbers. The instance of
`sum_integral_fderiv_le_storedGram` for the eigenfunction is in `EigenGradientFinal.lean`.

## What stays open

The bounds are from above only: they do not enclose the entries of `D_φ`. This module does not
import the batches; it holds for any stored values that pass their checks. The general
statement asks for the sign of the form at `c`; it does not prove it for a family. The bounds
of the masses `⟨Φ_j, v̄⟩` that the late projection needs are not in this module: they are
`abs_massPhiVbar_le` (`CrossFinal.lean`). (4.82) is not proved here either: it is
`OddMatrix.grad_amplification_le` (`ExactCert/OddMatrix/GradientTest.lean`), with no hypothesis.
`gradientSlotError_nonneg` belongs next to `gradientSlotError` in
`Exact/OddFields/GradientSound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd rawInverseOdd_scale)
open NavierStokes.SpectralProfile (trigTableLiteral612)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients stageWeight
  rowFormFiveConstant_le_two_pow)
open scoped RealInnerProductSpace Matrix

/-! ### The constants -/

/-- The parameter `η = 2⁻¹⁰` of the Young step. -/
def gradEta : ℚ := 1 / 2 ^ 10

/-- The slot error of the rounded gradient rows of a stored odd field with 300 radial modes, as
a rational number: for data on the grid `2^-D` with numerators at most `d` and rounded rows on
the grid `2⁻⁵²` it is `gradientSlotError 300 D r d (gradientWeight 300)` with `D - r = 52`
(`gradientSlotError_eq_gradDeltaOf`). The sum in the inner bracket is `gradientWeight 300`,
about `10.94`. -/
def gradDeltaOf (D d : ℕ) : ℚ :=
  2 * 300 * ((d : ℚ) / 2 ^ D * ((4 * 300 + 10) / 2 ^ 11 + 2 + 8 +
      (4 * (2 * 300 + 2) ^ 2 + 8 * (2 * 300 + 2) + 20) / 2 ^ 22)) * (1 / 2 ^ 62) +
    (1 / 2 + 1 / 2 ^ 63) / 2 ^ 52

/-- The bound of the slot errors of the rounded gradient rows of the odd inverse fields:
`gradientSlotError 300 111 59 (2^110) (gradientWeight 300)` as a rational number,
`gradDeltaOf 111 (2^110)`, about `8.2·10⁻¹⁶`. -/
def gradDelta : ℚ := gradDeltaOf 111 (2 ^ 110)

/-- The coefficient `κ₁` of the stored Gram matrix in the upper matrix of the gradient form:
`4 · 3.141593 · 22³ · 3.141593 / (4 · 306) · (1 + η) · 2¹⁹² / (2¹⁹⁵ (22 · 2⁵²)²)`, about
`0.0888 / 2¹⁰⁴`. It is the same for every family whose rounded rows are on the grid `2⁻⁵²`. -/
def gradKappa₁ : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 * ((3141593 / 1000000) / (4 * 306)) *
    ((1 + gradEta) * (1 / (2 ^ 195 * (22 * 2 ^ 52) ^ 2)) * 2 ^ 192)

/-- The coefficient `κ₂` of the identity in the upper matrix of the gradient form of `n` fields
whose slot errors are at most `δ`: the rounding of the 77 stored values, `κ₁ · 77 n`, and the
slot errors, `4 · 3.141593 · 22³ · 3.141593 / (4 · 306) · (1 + 1/η) · 2 · 306 · 2³¹ ·
(2¹⁷ δ / 22)² n`. -/
def gradKappa₂Of (n : ℕ) (δ : ℚ) : ℚ :=
  gradKappa₁ * (n * 77) +
    4 * (3141593 / 1000000) * 22 ^ 3 * ((3141593 / 1000000) / (4 * 306)) *
      ((1 + 1 / gradEta) * (2 * 306 * (2 ^ 31 * ((2 ^ 17 / 22 * δ) ^ 2 * n))))

/-- The coefficient `κ₂` of the identity in the upper matrix of the gradient form of the 25 odd
inverse fields: `gradKappa₂Of 25 gradDelta`, about `2.8·10⁻⁴`. -/
def gradKappa₂ : ℚ := gradKappa₂Of 25 gradDelta

/-! ### The gradient form of a family from the stored values -/

/-- **The slot error is not negative** for every weight `Wt ≥ 0`: both of its terms are
quotients of numbers that are not negative. -/
theorem gradientSlotError_nonneg (M D r d : ℕ) {Wt : ℝ} (hWt : 0 ≤ Wt) :
    0 ≤ gradientSlotError M D r d Wt := by
  unfold gradientSlotError
  exact add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity)) hWt)) (by positivity))
    (by positivity)

/-- **The slot error as a rational number**: for 300 radial modes, data on the grid `2^-D`
with numerators at most `d`, and a rounding `2^r` with `D - r = 52`,
`gradientSlotError 300 D r d (gradientWeight 300)` is `gradDeltaOf D d`, by the arithmetic of
the definitions. -/
theorem gradientSlotError_eq_gradDeltaOf {D r : ℕ} (hg : D - r = 52) (d : ℕ) :
    gradientSlotError 300 D r d (gradientWeight 300) = (gradDeltaOf D d : ℝ) := by
  unfold gradientSlotError gradientWeight stageWeight slopeWeightMax gradDeltaOf
  rw [hg]
  push_cast
  ring

/-- The arithmetic of the gradient bound, for real numbers: if `0 ≤ L` and
`L ≤ 4 π₀ q (π₀ / N₄) (A X + B N₂ C₀ E₀)` with `0 < π₀ ≤ π₁`, `q, N₄ > 0`, `B, N₂ ≥ 0`,
`C₀ ≤ C₁`, `0 ≤ C₁` and `0 ≤ E₀ ≤ E₁`, then `L ≤ 4 π₁ q (π₁ / N₄) (A X + B N₂ C₁ E₁)`. The
bracket is not negative because `L` is not, so the factor in front may grow; no sign of `A X`
is asked. -/
private theorem grad_bound_mono {π₀ π₁ q N₄ A X B N₂ C₀ C₁ E₀ E₁ L : ℝ} (hπ0 : 0 < π₀)
    (hπ : π₀ ≤ π₁) (hq : 0 < q) (hN₄ : 0 < N₄) (hB : 0 ≤ B) (hN₂ : 0 ≤ N₂) (hC : C₀ ≤ C₁)
    (hC₁ : 0 ≤ C₁) (hE0 : 0 ≤ E₀) (hE : E₀ ≤ E₁) (hL : 0 ≤ L)
    (hle : L ≤ 4 * π₀ * q * (π₀ / N₄) * (A * X + B * (N₂ * (C₀ * E₀)))) :
    L ≤ 4 * π₁ * q * (π₁ / N₄) * (A * X + B * (N₂ * (C₁ * E₁))) := by
  have hπ1 : 0 < π₁ := hπ0.trans_le hπ
  have hP0 : 0 < 4 * π₀ * q * (π₀ / N₄) := by positivity
  have hP1 : 0 ≤ 4 * π₁ * q * (π₁ / N₄) := by positivity
  have hP : 4 * π₀ * q * (π₀ / N₄) ≤ 4 * π₁ * q * (π₁ / N₄) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) hq.le)
      (div_le_div_of_nonneg_right hπ hN₄.le) (div_nonneg hπ0.le hN₄.le)
      (mul_nonneg (mul_nonneg (by norm_num) hπ1.le) hq.le)
  have hBr0 : 0 ≤ A * X + B * (N₂ * (C₀ * E₀)) :=
    (mul_nonneg_iff_of_pos_left hP0).mp (hL.trans hle)
  have hBr : A * X + B * (N₂ * (C₀ * E₀)) ≤ A * X + B * (N₂ * (C₁ * E₁)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul hC hE hE0 hC₁) hN₂) hB)
  exact hle.trans
    ((mul_le_mul_of_nonneg_right hP hBr0).trans (mul_le_mul_of_nonneg_left hBr hP1))

-- the constants have closed powers of two up to `2^195`
set_option exponentiation.threshold 400 in
/-- **The gradient form of a family of stored odd fields at the sizes of the November data.**
Let `F j` be `n` stored odd fields with 300 by 150 modes and the scale 22, with data rows
`FieldRows` on the grid `2^-D` in slots of width `w = r + 127`, `1 ≤ r ≤ D`, such that the
rounded rows are on the grid `2⁻⁵²` (`D - r = 52`), and with a numerator bound `d` that meets
the two fit conditions. Let `δ` be a rational number above the slot error
`gradientSlotError 300 D r d (gradientWeight 300)`. If the stored values `sums` pass the 77
checks of the batches of four rows of the rule with 306 intervals, then with
`G = storedGram 77 n sums`, for every `c` at which the gradient form is not negative,

`∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k v_i, ∂_k v_j⟩ ≤ κ₁ cᵀ G c + κ₂ |c|²`, `κ₁ = gradKappa₁`,
`κ₂ = gradKappa₂Of n δ`.

The proof is `sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored` with the table
`oddReciprocalTable`, the words of the rule 612, 77 batches and `η = 2⁻¹⁰`. Then
`rowFormFiveConstant 150 ≤ 2³¹`, the slot error `≤ δ` and `π ≤ 3.141593` go in, which is
allowed because the form is not negative, and the rest is the arithmetic of the constants. The
checks of the batches and the sign of the form are hypotheses, and the bound is from above
only. -/
theorem sum_integral_fderiv_le_storedGram {n : ℕ} (F : Fin n → CandidateCoefficients 300 150)
    (hF : ∀ j, (F j).scale = 22) {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ}
    (hrows : ∀ j, FieldRows (F j) D w d (rad j) (sw j)) (hr : 1 ≤ r) (hrw : r + 127 = w)
    (hg : D - r = 52) (hrD : r ≤ D)
    (h₁ : 2 * (2 * 300) * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * 300 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    {δ : ℚ} (hδ : gradientSlotError 300 D r d (gradientWeight 300) ≤ (δ : ℝ)) (sums : ℕ → ℕ)
    (hsums : ∀ t < 77, rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m (sums t))
      (gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 rad sw w r (4 * t) 4) =
        true)
    (c : Fin n → ℝ)
    (h0 : 0 ≤ ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      (gradKappa₁ : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (storedGram 77 n sums i j : ℝ) * c i * c j +
        (gradKappa₂Of n δ : ℝ) * ∑ j, c j ^ 2 := by
  have key := sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored F (s := 22) (by norm_num) hF
    (N := 306) (by norm_num) oddReciprocalTable_check (D := D) (w := w) (r := r) (d := d)
    (rad := rad) (sw := sw) hrows hr hrw hrD h₁ h₂ (by norm_num [slopeWeightMax])
    wordsSound_trigTableLiteral612 (nb := 77) (by norm_num) sums hsums c (η := 1 / 2 ^ 10)
    (by norm_num)
  rw [hg] at key
  have hW : 0 ≤ gradientSlotError 300 D r d (gradientWeight 300) :=
    gradientSlotError_nonneg 300 D r d (gradientWeight_nonneg 300)
  have hS : (0 : ℝ) ≤ ∑ j, c j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have h17 : (0 : ℝ) ≤ 2 ^ 17 / 22 := by norm_num
  have hE : (2 ^ 17 / 22 * gradientSlotError 300 D r d (gradientWeight 300)) ^ 2 *
        ((n : ℝ) * ∑ j, c j ^ 2) ≤
      (2 ^ 17 / 22 * (δ : ℝ)) ^ 2 * ((n : ℝ) * ∑ j, c j ^ 2) :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg h17 hW) (mul_le_mul_of_nonneg_left hδ h17) 2)
      (mul_nonneg (Nat.cast_nonneg n) hS)
  have hmono := grad_bound_mono Real.pi_pos Real.pi_lt_d6.le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rowFormFiveConstant_le_two_pow (by norm_num)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hS)) hE h0 key
  refine hmono.trans (le_of_eq ?_)
  unfold gradKappa₂Of gradKappa₁ gradEta
  push_cast
  ring

/-- **The gradient form of one stored odd field at the sizes of the November data.** Let `B` be
a stored odd field with 300 by 150 modes and the scale 22, with data rows `FieldRows` and the
side conditions of `sum_integral_fderiv_le_storedGram`, and let `δ` be a rational number above
its slot error. If the stored values `sums` pass the 77 checks of the batches for the family
of the one field, then `∫ ∑_k ⟨∂_k B, ∂_k B⟩ ≤ κ₁ G + κ₂`, with `G = storedGram 77 1 sums 0 0`,
`κ₁ = gradKappa₁` and `κ₂ = gradKappa₂Of 1 δ`. It is `sum_integral_fderiv_le_storedGram` for
the family of one field with the coefficient `1`; the form is an integral of a sum of squares,
so it is not negative. The bound is from above only. -/
theorem integral_sum_inner_fderiv_le_storedGram (B : CandidateCoefficients 300 150)
    (hB : B.scale = 22) {D w r d : ℕ} {rad sw : ℕ → ℕ} (hrows : FieldRows B D w d rad sw)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hg : D - r = 52) (hrD : r ≤ D)
    (h₁ : 2 * (2 * 300) * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * 300 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    {δ : ℚ} (hδ : gradientSlotError 300 D r d (gradientWeight 300) ≤ (δ : ℝ)) (sums : ℕ → ℕ)
    (hsums : ∀ t < 77, rowPartialCheckOf 1 192 (fun m ↦ signedSlot 128 m (sums t))
      (gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 (fun _ ↦ rad)
        (fun _ ↦ sw) w r (4 * t) 4) = true) :
    ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      (gradKappa₁ : ℝ) * (storedGram 77 1 sums 0 0 : ℝ) + (gradKappa₂Of 1 δ : ℝ) := by
  have hI : 0 ≤ ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1)⟫ :=
    integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  have key := sum_integral_fderiv_le_storedGram (fun _ : Fin 1 ↦ B) (fun _ ↦ hB)
    (rad := fun _ ↦ rad) (sw := fun _ ↦ sw) (fun _ ↦ hrows) hr hrw hg hrD h₁ h₂ hδ sums hsums
    (fun _ ↦ 1) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) hI)
  simp only [Fin.sum_univ_one, one_mul, mul_one, one_pow, Fin.val_zero] at key
  exact key

/-! ### The 25 odd inverse fields -/

/-- The check of batch `t` of `n` fields with the rows `rad`, `sw` is the general check of
`Exact/Trial/MassRowPrograms.lean` for the partial sums `gradientPartialOf` of the four rows
`4t, …, 4t + 3` of the rule with 306 intervals, by unfolding the definitions. The batch and the
stored value are variables, so nothing is evaluated. -/
theorem gradientCheck_eq (n : ℕ) (rad sw : ℕ → ℕ → ℕ) (t S : ℕ) :
    gradientCheck n rad sw t S = rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m S)
      (gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 rad sw 186 59 (4 * t)
        4) :=
  rfl

/-- **The gradient form of the raw odd inverse fields is not negative**: for every `c`,
`0 ≤ ∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩`. The form is `cᵀ D_φ c` with `D_φ = gramGradRawOdd`, which
is the integral of `∑_k |∑_j c_j ∂_k Φ_j|²`
(`November.integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd`). -/
theorem sum_integral_fderiv_rawInverseOdd_nonneg (c : Fin 25 → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ := by
  have h0 : 0 ≤ c ⬝ᵥ November.gramGradRawOdd *ᵥ c := by
    rw [← November.integral_sum_norm_sq_sum_smul_fderiv_rawInverseOdd c]
    exact integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec] at h0
  refine h0.trans_eq (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  simp only [November.gramGradRawOdd, Matrix.of_apply]
  ring

-- the side conditions have closed powers of two up to `2^186`
set_option exponentiation.threshold 400 in
/-- **The gradient form of the stored odd inverse fields `Φ_j`.** For stored values `sums` that
pass the 77 checks `gradientCheck 25 rad sw`, with `G = storedGram 77 25 sums`,
`∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ ≤ κ₁ cᵀ G c + κ₂ |c|²` for every `c`, with the rational numbers
`κ₁ = gradKappa₁` and `κ₂ = gradKappa₂`. It is `sum_integral_fderiv_le_storedGram` for the data
rows `fieldRows` (grid `2⁻¹¹¹`, slots of 186 bits, rounded by `2⁵⁹`), the slot error `gradDelta`
(`gradientSlotError_eq_gradDeltaOf`) and the sign of the form
(`sum_integral_fderiv_rawInverseOdd_nonneg`). The checks of the batches are hypotheses, and the
bound is from above only. -/
theorem sum_integral_fderiv_rawInverseOdd_le (sums : ℕ → ℕ)
    (hsums : ∀ t < 77, gradientCheck 25 rad sw t (sums t) = true) (c : Fin 25 → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      (gradKappa₁ : ℝ) * ∑ i : Fin 25, ∑ j : Fin 25, (storedGram 77 25 sums i j : ℝ) * c i * c j +
        (gradKappa₂ : ℝ) * ∑ j, c j ^ 2 :=
  sum_integral_fderiv_le_storedGram rawInverseOdd rawInverseOdd_scale (D := 111) (w := 186)
    (r := 59) (d := 2 ^ 110) (rad := rad) (sw := sw) fieldRows (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (δ := gradDelta)
    (gradientSlotError_eq_gradDeltaOf (D := 111) (r := 59) (by norm_num) (2 ^ 110)).le sums
    (fun t ht ↦ (gradientCheck_eq 25 rad sw t (sums t)).symm.trans (hsums t ht)) c
    (sum_integral_fderiv_rawInverseOdd_nonneg c)

/-! ### The rational and the integer upper matrix -/

/-- The rational entries of the upper matrix `κ₁ G + κ₂ I` of the gradient form of the odd
inverse fields, for stored values `sums`. -/
def gradUpperQ (sums : ℕ → ℕ) (i j : Fin 25) : ℚ :=
  gradKappa₁ * (storedGram 77 25 sums i j : ℚ) + if i = j then gradKappa₂ else 0

/-- The integer upper matrix of the gradient form on the grid `2⁻³⁰`: the rational entries
rounded down, with `25` units added on the diagonal. -/
def gradVz (sums : ℕ → ℕ) : Fin 25 → Fin 25 → ℤ :=
  floorUpper (gradUpperQ sums) 30

/-- **The rational matrix `gradUpperQ sums` is above the gradient Gram matrix of the 25 odd
inverse fields** in the order of quadratic forms, for stored values `sums` that pass the 77
checks of the gradient rows: `∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ ≤ cᵀ (gradUpperQ sums) c` for every
`c`. It is `sum_integral_fderiv_rawInverseOdd_le` with the form of `κ₁ G + κ₂ I`
(`dotProduct_smul_add_diagonal_mulVec`). -/
theorem sum_integral_fderiv_rawInverseOdd_le_gradUpperQ (sums : ℕ → ℕ)
    (hsums : ∀ t < 77, gradientCheck 25 rad sw t (sums t) = true) (c : Fin 25 → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ ((gradUpperQ sums i j : ℚ) : ℝ)) *ᵥ c := by
  refine (sum_integral_fderiv_rawInverseOdd_le sums hsums c).trans (le_of_eq ?_)
  have hM : (Matrix.of fun i j ↦ ((gradUpperQ sums i j : ℚ) : ℝ)) =
      (gradKappa₁ : ℝ) • Matrix.of (fun i j : Fin 25 ↦ (storedGram 77 25 sums i j : ℝ)) +
        Matrix.diagonal fun _ ↦ (gradKappa₂ : ℝ) := by
    ext i j
    simp only [gradUpperQ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
      push_cast
      ring
    · rw [ite_eq_right hij, ite_eq_right hij]
      push_cast
      ring
  rw [hM, dotProduct_smul_add_diagonal_mulVec]

/-- **The integer matrix `gradVz sums` is above the gradient Gram matrix of the 25 odd inverse
fields** in the order of quadratic forms, for stored values `sums` that pass the 77 checks of
the gradient rows: `∑ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ ≤ cᵀ (gradVz sums / 2³⁰) c` for every `c`. With
the late projection (`November.dotProduct_gramGradOdd_mulVec_le_of_raw`) this is the kind of
matrix that Remark 8 (p. 33) of arXiv:2509.25116v3 needs for (4.82). The proof is
`sum_integral_fderiv_rawInverseOdd_le_gradUpperQ` and `dotProduct_mulVec_le_floorUpper`:
rounding down moves each entry by less than one unit, and 25 units on the diagonal pay for
it. -/
theorem sum_integral_fderiv_rawInverseOdd_le_gradVz (sums : ℕ → ℕ)
    (hsums : ∀ t < 77, gradientCheck 25 rad sw t (sums t) = true) (c : Fin 25 → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (gradVz sums i j : ℝ) / 2 ^ 30) *ᵥ c :=
  (sum_integral_fderiv_rawInverseOdd_le_gradUpperQ sums hsums c).trans
    (dotProduct_mulVec_le_floorUpper (gradUpperQ sums) 30 c)

end NavierStokes.Nonuniqueness.Exact.OddFields
