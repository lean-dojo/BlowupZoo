/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.MassRows
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSound
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final
public import Upstream.SymLean.Numerics.SandwichLDL

/-!
# An integer matrix above the mass form of the 25 odd inverse fields of the November data

## Motivation

(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through Remark 8
(p. 33), a matrix above the mass Gram matrix `H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 odd inverse fields
in the order of quadratic forms. Which integer matrix do the 76 checks of the mass rows give?

## The idea

The general bound of the mass form from rounded rows (`integral_inner_sum_le_rowGramOf`) is
applied to the rows of the 25 fields: data on the grid `2⁻¹¹¹` with numerators at most `2¹¹⁰`
(`fieldRows`), slots of 186 bits rounded by `2⁵⁹`, so the node values are on the grid `2⁻⁵²`
and within `massDelta ≈ 7.8·10⁻⁹` of the tables. With `η = 2⁻¹²` in the Young step, the 76
checks of the batches, the sum of the row weights and `π ≤ 3.141593`, the mass form is at most
`κ₁ cᵀ G c + κ₂ |c|²` for the stored matrix `G` (the sum of the stored values of the batches),
with `κ₁ ≈ 693.8 / 2⁹⁰` and `κ₂ ≈ 1.6·10⁻³`. The rational matrix `κ₁ G + κ₂ I` is rounded down
on the grid `2⁻³⁰` and 25 units are added on the diagonal (`floorUpper`).

## Main results

All for one example, the November data, and all stored values `sums` that pass the 76 checks
`massCheck`.

* `massEta`, `massDelta`, `massKappa₁`, `massKappa₂`: the constants, as rational numbers.
* `sum_integral_inner_rawInverseOdd_le`: `∑ cᵢ cⱼ ∫ ⟨Φ_i, Φ_j⟩ ≤ κ₁ cᵀ G c + κ₂ |c|²`.
* `massUpperQ`, `massVz`, `sum_integral_inner_rawInverseOdd_le_massVz`: the rational upper
  matrix, the integer matrix `massVz sums` on the grid `2⁻³⁰`, and
  `∑ cᵢ cⱼ ∫ ⟨Φ_i, Φ_j⟩ ≤ cᵀ (massVz sums / 2³⁰) c` for every `c`.

## Relations

`integral_inner_sum_le_rowGramOf`, `rowSumOf_form_nonneg` (`Exact/OddFields/MassRows.lean`),
`abs_massNodeValue_sub_roundedPartV_le`, `partNodeError` (`StageSound.lean`), `fieldRows`
(`Bounds.lean`), `massCheck` (`MassPrograms.lean`); from the even family `rowSumOf`,
`storedGramOf`, `rowSumOf_form_le`, `sum_massOmega_mul_form_eq_rowSumOf`,
`dotProduct_smul_add_diagonal_mulVec` (`Exact/Trial/MassFinal.lean`); level 8's
`sum_massOmega_eq` and `wordsSound_trigTableLiteral606`; `CAS.Numerics.floorUpper` with
`dotProduct_mulVec_le_floorUpper` (staged in `Upstream/SymLean/Numerics/SandwichLDL.lean`). The
even twin is `November.integral_norm_sq_sum_smul_phiEven_le_trialMassVz`
(`Exact/Trial/MassUpper.lean`). The 76 checks are `massRows_check` (`MassSums.lean`), and
`ExactCert/OddMatrix/MassTest.lean` uses this module for (4.81).

## What stays open

The bound is from above only: it does not enclose the entries of `H`. They are enclosed from
the same 76 batches, read from both sides, in `ExactCert/OddMatrix/MassEnclosure.lean`
(`OddMatrix.gramPhiRawOdd_enclosure`). This module does not import the 76 batches; it holds
for any stored values that pass their checks. Its node error is the one from the bound of
every numerator, `7.8·10⁻⁹`; `CoefficientSums.lean` has `2·10⁻¹¹` from the sums of the
numerators, which (4.81) does not need.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass (sum_massOmega_eq)
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd rawInverseOdd_scale)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open NavierStokes.SpectralProfile.Eigenpair (stageWeight)
open scoped RealInnerProductSpace Matrix

/-! ### The constants -/

/-- The parameter `η = 2⁻¹²` of the Young step. -/
def massEta : ℚ := 1 / 2 ^ 12

/-- The bound of the node errors of the rounded rows of the odd inverse fields:
`partNodeError 111 59 (2^110)` as a rational number, about `7.8·10⁻⁹`. -/
def massDelta : ℚ :=
  150 * (600 * ((2 ^ 110 : ℚ) / 2 ^ 111 * 2 ^ 10 * ((4 * 300 + 10) / 2 ^ 11 + 2))) *
      (1 / 2 ^ 62 * 299) +
    150 * 2 ^ 10 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ 52

/-- The coefficient `κ₁` of the stored Gram matrix in the upper matrix of the mass form:
`4 · 3.141593 · 22³ (1 + η) · 3.141593 / (606 · 2⁶⁵ · 2¹⁹³ · 2¹⁰⁴) · 2²⁷²`. -/
def massKappa₁ : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 * ((1 + massEta) *
    ((3141593 / 1000000) / (606 * 2 ^ 65 * (2 ^ 193 * (2 ^ 52) ^ 2)) * 2 ^ 272))

/-- The coefficient `κ₂` of the identity in the upper matrix of the mass form: the rounding of
the 76 stored values and the node errors, about `1.6·10⁻³`. -/
def massKappa₂ : ℚ :=
  massKappa₁ * 1900 + 4 * (3141593 / 1000000) * 22 ^ 3 * ((1 + 1 / massEta) *
    ((3141593 / 1000000) / (606 * 2 ^ 65) * 2246954853215722011966704 *
      (25 * (6 * massDelta ^ 2))))

/-! ### The mass form from the stored values -/

/-- The check of batch `t` is the general check of `Exact/Trial/MassRowPrograms.lean` for the
rounded first-stage rows of the odd inverse fields, by unfolding the definitions. The batch and
the stored value are variables, so nothing is evaluated. -/
theorem massCheck_eq (t S : ℕ) :
    massCheck t S = rowPartialCheckOf 25 272 (fun m ↦ signedSlot 128 m S)
      (rowPartialOf trigTableLiteral606 (rowStage 186 59 trigTableLiteral606 rad sw) massCol
        (1 + 4 * t) (massRangeCount t)) :=
  rfl

/-- The arithmetic of the mass bound, for real numbers: `π₀ ≤ π₁` replaces `π₀` in three
places, and `0 ≤ X ≤ Y` replaces the form `X`. -/
private theorem mass_bound_mono {π₀ π₁ K₁ K₂ W D X Y N η q : ℝ} (hη : 0 < η) (hπ0 : 0 ≤ π₀)
    (hπ : π₀ ≤ π₁) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hW : 0 ≤ W) (hD : 0 ≤ D) (hX0 : 0 ≤ X)
    (hXY : X ≤ Y) (hN : 0 ≤ N) (hq : 0 ≤ q) :
    q * π₀ * ((1 + η) * (π₀ / K₁ * X) + (1 + 1 / η) * (π₀ / K₂ * W * D) * N) ≤
      q * π₁ * ((1 + η) * (π₁ / K₁ * Y) + (1 + 1 / η) * (π₁ / K₂ * W * D) * N) := by
  have hπ1 : 0 ≤ π₁ := hπ0.trans hπ
  have hY0 : 0 ≤ Y := hX0.trans hXY
  have hη1 : 0 ≤ 1 + η := by linarith
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  have h1 : π₀ / K₁ * X ≤ π₁ / K₁ * Y :=
    mul_le_mul (div_le_div_of_nonneg_right hπ hK₁.le) hXY hX0 (div_nonneg hπ1 hK₁.le)
  have h2 : π₀ / K₂ * W * D ≤ π₁ / K₂ * W * D :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hπ hK₂.le) hW) hD
  have hB : (1 + η) * (π₀ / K₁ * X) + (1 + 1 / η) * (π₀ / K₂ * W * D) * N ≤
      (1 + η) * (π₁ / K₁ * Y) + (1 + 1 / η) * (π₁ / K₂ * W * D) * N :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hη1)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hη2) hN)
  have hB0 : 0 ≤ (1 + η) * (π₁ / K₁ * Y) + (1 + 1 / η) * (π₁ / K₂ * W * D) * N :=
    add_nonneg (mul_nonneg hη1 (mul_nonneg (div_nonneg hπ1 hK₁.le) hY0))
      (mul_nonneg (mul_nonneg hη2 (mul_nonneg (mul_nonneg (div_nonneg hπ1 hK₂.le) hW) hD)) hN)
  exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hq hπ0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ hq) hB0)

-- the side conditions have the closed powers `2^186` and `2^272`
set_option exponentiation.threshold 400 in
/-- **The mass form of the stored odd inverse fields `Φ_j`.** For stored values `sums` that pass
the 76 checks `massCheck`, with `G = storedGramOf 25 sums`,
`∑ cᵢ cⱼ ∫ ⟨Φ_i, Φ_j⟩ ≤ κ₁ cᵀ G c + κ₂ |c|²` for every `c`. The proof is
`integral_inner_sum_le_rowGramOf` for the data rows `fieldRows` (grid `2⁻¹¹¹`, slots of 186
bits, rounded by `2⁵⁹`), with `η = 2⁻¹²`, the 76 checks, and the arithmetic of the constants.
Twin of `November.integral_norm_sq_sum_smul_rawInverseEven_le`. -/
theorem sum_integral_inner_rawInverseOdd_le (sums : ℕ → ℕ)
    (hsums : ∀ t < 76, massCheck t (sums t) = true) (c : Fin 25 → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x,
        (rawInverseOdd j).cartesianVelocity x⟫ ≤
      (massKappa₁ : ℝ) * ∑ i : Fin 25, ∑ j : Fin 25, (storedGramOf 25 sums i j : ℝ) * c i * c j +
        (massKappa₂ : ℝ) * ∑ j, c j ^ 2 := by
  have hchecks := fun t ht ↦ (massCheck_eq t (sums t)).symm.trans (hsums t ht)
  have hδ := abs_massNodeValue_sub_roundedPartV_le (F := rawInverseOdd) (D := 111) (w := 186)
    (r := 59) (d := 2 ^ 110) (rad := rad) (sw := sw) fieldRows wordsSound_trigTableLiteral606
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := integral_inner_sum_le_rowGramOf (F := rawInverseOdd) (s := 22) (by norm_num)
    rawInverseOdd_scale (rowStage 186 59 trigTableLiteral606 rad sw)
    (fun _ _ ↦ partNodeError 111 59 (2 ^ 110)) hδ wordsSound_trigTableLiteral606
    (η := 1 / 2 ^ 12) (by norm_num) c
  refine h.trans ?_
  rw [sum_massOmega_mul_form_eq_rowSumOf, sum_massOmega_eq]
  have hX0 := rowSumOf_form_nonneg trigTableLiteral606
    (rowStage 186 59 trigTableLiteral606 rad sw) c
  have hXY := rowSumOf_form_le hchecks (m := 1900) (by norm_num) c
  have hN : (0 : ℝ) ≤ ∑ j, c j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have hD : ∑ _j : Fin 25, ∑ _p : Fin 2 × Fin 3, partNodeError 111 59 (2 ^ 110) ^ 2 =
      25 * (6 * (massDelta : ℝ) ^ 2) := by
    simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
    unfold partNodeError stageWeight massDelta
    push_cast
    norm_num
  rw [hD]
  have hmono := mass_bound_mono (η := 1 / 2 ^ 12) (q := 4 * 22 ^ 3)
    (K₁ := 606 * 2 ^ 65 * (2 ^ 193 * (2 ^ (111 - 59)) ^ 2)) (K₂ := 606 * 2 ^ 65)
    (W := 2246954853215722011966704) (D := 25 * (6 * (massDelta : ℝ) ^ 2))
    (N := ∑ j, c j ^ 2) (by norm_num) Real.pi_pos.le Real.pi_lt_d6.le (by positivity)
    (by positivity) (by norm_num) (by positivity) hX0 hXY hN (by norm_num)
  have e1 : 4 * Real.pi * 22 ^ 3 * ((1 + 1 / 2 ^ 12) * (Real.pi /
      (606 * 2 ^ 65 * (2 ^ 193 * (2 ^ (111 - 59)) ^ 2)) *
        ∑ i, ∑ j, c i * c j * (rowSumOf trigTableLiteral606
          (rowStage 186 59 trigTableLiteral606 rad sw) massCol i j : ℝ)) +
      (1 + 1 / (1 / 2 ^ 12)) * (Real.pi / (606 * 2 ^ 65) * 2246954853215722011966704 *
        (25 * (6 * (massDelta : ℝ) ^ 2))) * ∑ j, c j ^ 2) =
      4 * 22 ^ 3 * Real.pi * ((1 + 1 / 2 ^ 12) * (Real.pi /
      (606 * 2 ^ 65 * (2 ^ 193 * (2 ^ (111 - 59)) ^ 2)) *
        ∑ i, ∑ j, c i * c j * (rowSumOf trigTableLiteral606
          (rowStage 186 59 trigTableLiteral606 rad sw) massCol i j : ℝ)) +
      (1 + 1 / (1 / 2 ^ 12)) * (Real.pi / (606 * 2 ^ 65) * 2246954853215722011966704 *
        (25 * (6 * (massDelta : ℝ) ^ 2))) * ∑ j, c j ^ 2) := by ring
  rw [e1]
  refine hmono.trans (le_of_eq ?_)
  unfold massKappa₂ massKappa₁ massEta
  push_cast
  ring

/-! ### The integer upper matrix -/

/-- The rational entries of the upper matrix `κ₁ G + κ₂ I` of the mass form of the odd inverse
fields, for stored values `sums`. -/
def massUpperQ (sums : ℕ → ℕ) (i j : Fin 25) : ℚ :=
  massKappa₁ * (storedGramOf 25 sums i j : ℚ) + if i = j then massKappa₂ else 0

/-- The integer upper matrix of the mass form on the grid `2⁻³⁰`: the rational entries rounded
down, with `25` units added on the diagonal. -/
def massVz (sums : ℕ → ℕ) : Fin 25 → Fin 25 → ℤ :=
  floorUpper (massUpperQ sums) 30

/-- **The integer matrix `massVz sums` is above the mass Gram matrix of the 25 odd inverse
fields** in the order of quadratic forms, for stored values `sums` that pass the 76 checks of
the mass rows: `∑ cᵢ cⱼ ∫ ⟨Φ_i, Φ_j⟩ ≤ cᵀ (massVz sums / 2³⁰) c` for every `c`. The Gram matrix
`H⊥ = H - b bᵀ` of the projected fields `φ_j` is below `H`
(`OddMatrix.dotProduct_gramPhiOdd_mulVec_le`), so this is what Remark 8 (p. 33) of
arXiv:2509.25116v3 needs for (4.81). The proof is `sum_integral_inner_rawInverseOdd_le` and
`dotProduct_mulVec_le_floorUpper`: rounding down moves each entry by less than one unit, and 25
units on the diagonal pay for it. -/
theorem sum_integral_inner_rawInverseOdd_le_massVz (sums : ℕ → ℕ)
    (hsums : ∀ t < 76, massCheck t (sums t) = true) (c : Fin 25 → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x,
        (rawInverseOdd j).cartesianVelocity x⟫ ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (massVz sums i j : ℝ) / 2 ^ 30) *ᵥ c := by
  refine (sum_integral_inner_rawInverseOdd_le sums hsums c).trans ?_
  refine le_trans (le_of_eq ?_) (dotProduct_mulVec_le_floorUpper (massUpperQ sums) 30 c)
  have hM : (Matrix.of fun i j ↦ ((massUpperQ sums i j : ℚ) : ℝ)) =
      (massKappa₁ : ℝ) • Matrix.of (fun i j : Fin 25 ↦ (storedGramOf 25 sums i j : ℝ)) +
        Matrix.diagonal fun _ ↦ (massKappa₂ : ℝ) := by
    ext i j
    simp only [massUpperQ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
      push_cast
      ring
    · rw [ite_eq_right hij, ite_eq_right hij]
      push_cast
      ring
  rw [hM, dotProduct_smul_add_diagonal_mulVec]

end NavierStokes.Nonuniqueness.Exact.OddFields
