/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Total
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockNode
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.AuxiliaryData
public import CAS.Numerics.Tactic
import FloatLib.Tactic.Interval

/-!
# The enclosure of the `25` source coefficients of the auxiliary bound

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is tested
with the `25` numbers `μ_j - ⟨Q ψ̄_j, v̄⟩`, where `μ_j` is the stored multiplier of the odd
inverse field `j`, `ψ̄_j` a retained odd eigenfunction and `v̄ = v_raw / ‖v_raw‖` the
normalized eigenfunction. The test asks that every number is within `10⁻⁴` of a stored centre.
Does the node family of `ExactCert/OddCentres/` give that?

## The idea

The family runs the kernel of the cross pairs on one block: the `25` fields `Q ψ̄_j` and the
stored eigenfunction `v_raw` as a table field at the scale `2⁻⁶`. Its total holds, for every
pair `(j, 25)`, the sum over the `1280` nodes of the two slots of the pair with the integer
weights of the rule. The slots of the parts that multiply `π / 2` are `0`, so the value of a
pair is a rational number, and the diagonal values are at most `96`. The rule then gives
`∫_Ω 2⁻⁶ ⟨Q ψ̄_j, v_raw⟩` within `9 · 10⁻⁸` of that number: the rounding of the pairings is at
most `4 · 10⁻¹²`, the error of the rows at most `5 · 10⁻¹²`, and the remainder of the rule is at
most `2π / (10⁷ · 2⁶)`. Multiplying by `2⁶` gives `⟨Q ψ̄_j, v_raw⟩` within `5.76 · 10⁻⁶` of the
rational number `sourcePairingQ j`.

The pairing with `v̄` is the pairing with `v_raw` over `‖v_raw‖`, and `‖v_raw‖⁻¹` is within
`2.001 · 10⁻⁶` of `1`. The kernel checks that the `25` rational numbers are at most `3` in
absolute value, so `⟨Q ψ̄_j, v̄⟩` is within `1.2 · 10⁻⁵` of `sourcePairingQ j`. The multipliers
are exact dyadic numbers. The kernel compares the `25` rational numbers
`μ_j - sourcePairingQ j` with the stored centres, within `5 · 10⁻⁵`. The two errors add up to
`6.2 · 10⁻⁵`, below `10⁻⁴`.

## Main results

All for one example, the November data.

* `sourcePairingQ j`: the rational pairing read from the total of the block.
* `eigenCrossTotal_piParts`, `eigenCrossTotal_diagQ`, `eigenCrossTotal_diagEigen`,
  `eigenCrossTotal_center_bounds`: four kernel checks on the total.
* `ballRowError_eigen_le`, `crossBlockRho_eigen_le`: the error of the table rows of the
  eigenfunction is at most `10⁻¹²` and the error of the rows of a field at most `5 · 10⁻¹²`.
* `abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le` (all `j`, no hypothesis):
  `|⟨Q ψ̄_j, v_raw⟩ - sourcePairingQ j| ≤ 5.76 · 10⁻⁶`.
* `abs_integral_inner_Q_psiOdd_vbar_sub_le` (all `j`, no hypothesis):
  `|⟨Q ψ̄_j, v̄⟩ - sourcePairingQ j| ≤ 1.2 · 10⁻⁵`.
* `sourceCoefficient_enclosure` (all `j`, no hypothesis):
  `|μ_j - ⟨Q ψ̄_j, v̄⟩ - centerC j| ≤ 10⁻⁴`.

## Relations

`eigenCrossFlags`, `eigenCrossAbs`, `eigenCrossTotal`, `eigenCrossTotalLit` (`Total.lean`),
`eigenCrossOut`, `eigenCrossAbsOk`, `eigenCrossPanelSum`
(`Exact/OddFields/BallBlockPrograms.lean`), `abs_integral_ball_eigenCross_sub_le`,
`crossBlockRho`, `crossBlockRho_nonneg`, `crossBlockRho_le_of_ballRowError_le`,
`integral_inner_Q_psiOdd_eq`, `oddCrossRE` (`Exact/OddFields/BallBlockNode.lean`),
`ballRowError` (`Exact/OddFields/BallRowSound.lean`),
`totalCrossQ`, `abs_inv_mul_sub_totalCrossQ_le`
(`Exact/Forcing/CrossRule.lean`, here with the eigenvalue `1`),
`totalSlot_eq_tabPairSum_of_panels` (`Exact/Forcing/RuleTotals.lean`),
`tabGramValue_eq_signedSlot`, `tabGramError_le_of_bounds` (`Exact/Forcing/SectorQRule.lean`),
`integral_inner_vbar_eq_inv_mul`,
`OddFields.abs_inv_rawNorm_sub_one_le` (`ExactCert/OddFields/CrossFinal.lean`), `multiplier`
(`Exact/Candidates/Inverse.lean`) and `OddMatrix.centerC`
(`ExactCert/OddMatrix/AuxiliaryData.lean`). The twin for the cross matrix `X` is
`ExactCert/OddCross/Bound.lean`. `OddMatrix.AuxiliaryEnclosures.eigenvalue_functional_le`
(`ExactCert/OddMatrix/Enclosures.lean`) uses `sourceCoefficient_enclosure` in the place of a
hypothesis on the centres.

## What stays open

Nothing in these statements: they have no hypothesis. (4.87) itself is the theorem
`OddMatrix.eigenvalue_functional_le` (`ExactCert/OddMatrix/OddFamilyBounds.lean`). The module
imports the whole family, so it is built only when the `80` node modules and the total are
built. The four checks on the total call `cega [fast]`: kernel checks in the default profile of
`lakefile.lean`, compiled code with `-Kcertificates=fast`. The centres are floating-point
values of a quadrature outside Lean, rounded to the grid `2⁻³⁰`. They are not trusted:
`eigenCrossTotal_center_bounds` compares them with the numbers that the kernel computes. The
room of the four checks was not measured.
-/

@[expose] public noncomputable section

-- the declarations are elaborated one after the other, so that no two kernel checks run at once
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open Real CAS.Numerics MeasureTheory
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddMatrix
open NavierStokes.Nonuniqueness.Exact.OddFields NavierStokes.SpectralProfile.Eigenpair
open scoped RealInnerProductSpace

/-! ### The kernel checks on the total -/

/-- **The rational pairing `⟨Q ψ̄_j, v_raw⟩` read from the total**: the slot of the pair
`(j, 25)` of the total of the block of the eigenfunction, times `2⁶`. It is `totalCrossQ` with
the numerator `2⁵⁴` of the eigenvalue `1`. -/
def sourcePairingQ (j : Fin 25) : ℚ := totalCrossQ 6 (2 ^ 54) eigenCrossTotalLit 30 j 25

/-- The slots of the total that hold the parts multiplying `π / 2` are `0`: the three rows of
the table field have the kinds of the components of `Q ψ̄`, so no pairing has such a part. -/
theorem eigenCrossTotal_piParts :
    ∀ k < 465, signedSlot 256 (2 * k + 1) eigenCrossTotalLit = 0 := by
  -- the kernel check is stated over the finite type of the indices
  have key : ∀ k : Fin 465, signedSlot 256 (2 * (k : ℕ) + 1) eigenCrossTotalLit = 0 := by
    cega [fast]
  exact fun k hk ↦ key ⟨k, hk⟩

/-- The diagonal slots of the fields `Q ψ̄_a` in the total are at most `96 · 2 ^ 168`: the
integrals `∫_Ω |Q ψ̄_a|²` are at most `96`, up to the errors of the rule. -/
theorem eigenCrossTotal_diagQ :
    ∀ a : Fin 25, signedSlot 256 (2 * pairIdx 30 a a) eigenCrossTotalLit ≤ 96 * 2 ^ 168 := by
  cega [fast, batch := 25]

/-- The diagonal slot of the table field of the total is at most `96 · 2 ^ 168`. By the form of
the node value the slot stands for `2⁻¹² ∫_Ω |v_raw|²`; no statement says so and its size was
not measured. One bound serves both kinds of diagonal slots in the error of a pairing. -/
theorem eigenCrossTotal_diagEigen :
    signedSlot 256 (2 * pairIdx 30 25 25) eigenCrossTotalLit ≤ 96 * 2 ^ 168 := by
  have key : decide (signedSlot 256 (2 * pairIdx 30 25 25) eigenCrossTotalLit ≤
      96 * 2 ^ 168) = true := by
    cega [fast]
  exact of_decide_eq_true key

/-- **The `25` numbers `μ_j - sourcePairingQ j` are within `5 · 10⁻⁵` of the stored centres,
and the rational pairings are at most `3` in absolute value**: a comparison of rational numbers
by the kernel. The multiplier `μ_j` enters as the exact dyadic value of its binary64 word. -/
theorem eigenCrossTotal_center_bounds : ∀ j : Fin 25,
    (centerC j - 5 / 10 ^ 5 ≤
        binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j ∧
      binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j ≤
        centerC j + 5 / 10 ^ 5) ∧
      (-3 ≤ sourcePairingQ j ∧ sourcePairingQ j ≤ 3) := by
  cega [fast]

/-! ### The errors of the rows -/

/-- **The error of the table rows of the stored eigenfunction is at most `10⁻¹²`**:
`ballRowError` for numerators that add up to at most `2¹²⁶` on the grid `2⁻¹²⁷`, `300` radial
modes, the rounding `2⁷⁵`, the grid `2⁻⁶⁰` of the conversion and the scale `2⁻⁶`. A comparison
of rational numbers. -/
theorem ballRowError_eigen_le : ballRowError (2 ^ 126) 300 127 75 60 6 ≤ 1 / 10 ^ 12 := by
  unfold ballRowError ballStageWeight stageWeight
  norm_num

/-- **The pointwise error of the rows of a field of the block of the eigenfunction is at most
`5 · 10⁻¹²`**: the case of `crossBlockRho_le_of_ballRowError_le` at the error `10⁻¹²` of the
table rows of the eigenfunction (`ballRowError_eigen_le`). -/
theorem crossBlockRho_eigen_le : crossBlockRho (2 ^ 126) 127 75 6 (2 ^ 55) ≤ 5 / 10 ^ 12 :=
  crossBlockRho_le_of_ballRowError_le ballRowError_eigen_le

/-! ### The pairings -/

/-- **The pairing of `Q ψ̄_j` with the stored eigenfunction at the number read from the
total.** For every retained odd eigenfunction `j`, the integral `∫ ⟨Q ψ̄_j, v_raw⟩` is within
`5.76 · 10⁻⁶` of the rational number `sourcePairingQ j`. The rule for the block of the
eigenfunction (`abs_integral_ball_eigenCross_sub_le`), at the flags and table tests of the
`1280` nodes, gives `∫_Ω 2⁻⁶ ⟨Q ψ̄_j, v_raw⟩` within `9 · 10⁻⁸` of the value of the pair
`(j, 25)`; the scale `2⁶` and the slot of the total are `abs_inv_mul_sub_totalCrossQ_le` with
the eigenvalue `1`. -/
theorem abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le (j : Fin 25) :
    |(∫ x, ⟪Q x (psiOdd j x), rawEigenfunction.cartesianVelocity x⟫) -
        (sourcePairingQ j : ℝ)| ≤ 576 / 10 ^ 8 := by
  have hj := j.isLt
  -- the slots of the total
  have hslot : ∀ k < 30 * (30 + 1),
      signedSlot 256 k eigenCrossTotalLit = tabPairSum eigenCrossOut k := fun k hk ↦
    totalSlot_eq_tabPairSum_of_panels (n := 930) (by norm_num) eigenCrossOut
      eigenCrossPanelSum (fun _ _ ↦ rfl) eigenCrossTotal (by omega)
  have hP : ∀ k, 2 * k + 1 < 30 * (30 + 1) →
      signedSlot 256 (2 * k + 1) eigenCrossTotalLit = 0 := fun k hk ↦
    eigenCrossTotal_piParts k (by omega)
  -- the diagonal values
  have hVa : tabGramValue 30 eigenCrossOut j j ≤ 96 := by
    rw [tabGramValue_eq_signedSlot hslot hP (le_refl (j : ℕ)) (by omega),
      div_le_iff₀ (by positivity)]
    exact_mod_cast eigenCrossTotal_diagQ j
  have hVb : tabGramValue 30 eigenCrossOut 25 25 ≤ 96 := by
    rw [tabGramValue_eq_signedSlot hslot hP (le_refl 25) (by norm_num),
      div_le_iff₀ (by positivity)]
    exact_mod_cast eigenCrossTotal_diagEigen
  -- the error of the integral over the ball
  have herr : tabGramError oddCrossRE (crossBlockRho (2 ^ 126) 127 75 6 (2 ^ 55))
      (tabGramValue 30 eigenCrossOut j j) (tabGramValue 30 eigenCrossOut 25 25) +
        2 * π * (1 / (10 ^ 7 * 2 ^ 6)) ≤ 9 / 10 ^ 8 := by
    have h1 := tabGramError_le_of_bounds (RE := oddCrossRE)
      (ρ := crossBlockRho (2 ^ 126) 127 75 6 (2 ^ 55)) (RE' := 4 / 10 ^ 12)
      (ρ' := 5 / 10 ^ 12) (s := 10) (by unfold oddCrossRE tableRoundErr; interval)
      (crossBlockRho_nonneg _ _ _ _ _) crossBlockRho_eigen_le hVa hVb
      (by norm_num) (by interval)
    have h2 : ((4 : ℝ) / 10 ^ 12 + 6 * (5 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
        525 * (5 / 10 ^ 12) * 10 + 1280 * 2 ^ 24 / 2 ^ 65 +
          2 * π * (1 / (10 ^ 7 * 2 ^ 6)) ≤ 9 / 10 ^ 8 := by interval
    linarith
  -- the scale, with the eigenvalue `1`
  have h := abs_inv_mul_sub_totalCrossQ_le (m := 30) (K := 2 ^ 54) (lam := 1) (ℓ := 1)
    (out := eigenCrossOut) (T := eigenCrossTotalLit) 6 (by norm_num) (by norm_num) le_rfl
    hslot hP (a := (j : ℕ)) (b := 25) (by omega) (by norm_num)
    ((abs_integral_ball_eigenCross_sub_le eigenCrossFlags eigenCrossAbs j).trans herr)
  rw [inv_one, one_mul, div_one] at h
  rw [integral_inner_Q_psiOdd_eq j rawEigenfunction 6]
  unfold sourcePairingQ
  exact h.trans (by norm_num)

/-- **The pairing of `Q ψ̄_j` with the normalized eigenfunction at the number read from the
total**: `|∫ ⟨Q ψ̄_j, v̄⟩ - sourcePairingQ j| ≤ 1.2 · 10⁻⁵` for every `j`. The pairing with `v̄` is
`‖v_raw‖⁻¹` times the pairing `T` with `v_raw` (`integral_inner_vbar_eq_inv_mul`). With
`R = sourcePairingQ j`, `|T - R| ≤ 5.76 · 10⁻⁶`, `|R| ≤ 3` by the kernel check and
`|‖v_raw‖⁻¹ - 1| ≤ 2.001 · 10⁻⁶`, so
`|‖v_raw‖⁻¹ T - R| ≤ 2.001 · 10⁻⁶ (3 + 5.76 · 10⁻⁶) + 5.76 · 10⁻⁶`. -/
theorem abs_integral_inner_Q_psiOdd_vbar_sub_le (j : Fin 25) :
    |(∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - (sourcePairingQ j : ℝ)| ≤ 12 / 10 ^ 6 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = ∫ x, ⟪Q x (psiOdd j x), rawEigenfunction.cartesianVelocity x⟫ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (sourcePairingQ j : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = rawNorm⁻¹ := ⟨_, rfl⟩
  have h1 : |T - R| ≤ 576 / 10 ^ 8 := by
    rw [hT, hR]
    exact abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le j
  have h2 : |c - 1| ≤ 2001 / 10 ^ 9 := by
    rw [hc]
    exact abs_inv_rawNorm_sub_one_le
  -- the size of the rational pairing, cast to the reals
  obtain ⟨-, h3, h4⟩ := eigenCrossTotal_center_bounds j
  have h3' : ((-3 : ℚ) : ℝ) ≤ (sourcePairingQ j : ℝ) := Rat.cast_le.mpr h3
  have h4' : (sourcePairingQ j : ℝ) ≤ ((3 : ℚ) : ℝ) := Rat.cast_le.mpr h4
  push_cast at h3' h4'
  have hR3 : |R| ≤ 3 := by
    rw [hR]
    exact abs_le.mpr ⟨h3', h4'⟩
  have hT3 : |T| ≤ 3 + 576 / 10 ^ 8 := by
    have h := abs_sub_abs_le_abs_sub T R
    linarith
  have hm : |(c - 1) * T| ≤ 2001 / 10 ^ 9 * (3 + 576 / 10 ^ 8) := by
    rw [abs_mul]
    exact mul_le_mul h2 hT3 (abs_nonneg T) (by norm_num)
  have hsplit : c * T - R = (c - 1) * T + (T - R) := by ring
  have hnum : (2001 : ℝ) / 10 ^ 9 * (3 + 576 / 10 ^ 8) + 576 / 10 ^ 8 ≤ 12 / 10 ^ 6 := by
    norm_num
  rw [integral_inner_vbar_eq_inv_mul, ← hT, ← hR, ← hc, hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### The enclosure -/

/-- **The `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of Step 7 are within `10⁻⁴` of the stored
centres**, for the November data: `|μ_j - ∫ ⟨Q ψ̄_j, v̄⟩ - centerC j| ≤ 10⁻⁴` for every `j`. It is
the hypothesis on the centres of the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43). The multiplier is the exact dyadic value of its binary64 word, the kernel compares
`μ_j - sourcePairingQ j` with the centre within `5 · 10⁻⁵`
(`eigenCrossTotal_center_bounds`), and the pairing is within `1.2 · 10⁻⁵` of
`sourcePairingQ j` (`abs_integral_inner_Q_psiOdd_vbar_sub_le`). The node family proves it: the
kernel of the forcing rows at the `1280` nodes of the radial rule for the block of the
eigenfunction, summed, and compared with the centres. -/
theorem sourceCoefficient_enclosure :
    ∀ j, |multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - ((centerC j : ℚ) : ℝ)| ≤
      1 / 10 ^ 4 := by
  intro j
  have h1 := abs_integral_inner_Q_psiOdd_vbar_sub_le j
  obtain ⟨⟨h2, h3⟩, -⟩ := eigenCrossTotal_center_bounds j
  have h2' : ((centerC j - 5 / 10 ^ 5 : ℚ) : ℝ) ≤
      ((binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j : ℚ) : ℝ) :=
    Rat.cast_le.mpr h2
  have h3' : ((binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j : ℚ) : ℝ) ≤
      ((centerC j + 5 / 10 ^ 5 : ℚ) : ℝ) := Rat.cast_le.mpr h3
  push_cast at h2' h3'
  -- the multiplier is the real cast of the dyadic value of its word
  have hμ : multiplier j =
      ((binary64DyadicValue (Data.InverseOdd.multiplier j) : ℚ) : ℝ) := rfl
  rw [hμ]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

end NavierStokes.Nonuniqueness.Exact.November
