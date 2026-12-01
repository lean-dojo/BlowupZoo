/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowFinal
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenSizes
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenParts
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EvenBridge

/-!
# (4.83) for the November data from the mass and the stored rows of the eigenfunction

## Motivation

(4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_F^U ≤ 0.0638`.
The family `ExactCert/ForcingGram/` has the kernel checks of the 1,211 rows, of the weights, of
the totals and of the matrix inequality. Which statements about the fields are still needed?

## The idea

`even_forcing_le_of_rowBounds` (`Bound.lean`) takes the mass of the raw eigenfunction and the bounds
of the rows. The bounds of a row follow from its passed check and from statements about the parts
of the fields at the row (`forcingRowForm_le_of_budget`, `forcingRowTrace₀_le_of_budget`,
`RowFinal.lean`). The checks of the rows (`forcingRows_check`) and the validity of the program of
the eigenfunction (`forcingEigenKernel_valid eigenRowsFit`) are theorems, so they are put in
here, and what is left is listed as hypotheses.

## Main results

* `even_forcing_le_of_bridges` (one example, the November data; conditional): (4.83) from the lower
  bound `0.999` of the mass of the raw eigenfunction and, at every row `j < 1211` of the period
  rule and every node in `θ` of the rule with `612` panels: the transported values of the 18
  even fields are within `8 · 10⁻⁹` of the cosine series of the parts of the program, those of
  the later columns and of the first column of the raw eigenfunction within `10⁻⁹` of theirs,
  the entries of the parts of the first column are at most `2⁷⁰` in absolute value, and their
  series are at most `2` in absolute value at every real `θ`.
* `even_forcing_le_of_mass_of_near` (one example; conditional): (4.83) from two hypotheses: the mass
  of the raw eigenfunction is at least `0.999`, and the stored rows of the eigenfunction are within
  `2⁻¹⁰⁰` of its coefficients (`EigenRowsNear`). The bridges of the even fields and of the two
  parts of the eigenfunction reach the budgets.

## Relations

`even_forcing_le_of_rowBounds` (`Bound.lean`); `forcingRowForm_le_of_budget`,
`forcingRowTrace₀_le_of_budget`, `forcingEvenError`, `forcingLaterError`, `forcingFirstError`
(`RowFinal.lean`); `forcingRows_check` (`RowSums.lean`); `forcingEigenKernel_valid`
(`EigenBridge.lean`); `eigenRowsFit` (`EigenSizes.lean`);
`abs_forcingEvenValue_sub_partVec_le` (`EvenBridge.lean`); `EigenRowsNear`,
`abs_forcingLaterValue_sub_partVec_le`, `abs_forcingFirstValue_sub_partVec_le`,
`abs_forcingFirstVals_le_two_pow`, `abs_laurentCos_forcingFirstVals_le` (`EigenParts.lean`).

## What stays open

(4.83) is not proved in this module: `even_forcing_le_of_mass_of_near` has two hypotheses. Both are
about the stored eigenfunction and come from the certificate of the eigenpair
(`ExactCert/EigenResidual/`). The lower bound of the mass is `forcingMass_le_integral`
(`EvenForcingBound.lean`), from the row checks of that certificate. `EigenRowsNear` says that the
stored rows are the rounded coefficients of the raw eigenfunction, and it is `eigenRowsNear`
(`EigenNear.lean`), from the bounds of that certificate for its stored rows. With the two,
(4.83) is `even_forcing_le` (`EvenForcingBound.lean`), with no hypothesis.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent NavierStokes.SpectralProfile MeasureTheory
open scoped RealInnerProductSpace

/-- **(4.83) from the mass and the bridges of the parts (conditional).** Let the mass of the raw
eigenfunction be at least `0.999`. At every row `j < 1211` (the node `j + 1` of the mesh `1212`)
and every node `θ_m = m π / (2 · 612)`, let the ten transported values of each of the 18 even
fields be within `forcingEvenError = 8 · 10⁻⁹` of the values of the cosine series of the parts of
`forcingKernel`, those of the later columns of the raw eigenfunction within
`forcingLaterError = 10⁻⁹` of the parts of `eigenKernel`, and those of its first column within
`forcingFirstError = 10⁻⁹` of the parts `forcingFirstVals`; let the entries of `forcingFirstVals`
be at most `2⁷⁰` and their series at most `2`. Then `Θ_F^U ≤ 0.0638`. The 1,211 row checks, the
weights, the totals and the matrix inequality are kernel checks; the sizes of the stored rows of
the eigenfunction are kernel checks. -/
theorem even_forcing_le_of_bridges
    (hmass : (forcingMassQ : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    (hε₀ : ∀ j < 1211, ∀ v i, |forcingFirstVals (j + 1) v i| ≤ 2 ^ 70)
    (hx : ∀ j < 1211, ∀ (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingEvenError)
    (hy₁ : ∀ j < 1211, ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦
              ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q : ℝ) /
                2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingLaterError)
    (hy₀ : ∀ j < 1211, ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingFirstError)
    (hb₀ : ∀ j < 1211, ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ| ≤ 2) :
    EvenForcingLe :=
  even_forcing_le_of_rowBounds hmass
    (fun j hj c ↦ forcingRowForm_le_of_budget (η := forcingEtaQ) (by norm_num [forcingEtaQ])
      (forcingEigenKernel_valid eigenRowsFit) (hε₀ j hj) le_rfl (hx j hj) (hy₁ j hj) (hy₀ j hj)
      (hb₀ j hj) (forcingRows_check j hj) c)
    (fun j hj ↦ forcingRowTrace₀_le_of_budget (η := forcingEtaQ) (by norm_num [forcingEtaQ])
      (forcingEigenKernel_valid eigenRowsFit) (hε₀ j hj) le_rfl (hx j hj) (hy₀ j hj) (hb₀ j hj)
      (forcingRows_check j hj))

/-- **(4.83) from the mass of the raw eigenfunction and the distance of its stored rows
(conditional).** If the mass of the raw eigenfunction is at least `0.999` and its stored rows
are within `2⁻¹⁰⁰` of its coefficients (`EigenRowsNear`), then `Θ_F^U ≤ 0.0638`. Every other
step is a theorem: the 1,211 row checks, their soundness for the 18 even fields and the two
parts of the eigenfunction, the weights of the rule, the weighted totals and the matrix
inequality `U V U ⪯ 0.0638² U`. -/
theorem even_forcing_le_of_mass_of_near
    (hmass : (forcingMassQ : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) (hnear : EigenRowsNear) : EvenForcingLe :=
  even_forcing_le_of_bridges hmass
    (fun j _ v i ↦ (abs_forcingFirstVals_le_two_pow (j + 1) v i).trans (by norm_num))
    (fun j hj i m v ↦ abs_forcingEvenValue_sub_partVec_le (forcingRows_check j hj) i m v)
    (fun j hj m v ↦ abs_forcingLaterValue_sub_partVec_le hnear (forcingRows_check j hj)
      (m * Real.pi / (2 * (612 : ℕ))) v)
    (fun j _ m v ↦ abs_forcingFirstValue_sub_partVec_le hnear j
      (m * Real.pi / (2 * (612 : ℕ))) v)
    (fun j _ _ hw θ ↦ abs_laurentCos_forcingFirstVals_le (j + 1) hw θ)

end NavierStokes.Nonuniqueness.Exact.November
