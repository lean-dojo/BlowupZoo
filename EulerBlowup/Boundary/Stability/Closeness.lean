/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability

/-!
# Sup bounds from the modified energy

## Motivation

Theorem 5 states the closeness to the truncated profile in the sup norm, while the bootstrap
controls the weighted energy `E_{4,m}`. How large can the component `W₁` be at a point when
`E_{4,m}(W₁, W) ≤ E`? (step 5 of the Euler outline, the closeness to the profile; question
`bb-steps`)

## The idea

The growing weights of `E_{4,m}` control the sup norm of the energy component `W₁`, as in the
embedding after Part I (5.123): `μ_{g,i} φ_{g,i} ≥ 1/67` on the quadrant for `ω₁` and `η₁`
(Part I uses `1/100`), and for `ξ₁` the same holds on `|x| < ν/2`, while beyond `|x| = ν/2` the
far weight `φ_{3,m} = p₆₅ |x|^(1/7) ≥ p₆₅ > 1/67` of (6.74) bounds it. So
`|W₁ᵢ| ≤ 67 E_{4,m}(W₁, W)` on the quadrant for `ν ≥ 2`. The margin below `100` absorbs the Euler
corrections of the finite-rank part in the bound `200 E_*` of the Lean Theorem 5 (printed
`201 E_*`).

## Main results

* `abs_component_le_of_modifiedEnergy₄`: `|W₁ᵢ| ≤ 67 E` on the quadrant when
  `E_{4,m}(W₁, W) ≤ E`, `E ≥ 0` and `ν ≥ 2` (all states, all three components).
* `inv_sixtySeven_le_farWeight_zero`: `p₆₅ |x|^(1/7) ≥ 1/67` for `|x| ≥ 1` (all points).

## Relations

The lower bound `μ_{g,i} φ_{g,i} ≥ 1/67` of the growing weights is
`inv_sixtySeven_le_growScale_mul_growWeight`
(`BoussinesqBlowup/Boundary/Stability/FiniteRankStability.lean`), the bound that the Boussinesq
closeness uses. The inner and outer parts of `E_{4,m}` are in `ModifiedEnergy.lean`
(`modifiedEnergy₄_eq_max`, `le_innerEnergy`, `le_outerEnergy`).
`SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le` (`Conclusions.lean`) adds the bound
`133 E_*` of `Ŵ₂` and gets `|W| ≤ 67 E_{4,m} + 133 E_*`. No other module uses these two results.

## What stays open

Nothing in this module. The hypothesis `ν ≥ 2` places the circle `|x| = ν/2` outside the open
unit disc, where the far weight is at least `p₆₅`.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal

set_option linter.missingDocs true

/-- The far weight `p₆₅ |x|^(1/7)` is at least `1/67` for `|x| ≥ 1`. -/
theorem inv_sixtySeven_le_farWeight_zero {x : ℝ^2} (hx : 1 ≤ ‖x‖) :
    (1 / 67 : ℝ) ≤ farWeight 0 x := by
  have h1 : 1 ≤ ‖x‖ ^ (1 / 7 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hc : (1 / 67 : ℝ) ≤ decayCoeff 2 4 := by norm_num [decayCoeff]
  have hc0 : (0 : ℝ) ≤ decayCoeff 2 4 := by norm_num [decayCoeff]
  simp only [farWeight, Matrix.cons_val_zero]
  nlinarith

/-- **The modified energy controls the sup norm of `W₁`**: for `ν ≥ 2` and
`E_{4,m}(W₁, W) ≤ E` with `E ≥ 0`, `|W₁ᵢ| ≤ 67 E` on the quadrant. This is the term
`67 E_{4,m}` of the bound `200 E_*` of the Lean Theorem 5. Proof: for `ω₁`, `η₁`, and for `ξ₁`
inside the circle `|x| = ν/2`, the growing-weight component of the inner energy with
`μ_{g,i} φ_{g,i} ≥ 1/67`; for `ξ₁` beyond the circle, the first outer component with
`p₆₅ |x|^(1/7) ≥ 1/67`. -/
theorem abs_component_le_of_modifiedEnergy₄ {ν E : ℝ} (hν : 2 ≤ ν) (hE : 0 ≤ E)
    {W₁ W : PerturbationState}
    (h : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |W₁.component j x| ≤ 67 * E := by
  rw [modifiedEnergy₄_eq_max] at h
  have hinner := (le_max_left _ _).trans h
  have houter := (le_max_right _ _).trans h
  by_cases hj : j = 2 → ‖x‖ < ν / 2
  · have hle := (le_innerEnergy (W₁ := W₁) (W := W) (.grow j) (p := x) ⟨hx, hj⟩).trans hinner
    have hpos := growWeight_pos j hx
    have hw := inv_sixtySeven_le_growScale_mul_growWeight j hx
    have hμ : (0 : ℝ) ≤ growScale j := by fin_cases j <;> norm_num [growScale]
    rw [ENNReal.ofReal_le_ofReal_iff hE] at hle
    simp only [EnergyComponent.scale, EnergyComponent.value] at hle
    rw [abs_mul, abs_of_pos hpos] at hle
    nlinarith [abs_nonneg (W₁.component j x)]
  · push Not at hj
    obtain ⟨rfl, hxν⟩ := hj
    have hle := (le_outerEnergy (W₁ := W₁) 0 (x := x) ⟨hx, hxν⟩).trans houter
    have hx1 : 1 ≤ ‖x‖ := by linarith
    have hw := inv_sixtySeven_le_farWeight_zero hx1
    have hpos : 0 < farWeight 0 x := by linarith
    rw [ENNReal.ofReal_le_ofReal_iff hE] at hle
    simp only [outerScale, Matrix.cons_val_zero, one_mul] at hle
    rw [abs_mul, abs_of_pos hpos] at hle
    change |W₁.xi x| ≤ 67 * E
    nlinarith [abs_nonneg (W₁.xi x)]

end Euler.BoundaryBlowup
