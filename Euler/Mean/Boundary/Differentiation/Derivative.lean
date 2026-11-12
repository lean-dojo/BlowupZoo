/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Localization.Cutoff.Taylor

/-!
# Taylor controls for the cutoff operators

The map `a ↦ cutoffCurl (τ_a χ)` is differentiated in `Euler.Mean.Boundary.Differentiation.Frechet`
by bounding the second-order Taylor remainder of the cutoff (from
`Euler.Mean.Localization.Cutoff.Taylor`) through `cutoffBound`. Its two inputs hold: every cutoff
has a support radius and uniform bounds on its second and third derivatives, and the weak potential,
being the adjoint of the cutoff curl, has the same operator bound `cutoffBound χ`.

## Main results

* `Cutoff.exists_taylor_controls`: support radius and second and third derivative bounds of a
  cutoff.
* `weakPotential_operatorNorm_le`: the weak potential has operator norm at most `cutoffBound χ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace Filter
open scoped ContDiff Topology

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance

/-- Every cutoff has a support radius and uniform bounds on its second and third derivatives. -/
theorem Cutoff.exists_taylor_controls (χ : Cutoff) :
    letI : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance
    ∃ R M₂ M₃ : ℝ, 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field)) x‖ ≤ M₃) := by
  obtain ⟨R, hR⟩ := χ.compact.isBounded.subset_closedBall (0 : ℝ^3)
  have hs₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ.field)) :=
    (χ.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hs₃ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field))) :=
    hs₂.fderiv_right (m := ∞) (by simp)
  obtain ⟨M₂, h₂⟩ := ((χ.compact.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hs₂.continuous
  obtain ⟨M₃, h₃⟩ :=
      (((χ.compact.fderiv ℝ).fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hs₃.continuous
  exact ⟨R, M₂, M₃, (norm_nonneg _).trans (h₂ 0), (norm_nonneg _).trans (h₃ 0), hR, h₂, h₃⟩

/-- The weak potential has operator norm at most `cutoffBound χ`. -/
theorem weakPotential_operatorNorm_le (χ : Cutoff) : ‖weakPotential χ‖ ≤ cutoffBound χ := by
  change ‖(cutoffCurl χ).adjoint‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact cutoffCurl_norm_le χ

end EulerMeanBoundary
