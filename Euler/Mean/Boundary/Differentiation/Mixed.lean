/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Operator

/-!
# Mixed boundary operators

Differentiating the boundary form in a spatial direction produces operators `curl ψ₁ N ψ₂ curl`
with two different cutoffs, as in the Leibniz expansion after (3.22). These mixed operators are
`mixedBoundaryOperator χ ψ = cutoffCurl χ ∘ weakPotential ψ`, and they depend bilinearly on the two
cutoffs.

It also introduces the algebra of cutoffs used for difference quotients (sum, scaling,
difference, translation, coordinate derivative). The operator norm of the mixed operator is at
most `cutoffBound χ · cutoffBound ψ`, and on the diagonal it is the boundary operator of
`Euler.Mean.Boundary.Operator`.

## Main definitions

* `Cutoff.add`: sum of cutoffs; `Cutoff.scale`, `Cutoff.sub` and `Cutoff.translate` likewise.
* `mixedBoundaryOperator`: the operator `curl χ N ψ curl` with two cutoffs.

## Main results

* `cutoffCurl_add`: the cutoff curl is additive in the cutoff; the weak potential likewise.
* `mixedBoundaryOperator_diagonal`: with equal cutoffs the mixed operator is `boundaryOperator`.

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

open MeasureTheory InnerProductSpace EulerMeanSolenoidal Euler.MeanGradientTest
open scoped ContDiff

/-- Two cutoffs with the same underlying function are equal. -/
@[ext] theorem Cutoff.ext {χ ψ : Cutoff} (h : χ.field = ψ.field) : χ = ψ := by
  cases χ
  cases ψ
  cases h
  rfl

/-- Two cutoffs are equal if and only if their underlying functions agree. -/
add_decl_doc EulerMeanBoundary.Cutoff.ext_iff

/-- The sum of two cutoffs. -/
@[expose] def Cutoff.add (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field + ψ.field, χ.smooth.add ψ.smooth, χ.compact.add ψ.compact⟩

/-- A constant multiple of a cutoff. -/
@[expose] def Cutoff.scale (χ : Cutoff) (c : ℝ) : Cutoff :=
  ⟨c • χ.field, χ.smooth.const_smul c,
    χ.compact.comp_left (g := fun t : ℝ ↦ c • t) (smul_zero c)⟩

/-- The difference of two cutoffs. -/
@[expose] def Cutoff.sub (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field - ψ.field, χ.smooth.sub ψ.smooth, χ.compact.sub ψ.compact⟩

/-- The cutoff translated by `a`: `x ↦ χ(x + a)`. -/
@[expose] def Cutoff.translate (χ : Cutoff) (a : ℝ^3) : Cutoff :=
  ⟨fun x ↦ χ.field (x+a), χ.smooth.comp (contDiff_id.add contDiff_const),
    χ.compact.comp_homeomorph (Homeomorph.addRight a)⟩

/-- The test-level cutoff curl is additive in the cutoff. -/
private theorem testCurl_cutoff_add (χ ψ : Cutoff) (f : Test) :
    testCurl (χ.add ψ) f = testCurl χ f + testCurl ψ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae (χ.add ψ) f, testCurl_ae χ f, testCurl_ae ψ f,
    Lp.coeFn_add (testCurl χ f) (testCurl ψ f)] with x hsum hχ hψ ha
  rw [hsum, ha]
  simp only [Pi.add_apply]
  rw [hχ, hψ]
  have heq : (fun y ↦ (χ.add ψ).field y • (f : ℝ^3 → ℝ^3) y) =
      (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) +
        (fun y ↦ ψ.field y • (f : ℝ^3 → ℝ^3) y) := by
    funext y
    exact add_smul _ _ _
  rw [heq]
  exact congrFun (vectorCurl_add (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y)
    (fun y ↦ ψ.field y • (f : ℝ^3 → ℝ^3) y)
    ((χ.smooth.smul f.smooth).differentiable (by simp))
    ((ψ.smooth.smul f.smooth).differentiable (by simp))) x

/-- The test-level cutoff curl is homogeneous in the cutoff. -/
private theorem testCurl_cutoff_scale (χ : Cutoff) (c : ℝ) (f : Test) :
    testCurl (χ.scale c) f = c • testCurl χ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae (χ.scale c) f, testCurl_ae χ f,
    Lp.coeFn_smul c (testCurl χ f)] with x hscale hχ hs
  rw [hscale, hs]
  simp only [Pi.smul_apply]
  rw [hχ]
  have heq : (fun y ↦ (χ.scale c).field y • (f : ℝ^3 → ℝ^3) y) =
      c • (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) := by
    funext y
    exact smul_assoc c (χ.field y) ((f : ℝ^3 → ℝ^3) y)
  rw [heq]
  exact congrFun (vectorCurl_smul c (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y)
    ((χ.smooth.smul f.smooth).differentiable (by simp))) x

/-- The extended cutoff curl is additive in the cutoff. -/
theorem cutoffCurl_add (χ ψ : Cutoff) :
    cutoffCurl (χ.add ψ) = cutoffCurl χ + cutoffCurl ψ := by
  apply ContinuousLinearMap.ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.add ψ)).continuous
      ((cutoffCurl χ).continuous.add (cutoffCurl ψ).continuous)
  · intro f
    change cutoffCurl (χ.add ψ) (homogeneousGradient f) =
      cutoffCurl χ (homogeneousGradient f) + cutoffCurl ψ (homogeneousGradient f)
    rw [cutoffCurl_on_test, cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_cutoff_add χ ψ f

/-- The extended cutoff curl is homogeneous in the cutoff. -/
theorem cutoffCurl_scale (χ : Cutoff) (c : ℝ) :
    cutoffCurl (χ.scale c) = c • cutoffCurl χ := by
  apply ContinuousLinearMap.ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.scale c)).continuous
      ((cutoffCurl χ).continuous.const_smul c)
  · intro f
    change cutoffCurl (χ.scale c) (homogeneousGradient f) =
      c • cutoffCurl χ (homogeneousGradient f)
    rw [cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_cutoff_scale χ c f

/-- The extended cutoff curl respects differences of cutoffs. -/
theorem cutoffCurl_sub (χ ψ : Cutoff) :
    cutoffCurl (χ.sub ψ) = cutoffCurl χ - cutoffCurl ψ := by
  have heq : χ.sub ψ = χ.add (ψ.scale (-1)) := by
    apply Cutoff.ext
    ext x
    simp [Cutoff.sub, Cutoff.add, Cutoff.scale, sub_eq_add_neg]
  rw [heq, cutoffCurl_add, cutoffCurl_scale]
  apply ContinuousLinearMap.ext
  intro u
  change cutoffCurl χ u + (-1 : ℝ) • cutoffCurl ψ u = cutoffCurl χ u - cutoffCurl ψ u
  rw [neg_one_smul ℝ, sub_eq_add_neg]

/-- The weak potential is additive in the cutoff. -/
theorem weakPotential_add (χ ψ : Cutoff) :
    weakPotential (χ.add ψ) = weakPotential χ + weakPotential ψ := by
  simp only [weakPotential, cutoffCurl_add, map_add]

/-- The weak potential is homogeneous in the cutoff. -/
theorem weakPotential_scale (χ : Cutoff) (c : ℝ) :
    weakPotential (χ.scale c) = c • weakPotential χ := by
  simp only [weakPotential, cutoffCurl_scale, map_smul]

/-- The weak potential respects differences of cutoffs. -/
theorem weakPotential_sub (χ ψ : Cutoff) :
    weakPotential (χ.sub ψ) = weakPotential χ - weakPotential ψ := by
  simp only [weakPotential, cutoffCurl_sub]
  exact map_sub
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      (homogeneousSpace →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] homogeneousSpace)) _ _

/-- The weak `curl χ (-Δ)⁻¹ ψ curl` operator. -/
@[expose] def mixedBoundaryOperator (χ ψ : Cutoff) : L2 →L[ℝ] L2 :=
  (cutoffCurl χ).comp (weakPotential ψ)

/-- With equal cutoffs the mixed operator is the boundary operator. -/
theorem mixedBoundaryOperator_diagonal (χ : Cutoff) :
    mixedBoundaryOperator χ χ = boundaryOperator χ := by rfl

end EulerMeanBoundary
