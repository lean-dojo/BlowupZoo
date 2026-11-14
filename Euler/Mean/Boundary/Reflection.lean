/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Boundary.Differentiation.Mixed
public import Euler.Mean.Reflection.Solenoidal
public import Euler.Mean.Localization.ScaledCutoff

/-!
# Reflection covariance of the boundary operator

The parity arguments for the mean correction use the point reflection `x ↦ -x`. On homogeneous
gradient tensors reflection is componentwise pullback, and it is represented on tests by `f ↦
-f(-·)`, so the two curl signs cancel.

The main result is `boundaryOperator_reflection`: reflecting the output of `boundaryOperator χ`
equals applying the boundary operator of the reflected cutoff to the reflected input. For an even
cutoff the boundary operator commutes with reflection.

## Main definitions

* `Cutoff.reflect`: the reflected cutoff `x ↦ χ(-x)`.
* `homogeneousReflection`: the point reflection on the homogeneous gradient space.

## Main results

* `boundaryOperator_reflection`: reflection covariance of the boundary operator.
* `boundaryOperator_reflection_of_even`: for an even cutoff the boundary operator commutes with
  reflection.
* `scaledBoundaryOperator_reflection`: the boundary operator of the rescaled paper cutoff commutes
  with reflection.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 8 and 9.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanSolenoidal EulerMeanCutoffCurl Euler.MeanGradientTest
open scoped ContDiff

/-- The reflected cutoff `x ↦ χ(-x)`. -/
def Cutoff.reflect (χ : Cutoff) : Cutoff :=
  ⟨fun x ↦ χ.field (-x), χ.smooth.comp contDiff_id.neg,
    χ.compact.comp_homeomorph (Homeomorph.neg ℝ^3)⟩

/-- An even cutoff is its own reflection. -/
private theorem Cutoff.reflect_eq_of_even (χ : Cutoff) (hχ : ∀ x, χ.field (-x) = χ.field x) :
    χ.reflect = χ := Cutoff.ext (funext hχ)

/-- The point reflection as a linear isometry equivalence of L². -/
def l2ReflectionEquiv : L2 ≃ₗᵢ[ℝ] L2 :=
  LinearIsometryEquiv.ofSurjective reflection (fun u ↦ ⟨reflection u, reflection_involutive u⟩)

/-- Reflection `x ↦ -x` acting componentwise on gradient tensors. -/
def gradientReflection : GradientTensor ≃ₗᵢ[ℝ] GradientTensor :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 3 ↦ l2ReflectionEquiv)

/-- Reflection on gradient tensors is an involution. -/
private theorem gradientReflection_involutive (G : GradientTensor) :
    gradientReflection (gradientReflection G) = G := by
  ext i : 1
  exact reflection_involutive (G i)

/-- The reflected vector test `x ↦ -f(-x)`. -/
def reflectedTest (f : Test) : Test :=
  ⟨fun x ↦ -(f : ℝ^3 → ℝ^3) (-x), (f.smooth.comp contDiff_id.neg).neg,
    (f.compact.comp_homeomorph (Homeomorph.neg ℝ^3)).neg⟩

/-- The gradient of the reflected test is the reflected gradient tensor. -/
private theorem testGradient_reflected (f : Test) :
    Euler.MeanGradientTest.testGradient (reflectedTest f) =
      gradientReflection (Euler.MeanGradientTest.testGradient f) := by
  ext i : 1
  change derivativeColumn (reflectedTest f) i = reflection (derivativeColumn f i)
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (reflectedTest f) i,
    reflection_ae (derivativeColumn f i),
    measurePreserving_reflection.quasiMeasurePreserving.ae (derivativeColumn_ae f i)]
    with x ht hr hf
  rw [ht, hr, hf]
  change fderiv ℝ (fun y ↦ -(f : ℝ^3 → ℝ^3) (-y)) x _ = _
  rw [fderiv_neg_reflect _ (f.smooth.differentiable (by simp))]

/-- Reflection preserves the homogeneous gradient space. -/
theorem gradientReflection_homogeneous (u : homogeneousSpace) :
    gradientReflection (u : GradientTensor) ∈ homogeneousSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact Euler.MeanGradientTest.testGradient.range.isClosed_topologicalClosure.preimage
      (gradientReflection.continuous.comp continuous_subtype_val)
  · intro f
    change gradientReflection (Euler.MeanGradientTest.testGradient f) ∈ homogeneousSpace
    rw [← testGradient_reflected]
    exact Euler.MeanGradientTest.testGradient.range.le_topologicalClosure
      (LinearMap.mem_range_self _ _)

/-- Reflection restricted to the homogeneous gradient space. -/
def homogeneousReflection : homogeneousSpace →ₗᵢ[ℝ] homogeneousSpace where
  toFun u := ⟨gradientReflection (u : GradientTensor), gradientReflection_homogeneous u⟩
  map_add' u v := by apply Subtype.ext; exact map_add gradientReflection _ _
  map_smul' c u := by apply Subtype.ext; exact map_smul gradientReflection c _
  norm_map' u := gradientReflection.norm_map (u : GradientTensor)

/-- Reflection on homogeneous gradients is an involution. -/
private theorem homogeneousReflection_involutive (u : homogeneousSpace) :
    homogeneousReflection (homogeneousReflection u) = u := by
  apply Subtype.ext
  exact gradientReflection_involutive (u : GradientTensor)

/-- On test gradients, reflection is represented by the reflected test. -/
private theorem homogeneousReflection_test (f : Test) :
    homogeneousReflection (homogeneousGradient f) = homogeneousGradient (reflectedTest f) := by
  apply Subtype.ext
  exact (testGradient_reflected f).symm

/-- Reflection on homogeneous gradients is self-adjoint. -/
private theorem homogeneousReflection_inner_shift (u v : homogeneousSpace) :
    ⟪homogeneousReflection u, v⟫_ℝ = ⟪u, homogeneousReflection v⟫_ℝ := by
  calc
    _ = ⟪homogeneousReflection u, homogeneousReflection (homogeneousReflection v)⟫_ℝ := by
      rw [homogeneousReflection_involutive]
    _ = _ := homogeneousReflection.inner_map_map u (homogeneousReflection v)

/-- Curl of `y ↦ -f(-y)` at `x` is curl of `f` at `-x`. -/
private theorem vectorCurl_neg_reflect (f : ℝ^3 → ℝ^3) (hf : Differentiable ℝ f) (x : ℝ^3) :
    vectorCurl (fun y ↦ -f (-y)) x = vectorCurl f (-x) := by
  have hleft : Differentiable ℝ (fun y ↦ -f (-y)) := (hf.comp differentiable_id.neg).neg
  rw [vectorCurl_eq_matrix _ x (hleft x),
    fderiv_neg_reflect f hf, ← vectorCurl_eq_matrix f (-x) (hf (-x))]

/-- Reflection of `curl(χ f)` is `curl((χ ∘ neg)(reflected f))`. -/
private theorem testCurl_reflected (χ : Cutoff) (f : Test) :
    reflection (testCurl χ f) = testCurl χ.reflect (reflectedTest f) := by
  apply Lp.ext
  filter_upwards [reflection_ae (testCurl χ f),
    measurePreserving_reflection.quasiMeasurePreserving.ae (testCurl_ae χ f),
    testCurl_ae χ.reflect (reflectedTest f)] with x hr hχ ht
  rw [hr, hχ, ht]
  have he := vectorCurl_neg_reflect (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y)
    ((χ.smooth.smul f.smooth).differentiable (by simp)) x
  simpa only [Cutoff.reflect, reflectedTest, smul_neg] using he.symm

/-- Reflecting the cutoff curl of `u` gives the cutoff curl, for the reflected cutoff, of the
reflected `u`. -/
private theorem cutoffCurl_reflection (χ : Cutoff) (u : homogeneousSpace) :
    reflection (cutoffCurl χ u) = cutoffCurl χ.reflect (homogeneousReflection u) := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (reflection.continuous.comp (cutoffCurl χ).continuous)
      ((cutoffCurl χ.reflect).continuous.comp homogeneousReflection.continuous)
  · intro f
    rw [homogeneousReflection_test, cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_reflected χ f

/-- Reflecting the weak potential of `z` gives the weak potential, for the reflected cutoff, of the
reflected `z`. -/
private theorem weakPotential_reflection (χ : Cutoff) (z : L2) :
    homogeneousReflection (weakPotential χ z) = weakPotential χ.reflect (reflection z) := by
  apply ext_inner_right ℝ
  intro v
  calc
    _ = ⟪weakPotential χ z, homogeneousReflection v⟫_ℝ :=
      homogeneousReflection_inner_shift _ _
    _ = ⟪z, cutoffCurl χ (homogeneousReflection v)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left (cutoffCurl χ) _ z
    _ = ⟪reflection z, reflection (cutoffCurl χ (homogeneousReflection v))⟫_ℝ :=
      (reflection.inner_map_map _ _).symm
    _ = ⟪reflection z, cutoffCurl χ.reflect v⟫_ℝ := by
      rw [cutoffCurl_reflection, homogeneousReflection_involutive]
    _ = _ := (ContinuousLinearMap.adjoint_inner_left (cutoffCurl χ.reflect) v _).symm

/-- Reflection covariance of the mixed operators: both cutoffs and the input are reflected. -/
private theorem mixedBoundaryOperator_reflection (χ ψ : Cutoff) (z : L2) :
    reflection (mixedBoundaryOperator χ ψ z) =
      mixedBoundaryOperator χ.reflect ψ.reflect (reflection z) := by
  change reflection (cutoffCurl χ (weakPotential ψ z)) =
    cutoffCurl χ.reflect (weakPotential ψ.reflect (reflection z))
  rw [cutoffCurl_reflection, weakPotential_reflection]

/-- Reflection covariance of the boundary operator. -/
theorem boundaryOperator_reflection (χ : Cutoff) (z : L2) :
    reflection (boundaryOperator χ z) = boundaryOperator χ.reflect (reflection z) :=
  mixedBoundaryOperator_reflection χ χ z

/-- For an even cutoff, the boundary operator commutes with reflection. -/
private theorem boundaryOperator_reflection_of_even (χ : Cutoff)
    (hχ : ∀ x, χ.field (-x) = χ.field x) (z : L2) :
    reflection (boundaryOperator χ z) = boundaryOperator χ (reflection z) := by
  rw [boundaryOperator_reflection, Cutoff.reflect_eq_of_even χ hχ]

/-- The boundary operator of the rescaled cutoff `scaledCutoff ℓ` commutes with the point
reflection. -/
theorem scaledBoundaryOperator_reflection (ℓ : ℝ) (hℓ : 0 < ℓ) (z : L2) :
    reflection (boundaryOperator (scaledCutoff ℓ hℓ) z) =
      boundaryOperator (scaledCutoff ℓ hℓ) (reflection z) :=
  boundaryOperator_reflection_of_even (scaledCutoff ℓ hℓ) (scaledCutoff_even ℓ hℓ) z

end EulerMeanBoundary
