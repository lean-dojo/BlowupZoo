/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Differentiation.Mixed
public import Euler.Mean.Translation.Solenoidal
import PDE.FDeriv.PartialDeriv.Transforms

/-!
# Translation covariance of the boundary operators

Spatial derivatives of the mean inverse are taken through the translation group, which requires
knowing how translation interacts with the boundary operator. Translation acts on homogeneous
gradient tensors by pullback of each component, and it is represented on tests by `f ↦ f(· + a)`.

The main result is `mixedBoundaryOperator_translation`: translating the output of `curl χ N ψ curl`
is the same as translating both cutoffs and the input. The difference quotients of
`Euler.Mean.Boundary.Difference` are built on this.

## Main definitions

* `homogeneousTranslation`: translation by `a` on the homogeneous gradient space.

## Main results

* `cutoffCurl_translation`: translation covariance of the cutoff curl.
* `weakPotential_translation`: translation covariance of the weak potential.
* `mixedBoundaryOperator_translation`: translation covariance of the mixed boundary operator.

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

open PDE (partialDeriv_comp_add_right)
open MeasureTheory InnerProductSpace EulerVectorCalculus EulerMeanSolenoidal EulerMeanCutoffCurl
  Euler.MeanGradientTest
open scoped ContDiff

/-- Spatial translation by `a` as a linear isometry equivalence of L². -/
def l2TranslationEquiv (a : ℝ^3) : L2 ≃ₗᵢ[ℝ] L2 :=
  LinearIsometryEquiv.ofSurjective (translation a) (fun u ↦
    ⟨translation (-a) u, by rw [translation_add, add_neg_cancel, translation_zero]⟩)

/-- Translation by `a` acting componentwise on gradient tensors. -/
def gradientTranslation (a : ℝ^3) : GradientTensor ≃ₗᵢ[ℝ] GradientTensor :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 3 ↦ l2TranslationEquiv a)

/-- Translations on gradient tensors compose additively. -/
private theorem gradientTranslation_add (a b : ℝ^3) (G : GradientTensor) :
    gradientTranslation a (gradientTranslation b G) = gradientTranslation (a+b) G := by
  ext i : 1
  exact translation_add a b (G i)

/-- Translation by zero is the identity on gradient tensors. -/
private theorem gradientTranslation_zero (G : GradientTensor) : gradientTranslation 0 G = G := by
  ext i : 1
  exact translation_zero (G i)

/-- The vector test translated by `a`: `x ↦ f(x + a)`. -/
def translatedTest (a : ℝ^3) (f : Test) : Test :=
  ⟨fun x ↦ (f : ℝ^3 → ℝ^3) (x+a), f.smooth.comp (contDiff_id.add contDiff_const),
    f.compact.comp_homeomorph (Homeomorph.addRight a)⟩

/-- The gradient of a translated test is the translated gradient. -/
private theorem testGradient_translated (a : ℝ^3) (f : Test) :
    Euler.MeanGradientTest.testGradient (translatedTest a f) =
      gradientTranslation a (Euler.MeanGradientTest.testGradient f) := by
  ext i : 1
  change derivativeColumn (translatedTest a f) i = translation a (derivativeColumn f i)
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (translatedTest a f) i,
    translation_ae a (derivativeColumn f i),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (derivativeColumn_ae f i)] with x ht ha hf
  rw [ht, ha, hf]
  change fderiv ℝ (fun y ↦ (f : ℝ^3 → ℝ^3) (y+a)) x _ = _
  rw [fderiv_comp_add_right]

/-- Translation preserves the closed subspace of homogeneous gradients. -/
theorem gradientTranslation_homogeneous (a : ℝ^3) (u : homogeneousSpace) :
    gradientTranslation a (u : GradientTensor) ∈ homogeneousSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact Euler.MeanGradientTest.testGradient.range.isClosed_topologicalClosure.preimage
      ((gradientTranslation a).continuous.comp continuous_subtype_val)
  · intro f
    change gradientTranslation a (Euler.MeanGradientTest.testGradient f) ∈ homogeneousSpace
    rw [← testGradient_translated]
    exact Euler.MeanGradientTest.testGradient.range.le_topologicalClosure
      (LinearMap.mem_range_self _ _)

/-- Translation by `a` restricted to the homogeneous gradient space. -/
def homogeneousTranslation (a : ℝ^3) : homogeneousSpace →ₗᵢ[ℝ] homogeneousSpace where
  toFun u := ⟨gradientTranslation a (u : GradientTensor), gradientTranslation_homogeneous a u⟩
  map_add' u v := by apply Subtype.ext; exact map_add (gradientTranslation a) _ _
  map_smul' c u := by apply Subtype.ext; exact map_smul (gradientTranslation a) c _
  norm_map' u := (gradientTranslation a).norm_map (u : GradientTensor)

/-- Translations on homogeneous gradients compose additively. -/
private theorem homogeneousTranslation_add (a b : ℝ^3) (u : homogeneousSpace) :
    homogeneousTranslation a (homogeneousTranslation b u) = homogeneousTranslation (a+b) u := by
  apply Subtype.ext
  exact gradientTranslation_add a b (u : GradientTensor)

/-- Translation by zero is the identity on homogeneous gradients. -/
private theorem homogeneousTranslation_zero (u : homogeneousSpace) :
    homogeneousTranslation 0 u = u := by
  apply Subtype.ext
  exact gradientTranslation_zero (u : GradientTensor)

/-- On test gradients, translation is represented by the translated test. -/
private theorem homogeneousTranslation_test (a : ℝ^3) (f : Test) :
    homogeneousTranslation a (homogeneousGradient f) =
      homogeneousGradient (translatedTest a f) := by
  apply Subtype.ext
  exact (testGradient_translated a f).symm

/-- The adjoint of translation by `a` on homogeneous gradients is translation by `-a`. -/
private theorem homogeneousTranslation_inner_shift (a : ℝ^3) (u v : homogeneousSpace) :
    ⟪homogeneousTranslation a u, v⟫_ℝ = ⟪u, homogeneousTranslation (-a) v⟫_ℝ := by
  calc
    _ = ⟪homogeneousTranslation a u,
        homogeneousTranslation a (homogeneousTranslation (-a) v)⟫_ℝ := by
      rw [homogeneousTranslation_add, add_neg_cancel, homogeneousTranslation_zero]
    _ = _ := (homogeneousTranslation a).inner_map_map _ _

/-- Curl commutes with translation. -/
private theorem vectorCurl_translated (a : ℝ^3) (f : ℝ^3 → ℝ^3) (x : ℝ^3) :
    vectorCurl (fun y ↦ f (y+a)) x = vectorCurl f (x+a) := by
  ext i
  simp only [vectorCurl, curl_apply, partialDeriv_comp_add_right _ (fun y ↦ f y _) a]

/-- `τ_a curl(χ f) = curl((τ_a χ)(τ_a f))`. -/
private theorem testCurl_translated (a : ℝ^3) (χ : Cutoff) (f : Test) :
    translation a (testCurl χ f) = testCurl (χ.translate a) (translatedTest a f) := by
  apply Lp.ext
  filter_upwards [translation_ae a (testCurl χ f),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (testCurl_ae χ f), testCurl_ae (χ.translate a) (translatedTest a f)] with x ha hχ ht
  rw [ha, hχ, ht]
  exact (vectorCurl_translated a (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) x).symm

/-- Translating the cutoff curl of `u` by `a` gives the cutoff curl, for `τ_a χ`, of the translated
`u`. -/
private theorem cutoffCurl_translation (a : ℝ^3) (χ : Cutoff) (u : homogeneousSpace) :
    translation a (cutoffCurl χ u) = cutoffCurl (χ.translate a) (homogeneousTranslation a u) := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq ((translation a).continuous.comp (cutoffCurl χ).continuous)
      ((cutoffCurl (χ.translate a)).continuous.comp (homogeneousTranslation a).continuous)
  · intro f
    rw [homogeneousTranslation_test, cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_translated a χ f

/-- Translating the weak potential of `z` by `a` gives the weak potential, for `τ_a χ`, of the
translated `z`. -/
private theorem weakPotential_translation (a : ℝ^3) (χ : Cutoff) (z : L2) :
    homogeneousTranslation a (weakPotential χ z) =
      weakPotential (χ.translate a) (translation a z) := by
  apply ext_inner_right ℝ
  intro v
  calc
    _ = ⟪weakPotential χ z, homogeneousTranslation (-a) v⟫_ℝ :=
      homogeneousTranslation_inner_shift a _ _
    _ = ⟪z, cutoffCurl χ (homogeneousTranslation (-a) v)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left (cutoffCurl χ) _ z
    _ = ⟪translation a z, translation a (cutoffCurl χ (homogeneousTranslation (-a) v))⟫_ℝ :=
      ((translation a).inner_map_map _ _).symm
    _ = ⟪translation a z, cutoffCurl (χ.translate a) v⟫_ℝ := by
      rw [cutoffCurl_translation, homogeneousTranslation_add, add_neg_cancel,
          homogeneousTranslation_zero]
    _ = _ := (ContinuousLinearMap.adjoint_inner_left (cutoffCurl (χ.translate a)) v _).symm

/-- Translation covariance: `τ_a (curl χ N ψ curl z) = curl (τ_a χ) N (τ_a ψ) curl (τ_a z)`. -/
theorem mixedBoundaryOperator_translation (a : ℝ^3) (χ ψ : Cutoff) (z : L2) :
    translation a (mixedBoundaryOperator χ ψ z) =
      mixedBoundaryOperator (χ.translate a) (ψ.translate a) (translation a z) := by
  change translation a (cutoffCurl χ (weakPotential ψ z)) =
    cutoffCurl (χ.translate a) (weakPotential (ψ.translate a) (translation a z))
  rw [cutoffCurl_translation, weakPotential_translation]

end EulerMeanBoundary
