/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.SpatialFamily
public import Euler.Analysis.Lp.Smooth.Field.Jets

/-!
# Translation derivatives of forcing paths

Spatial translation acts on continuous paths of `L²` fields. When the spatial jets of the forcing
are continuous paths, the translation orbit is smooth in `C(time, L²)`, with derivative norms
bounded by the uniform jet norms and no loss. The forcing `f` of the mean inverse (3.19) is handled
this way.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.ContinuousForcing

open MeasureTheory ContinuousLinearMap EulerLpTranslation Euler.LpDerivative
  Euler.ContinuousSpatialFamily
open scoped ContDiff

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordinary translation applied to every value of a continuous L² path. -/
@[expose] def translate (a : ℝ^3) (f : C(K, L2Space V)) : C(K, L2Space V) :=
  (EulerLpTranslation.translation a).toContinuousLinearMap.compLeftContinuous ℝ K f

omit [CompactSpace K] in
/-- The translated path at `t` is the translation of `f t` by `a`. -/
@[simp] theorem translate_apply (a : ℝ^3) (f : C(K, L2Space V)) (t : K) :
    translate a f t = EulerLpTranslation.translation a (f t) := by rfl

variable (A : K → SmoothL2Field V)
  (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
  (f : C(K, L2Space V)) (hf : ∀ t, f t = (A t).toLp)

/-- The original ordinary spatial jet, as a continuous L² path. -/
@[expose] def spatialJetPath (n : ℕ) : C(K, L2Space (ℝ^3 [×n]→L[ℝ] V)) :=
  ⟨fun t ↦ (A t).jetLp n, hA n⟩

/-- The translation jets form a continuous path because they are
bounded linear images of the original ordinary L² spatial jets. -/
def orbitJetPath (n : ℕ) (a : ℝ^3) : C(K, ℝ^3 [×n]→L[ℝ] L2Space V) :=
  (multilinearBundling (P := ℝ^3) (V := V) volume n).compLeftContinuous ℝ K
    (translate a (spatialJetPath A hA n))

include hf in
omit [CompactSpace K] in
/-- The orbit jet path is the iterated derivative of the translated forcing in the translation
parameter. -/
theorem orbitJetPath_eq (n : ℕ) (a : ℝ^3) (t : K) :
    orbitJetPath A hA n a t = iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translate b f t) a := by
  change multilinearBundling (P := ℝ^3) (V := V) volume n
      (EulerLpTranslation.translation a ((A t).jetLp n)) =
    iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ EulerLpTranslation.translation b (f t)) a
  rw [hf t]
  exact ((A t).iteratedFDeriv_translation_eq n a).symm

/-- This package contains only pointwise spatial derivatives and their
original uniform-time L² bounds. -/
private def forcingFamily : SpatialFamily K (L2Space V) where
  field a := translate a f
  smooth t := by
    change ContDiff ℝ ∞ (fun a : ℝ^3 ↦ EulerLpTranslation.translation a (f t))
    rw [hf t]
    exact (A t).translation_contDiff
  jet := orbitJetPath A hA
  jet_eq := orbitJetPath_eq A hA f hf
  bound n := ‖spatialJetPath A hA n‖
  bound_nonneg n := norm_nonneg _
  bounded n a t := by
    change ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ EulerLpTranslation.translation b (f t)) a‖ ≤ _
    rw [hf t]
    exact ((A t).norm_iteratedFDeriv_translation_le n a).trans
      ((spatialJetPath A hA n).norm_coe_le_norm t)

include hA hf

/-- Smooth forcing slices with continuous spatial L² jets have a
smooth translation orbit in the uniform time norm. -/
theorem forcing_translation_contDiff : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translate a f) :=
  (forcingFamily A hA f hf).contDiff_field

end Euler.ContinuousForcing
