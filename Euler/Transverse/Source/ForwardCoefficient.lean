/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Coefficients.PathJets

public import Euler.Analysis.Bounded.Field.ForwardGenerator
public import Euler.Analysis.Smooth.TimeField.Basic
public import Euler.Mean.Coefficients.Path

/-!
# The forward coefficient and its translated factorial bounds

The input consists of the source frame fields and their uniform jets.
The generator itself is constructed by the bounded-field Gram inverse. Its
spatial translation family is identified pointwise and estimated in the
uniform time-space norm.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceForwardCoefficient

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.BoundedFieldForwardGenerator Euler.Gevrey
  Euler.TimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable {K U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (Q Q₁ : SmoothTimeField K ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,ℝ^3 →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,ℝ^3 →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,ℝ^3 →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,ℝ^3 →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,ℝ^3 →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,ℝ^3 →ᵇ U →L[ℝ] U)) := inferInstance

/-- The bounded continuous source generator. -/
@[expose] def sourceGenerator : C(K,ℝ^3 →ᵇ U →L[ℝ] U) := generatorPath c hc Q.field Q₁.field hQ

/-- The bounded continuous projected-forcing coefficient. -/
@[expose] def sourceForcing : C(K,ℝ^3 →ᵇ E →L[ℝ] U) := leftInversePath c hc Q.field hQ

include hQ in
omit [CompleteSpace U] [CompleteSpace E] in
/-- Source lower bounds hold at every translated label. -/
theorem translated_lower (a : ℝ^3) (t : K) (x : ℝ^3) (v : U) :
    c*‖v‖^2 ≤ ‖translateCoefficientPath Q.field a t x v‖^2 := hQ t (x+a) v

/-- The generator of the translated frame is the translate of the generator. -/
private theorem sourceGenerator_translated (a : ℝ^3) :
    generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
      (translated_lower Q c hQ a) = translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) a := by
  rfl

/-- Translating the frame and then taking the left inverse gives the translate of the source
forcing coefficient. -/
private theorem sourceForcing_translated (a : ℝ^3) :
    leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) =
      translateCoefficientPath (sourceForcing Q c hc hQ) a := by rfl

/-- The generator's translated family is smooth in the uniform time-space norm. -/
theorem sourceGenerator_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a ↦
          generatorPath c hc (translateCoefficientPath Q.field a)
            (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) :=
            funext (fun a ↦ (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_contDiff c hc (translateCoefficientPath Q.field)
      (translateCoefficientPath Q₁.field)
    (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff

/-- The translation orbit of the source forcing coefficient is smooth. -/
theorem sourceForcing_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceForcing Q c hc hQ)) := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a ↦
          leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a ↦ (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_contDiff c hc (translateCoefficientPath Q.field) (translated_lower Q c hQ)
    Q.translation_contDiff

variable (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2 * gramCost c C₀ 1 * (Rc + 1) ≤ Ri)
  (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₁ * majorant Rc 0 n)

include hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The constructed source generator has a polynomial shift-zero coefficient bound. -/
theorem sourceGenerator_translation_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) a‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a ↦
          generatorPath c hc (translateCoefficientPath Q.field a)
            (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) :=
            funext (fun a ↦ (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_bound (translateCoefficientPath Q.field) (translateCoefficientPath Q₁.field)
    c hc (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff
    Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi
    (fun j x ↦
          Q.norm_iteratedFDeriv_translation_le j _
              (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x)
    (fun j x ↦
          Q₁.norm_iteratedFDeriv_translation_le j _
              (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (hbQ₁ j) x) n a

include hRc hC₀ hRi hbQ in
/-- The projected-forcing coefficient has the corresponding polynomial bound. -/
theorem sourceForcing_translation_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceForcing Q c hc hQ)) a‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a ↦
          leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a ↦ (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_bound (translateCoefficientPath Q.field) c hc (translated_lower Q c hQ)
    Q.translation_contDiff Rc C₀ Ri hRc hC₀ hRi
    (fun j x ↦
          Q.norm_iteratedFDeriv_translation_le j _
              (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x) n a

end Euler.SourceForwardCoefficient
