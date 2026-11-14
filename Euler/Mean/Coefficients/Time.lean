/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Euler.Mean.Coefficients.Multipliers
public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Time derivatives of multiplier paths

The mean equation (3.24) differentiates `FᵀF` and `F` in time. Here a pointwise time derivative
of a continuous matrix field path, continuous in sup norm, gives the time derivative of the L²
multiplier path. The proof evaluates the Bochner fundamental theorem of calculus pointwise
rather than assuming an operator derivative.

## Main definitions

* `operatorPath`: the multiplier path of a continuous coefficient path.

## Main results

* `operatorPath_hasDerivWithinAt`: pointwise time derivatives of the coefficients give the time
  derivative of the multiplier path.
* `operatorPath_inverse`: pointwise inverse coefficient paths give inverse operator paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace Set EulerMeanSolenoidal Euler.VolterraConvolution
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance

/-- The operator path `t ↦ multiplier (A t)` of a continuous coefficient path. -/
@[expose] def operatorPath (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  ⟨fun t ↦ multiplierMap (A t), multiplierMap.continuous.comp A.continuous⟩

/-- Fundamental theorem of calculus for a matrix field path, in the sup norm. -/
private theorem field_integral_eq_sub (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) =
      extendPath (Y := Field) T hT A t - extendPath (Y := Field) T hT A 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  let ev : Field →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) := BoundedContinuousFunction.evalCLM ℝ x
  have hcA := ev.continuous.comp (extendPath_continuous (Y := Field) T hT A)
  have hcA' := ev.continuous.comp (extendPath_continuous (Y := Field) T hT A')
  calc
    (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) x =
        ∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s x := by
      change ev (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) =
        ∫ s in (0 : ℝ)..t, ev (extendPath (Y := Field) T hT A' s)
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (E := Field)
        (F := ℝ^3 →L[ℝ] ℝ^3) (μ := volume) ev
        ((extendPath_continuous (Y := Field) T hT A').intervalIntegrable 0 t)).symm
    _ = extendPath (Y := Field) T hT A t x - extendPath (Y := Field) T hT A 0 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcA.continuousOn
        ?_ (hcA'.intervalIntegrable 0 t)
      intro s hs
      have hsT : s < T := hs.2.trans_le ht.2
      exact (hpoint s ⟨hs.1.le, hsT.le⟩ x).hasDerivAt (Icc_mem_nhds hs.1 hsT)

/-- If `A(s)(x)` has pointwise derivative `A'(t)(x)` within `[0, T]` for every `x`, and `A'` is
continuous in sup norm, then `A` has derivative `A'(t)` in the sup norm. -/
theorem field_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath (Y := Field) T hT A) (extendPath (Y := Field) T hT A' t)
    (Icc (0 : ℝ) T) t := by
  have hc := extendPath_continuous (Y := Field) T hT A'
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_add (extendPath (Y := Field) T hT A 0)).hasDerivWithinAt.congr_of_mem ?_ ht
  intro s hs
  rw [field_integral_eq_sub T hT A A' hpoint s hs]
  abel

/-- Pointwise time derivatives `A'` of a coefficient path give the time derivative `operatorPath T
A'` of the multiplier path, within `[0, T]`. -/
theorem operatorPath_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (operatorPath T A)) (operatorPath T A' t)
        (Icc (0 : ℝ) T) t := by
  intro t
  have hlinear : HasFDerivAt (fun A : Field ↦ multiplierMap A) multiplierMap
      (extendPath (Y := Field) T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Field) (F := L2 →L[ℝ] L2) multiplierMap
  have hfield := field_hasDerivWithinAt T hT A A' hpoint t t.property
  have hd : HasDerivWithinAt (fun s ↦ multiplierMap (extendPath (Y := Field) T hT A s))
      (multiplierMap (extendPath (Y := Field) T hT A' t)) (Icc (0 : ℝ) T) t :=
    hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s ↦ multiplierMap (A (projIcc 0 T hT s)))
    (multiplierMap (A' t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s ↦ multiplierMap (A (projIcc 0 T hT s)))
    (multiplierMap (A' (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

/-- Pointwise inverse coefficient paths give inverse operator paths. -/
theorem operatorPath_inverse (T : ℝ) (A B : C(Icc (0 : ℝ) T, Field))
    (hAB : ∀ t x v, A t x (B t x v) = v) :
    ∀ t (u : L2), operatorPath T A t (operatorPath T B t u) = u := by
  intro t u
  exact multiplier_inverse (A t) (B t) (hAB t) u

/-- A pointwise quadratic upper bound along the coefficient path gives the same bound for the
operator path. -/
theorem operatorPath_quadratic_upper (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (K : ℝ)
    (hA : ∀ t x v, ⟪A t x v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) :
    ∀ t (u : L2), ⟪operatorPath T A t u, u⟫_ℝ ≤ K * ‖u‖^2 := by
  intro t u
  exact multiplier_quadratic_upper (A t) K (hA t) u

end Euler.MeanCoefficients
