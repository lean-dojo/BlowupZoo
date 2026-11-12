/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PDE.Analysis.Calculus.Gradient

public import Euler.Mean.Boundary.Translation

/-!
# Difference quotients of the boundary operator

Difference quotients in space of the boundary operator are taken through translations of the cutoff
(see `Euler.Mean.Boundary.Translation`). The cutoff difference quotient is `h⁻¹(τ_{ha} χ - χ)`, and
the operator bound `cutoffBound` of (3.22) is invariant under translation of the cutoff, so it
controls every translated cutoff uniformly. The factorial bounds of
`Euler.Mean.Boundary.Regularity.Gevrey` start from these quotients.

## Main definitions

* `Cutoff.differenceQuotient`: the difference quotient of a cutoff.

## Main results

* `cutoffBound_translate`: the cutoff bound is invariant under translation of the cutoff.
* `lpNorm_translated`: Lp norms are invariant under translation.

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

open MeasureTheory InnerProductSpace EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ENNReal Gradient

/-- Lp norms are invariant under translation of a continuous function. -/
private theorem lpNorm_translated {E : Type*} [NormedAddCommGroup E]
    (f : ℝ^3 → E) (hf : Continuous f) (a : ℝ^3) (p : ℝ≥0∞) :
    lpNorm (fun x ↦ f (x+a)) p volume = lpNorm f p volume := by
  have hm := measurePreserving_add_right (volume : Measure ℝ^3) a
  simpa only [toReal_eLpNorm, Function.comp_def] using
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm)

/-- The cutoff bound is invariant under translation of the cutoff. -/
theorem cutoffBound_translate (χ : Cutoff) (a : ℝ^3) :
    cutoffBound (χ.translate a) = cutoffBound χ := by
  have hgrad : ∇ (χ.translate a).field = fun x ↦ ∇ χ.field (x+a) :=
    funext fun x ↦ gradient_translated a χ.field x
  unfold cutoffBound
  rw [hgrad]
  change 3 * cutoffCurlConstant *
    (lpNorm (fun x ↦ χ.field (x+a)) ∞ volume + lpNorm (fun x ↦ ∇ χ.field (x+a)) 3 volume) =
        _
  rw [lpNorm_translated χ.field χ.smooth.continuous,
    lpNorm_translated (∇ χ.field) (PDE.Analysis.contDiff_top_gradient χ.smooth).continuous]

/-- The cutoff difference quotient `x ↦ h⁻¹(χ(x + h a) - χ(x))`. -/
@[expose] def Cutoff.differenceQuotient (χ : Cutoff) (a : ℝ^3) (h : ℝ) : Cutoff :=
  ((χ.translate (h • a)).sub χ).scale h⁻¹

/-- Pointwise formula for the cutoff difference quotient. -/
theorem Cutoff.differenceQuotient_field (χ : Cutoff) (a : ℝ^3) (h : ℝ) (x : ℝ^3) :
    (χ.differenceQuotient a h).field x = h⁻¹ * (χ.field (x + h • a) - χ.field x) := by rfl

end EulerMeanBoundary
