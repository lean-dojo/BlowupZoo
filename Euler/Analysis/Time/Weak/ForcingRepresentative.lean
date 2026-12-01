/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Multiplier

/-!
# Representatives of linear forcing combinations

A sum of fixed spatial operator actions and time-dependent operator actions on Bochner fields has
the pointwise representative almost everywhere. This identifies the linear source, transport and
pressure combinations of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TimeLp

open MeasureTheory Set

variable {E V W H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A sum of fixed spatial and time-dependent operator actions has its pointwise representative. -/
theorem timeLinearForcing_ae (T : ℝ) (hT : 0 ≤ T) (D : E →L[ℝ] H) (B : V →L[ℝ] W)
    (A : C(Icc (0 : ℝ) T, W →L[ℝ] H)) (G : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (U : TimeLp T V) (F P : TimeLp T E) :
    (((D.compLpL 2 (timeMeasure T) F + timeMultiplier T hT A (B.compLpL 2 (timeMeasure T) U) +
      timeMultiplier T hT G (D.compLpL 2 (timeMeasure T) P)) : TimeLp T H) : ℝ → H)
          =ᵐ[timeMeasure T]
      fun t ↦ D (F t) + A (projIcc 0 T hT t) (B (U t)) + G (projIcc 0 T hT t) (D (P t)) := by
  let DF := D.compLpL 2 (timeMeasure T) F
  let BU := B.compLpL 2 (timeMeasure T) U
  let DP := D.compLpL 2 (timeMeasure T) P
  let AB := timeMultiplier T hT A BU
  let GP := timeMultiplier T hT G DP
  filter_upwards [Lp.coeFn_add (DF + AB) GP, Lp.coeFn_add DF AB,
    D.coeFn_compLpL F, B.coeFn_compLpL U, D.coeFn_compLpL P,
    timeMultiplier_ae T hT A BU, timeMultiplier_ae T hT G DP] with t h1 h2 h3 h4 h5 h6 h7
  change (DF + AB + GP) t = _
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, h3, h6, h7, h4, h5]
  rfl

end Euler.TimeLp
