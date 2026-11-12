/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.TimeField.Paths.TimeJets

public import Euler.Analysis.Smooth.TimeField.Calculus.Chain
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The child particle map and its time derivatives

A parent particle map `X(t,y) = y + P(t,y)` and a change of labels `Y(t,a) = a + D(t,a)` compose to
the child map `X(t,Y(t,a)) = a + D(t,a) + P(t, a + D(t,a))`. Its displacement, velocity and
acceleration are written as smooth time fields built from `P`, `D` and their time derivatives
`P₁, P₂, D₁, D₂`. The velocity is `P₁∘Y + D₁ + DP∘Y·D₁` and the acceleration is
`P₂∘Y + 2 DP₁∘Y·D₁ + D²P∘Y(D₁,D₁) + D₂ + DP∘Y·D₂`. These are the new particle map (3.59) and the
formulas for its time derivatives in §3.8 of the paper.

## Main definitions

* `displacement`, `velocity`, `acceleration`: the child displacement and its claimed first and
  second time derivatives.

## Main results

* `map_composition`: the child position is the parent position at the new label.
* `displacement_time`, `velocity_time`: `velocity` and `acceleration` are the first and second
  time derivatives of the child displacement.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Euler.ChildParticleTime

open Set SmoothTimeField

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chain-rule term `DP(t, x + D(t,x))·V(t,x)`. -/
@[expose] def firstTerm (P D V : SmoothTimeField K E E) : SmoothTimeField K E E :=
  applyField (P.derivative.compDisplacement D) V

/-- The second-order chain-rule term `D²P(t, x + D(t,x))(V(t,x), V(t,x))`. -/
@[expose] def secondTerm (P D V : SmoothTimeField K E E) : SmoothTimeField K E E :=
  applyField (applyField (P.derivative.derivative.compDisplacement D) V) V

/-- The child displacement `P(t, x + D(t,x)) + D(t,x)` of the composed particle map. -/
@[expose] def displacement (P D : SmoothTimeField K E E) : SmoothTimeField K E E :=
  (P.compDisplacement D).add D

/-- The child velocity `P₁∘Y + D₁ + DP∘Y·D₁`, the time derivative of the child displacement. -/
@[expose] def velocity (P P₁ D D₁ : SmoothTimeField K E E) : SmoothTimeField K E E :=
  ((P₁.compDisplacement D).add D₁).add (firstTerm P D D₁)

/-- The child acceleration `P₂∘Y + 2 DP₁∘Y·D₁ + D²P∘Y(D₁,D₁) + D₂ + DP∘Y·D₂`. -/
@[expose] def acceleration (P P₁ P₂ D D₁ D₂ : SmoothTimeField K E E) : SmoothTimeField K E E :=
  (((((P₂.compDisplacement D).add (firstTerm P₁ D D₁)).add
    (firstTerm P₁ D D₁)).add (secondTerm P D D₁)).add D₂).add (firstTerm P D D₂)

@[simp] private theorem firstTerm_apply (P D V : SmoothTimeField K E E) (t : K) (x : E) :
    (firstTerm P D V).field t x = fderiv ℝ (P.field t : E → E) (x+D.field t x) (V.field t x) := by
  change P.derivativeField t (x+D.field t x) (V.field t x) = _
  rw [P.derivativeField_eq]

@[simp] private theorem secondTerm_apply (P D V : SmoothTimeField K E E) (t : K) (x : E) :
    (secondTerm P D V).field t x =
      fderiv ℝ (fderiv ℝ (P.field t : E → E)) (x+D.field t x) (V.field t x) (V.field t x) := by
  change P.derivative.derivativeField t (x+D.field t x) (V.field t x) (V.field t x) = _
  rw [P.derivative.derivativeField_eq]
  have he : (P.derivative.field t : E → E →L[ℝ] E) = fderiv ℝ (P.field t : E → E) :=
    funext (P.derivativeField_eq t)
  rw [he]

/-- The child displacement at `(t, x)` is `P(t, x + D(t, x)) + D(t, x)`. -/
@[simp] theorem displacement_apply (P D : SmoothTimeField K E E) (t : K) (x : E) :
    (displacement P D).field t x = P.field t (x+D.field t x)+D.field t x := by rfl

/-- The child velocity at `(t, x)` is `P₁(t, y) + D₁(t, x) + DP(t, y) D₁(t, x)` with
`y = x + D(t, x)`. -/
@[simp] theorem velocity_apply (P P₁ D D₁ : SmoothTimeField K E E) (t : K) (x : E) :
    (velocity P P₁ D D₁).field t x = P₁.field t (x+D.field t x)+D₁.field t x+
      fderiv ℝ (P.field t : E → E) (x+D.field t x) (D₁.field t x) := by
  simp only [velocity,SmoothTimeField.add_apply,compDisplacement_apply,firstTerm_apply]

/-- The child acceleration at `(t, x)` is `P₂ + 2 DP₁ D₁ + D²P (D₁, D₁) + D₂ + DP D₂`, with `P`,
`P₁`, `P₂` and their derivatives at `x + D(t, x)`. -/
@[simp] theorem acceleration_apply (P P₁ P₂ D D₁ D₂ : SmoothTimeField K E E) (t : K) (x : E) :
    (acceleration P P₁ P₂ D D₁ D₂).field t x = P₂.field t (x+D.field t x)+
      fderiv ℝ (P₁.field t : E → E) (x+D.field t x) (D₁.field t x)+
      fderiv ℝ (P₁.field t : E → E) (x+D.field t x) (D₁.field t x)+
      fderiv ℝ (fderiv ℝ (P.field t : E → E)) (x+D.field t x) (D₁.field t x) (D₁.field t x)+
      D₂.field t x+fderiv ℝ (P.field t : E → E) (x+D.field t x) (D₂.field t x) := by
  simp only [acceleration, SmoothTimeField.add_apply, compDisplacement_apply, firstTerm_apply,
      secondTerm_apply]

/-- The child position `x + displacement` is the parent position at the new label `x + D(t,x)`. -/
theorem map_composition (P D : SmoothTimeField K E E) (t : K) (x : E) :
    x+(displacement P D).field t x =
      (x+D.field t x)+P.field t (x+D.field t x) := by cas

section Time

variable {T : ℝ} {hT : 0 ≤ T} [CompleteSpace E]
  {P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) E E}

/-- If `P₁` and `D₁` are the time derivatives of `P` and `D`, the child velocity is the time
derivative of the child displacement. -/
theorem displacement_time (hP : TimeDerivative T hT P P₁) (hD : TimeDerivative T hT D D₁) :
    TimeDerivative T hT (displacement P D) (velocity P P₁ D D₁) := by
  have h := (hP.compDisplacement hD).add hD
  apply h.congr_fields (fun _ _ ↦ rfl)
  intro t x
  simp only [velocity,firstTerm,SmoothTimeField.add_apply,applyField_apply,compDisplacement_apply]
  abel

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
/-- With second time derivatives `P₂` and `D₂`, the child acceleration is the time derivative of
the child velocity. -/
theorem velocity_time (hP : TimeDerivative T hT P P₁) (hP₁ : TimeDerivative T hT P₁ P₂)
    (hD : TimeDerivative T hT D D₁) (hD₁ : TimeDerivative T hT D₁ D₂) :
    TimeDerivative T hT (velocity P P₁ D D₁) (acceleration P P₁ P₂ D D₁ D₂) := by
  have hd := SmoothTimeField.TimeDerivative.derivative T hT P P₁ hP
  have hp := (hd.compDisplacement hD).applyField hD₁
  have h := ((hP₁.compDisplacement hD).add hD₁).add hp
  apply h.congr_fields (fun _ _ ↦ rfl)
  intro t x
  simp only [acceleration, firstTerm, secondTerm, SmoothTimeField.add_apply, applyField_apply,
    compDisplacement_apply,
    _root_.add_apply]
  abel

end Time
end Euler.ChildParticleTime
