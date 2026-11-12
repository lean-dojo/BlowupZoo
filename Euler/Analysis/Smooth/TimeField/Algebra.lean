/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Smooth.TimeField.Calculus.Linear

/-!
# Sums of smooth time fields

Smooth bounded time fields form an additive group: the jets of a sum are the sums of the jets, with
the triangle inequality for their norms, and time derivatives add.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

universe u

namespace SmoothTimeField

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- The sum of two smooth time fields. -/
@[expose] def add (A B : SmoothTimeField K E V) : SmoothTimeField K E V where
  field := A.field + B.field
  smooth t := by exact (A.smooth t).add (B.smooth t)
  jet n := A.jet n + B.jet n
  jet_eq n t x := by
    change A.jet n t x + B.jet n t x =
      iteratedFDeriv ℝ n ((A.field t : E → V) + (B.field t : E → V)) x
    rw [A.jet_eq, B.jet_eq]
    exact (iteratedFDeriv_add_apply ((A.smooth t).contDiffAt.of_le (by simp))
      ((B.smooth t).contDiffAt.of_le (by simp))).symm

/-- The sum evaluates pointwise. -/
@[simp] theorem add_apply (A B : SmoothTimeField K E V) (t : K) (x : E) :
    (A.add B).field t x = A.field t x + B.field t x := by rfl

/-- The jets of a sum have norm at most the sum of the jet norms. -/
theorem add_jet_norm_le (A B : SmoothTimeField K E V) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
    ‖(A.add B).jet n‖ ≤ ‖A.jet n‖ + ‖B.jet n‖ := norm_add_le _ _

/-- The jets depend only on the field. -/
theorem jet_eq_of_field_eq (A B : SmoothTimeField K E V)
    (h : ∀ t x, A.field t x = B.field t x) (n : ℕ) : A.jet n = B.jet n := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rw [A.jet_eq, B.jet_eq]
  exact congrArg (fun f : E → V ↦ iteratedFDeriv ℝ n f x) (funext (h t))

end SmoothTimeField

namespace SmoothTimeField

open Set

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} {hT : 0 ≤ T}

/-- Time derivatives add. -/
theorem TimeDerivative.add
    {A A₁ B B₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (hA : TimeDerivative T hT A A₁) (hB : TimeDerivative T hT B B₁) :
    TimeDerivative T hT (A.add B) (A₁.add B₁) := by
  intro t x
  exact (hA t x).add (hB t x)

end SmoothTimeField
