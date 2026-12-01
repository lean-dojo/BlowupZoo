/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Comp

public import Euler.Analysis.Lp.Smooth.Family.Basic

/-!
# All-order regularity of smooth families

The value map of a smooth parameter family is smooth into L², and its `n`-th derivative is bounded
by the L² norm of the `n`-th jet bound of the family.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpSmoothFamily.SmoothFamily

open MeasureTheory Filter Euler.LpDerivative
open scoped ContDiff Topology

universe u w

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Induction on the order for the smoothness of the value map. -/
private theorem contDiff_value_nat (n : ℕ) :
    ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothFamily μ P V),
      ContDiff ℝ n A.value := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a ↦ (A.hasFDerivAt_value a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (A.hasFDerivAt_value a).differentiableAt, by simp, ?_⟩
    rw [A.fderiv_value]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := Lp (P →L[ℝ] V) 2 μ) (F := P →L[ℝ] Lp V 2 μ)
      (derivativeBundling (p := 2) μ)).comp (ih (P →L[ℝ] V) A.derivative)

/-- Smoothness in the full L² norm, not merely pointwise in the measured variable. -/
theorem contDiff_value (A : SmoothFamily μ P V) : ContDiff ℝ ∞ A.value :=
  contDiff_infty.mpr (fun n ↦ contDiff_value_nat n V A)

end Euler.LpSmoothFamily.SmoothFamily
