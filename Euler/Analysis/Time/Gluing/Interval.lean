/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Topology.Piecewise
public import PDE.Analysis.Evolution.ODE.FiniteContinuation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Gluing first-order paths at an interior time

Two functions on the real line glue at `τ` to the function equal to the first before `τ` and the
second after it. Matching values give continuity, and matching values and derivatives give a
derivative at `τ`, so first-order evolutions glue through a common interior trace. The derivative
at the joining time comes from LeanPDE's gluing of ODE solutions on adjacent closed intervals.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeIntervalGlue

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function equal to `f` up to `τ` and to `g` after `τ`. -/
@[expose] def glue (τ : ℝ) (f g : ℝ → E) (t : ℝ) : E := if t ≤ τ then f t else g t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The glued function is `f` up to `τ`. -/
theorem glue_left (τ : ℝ) (f g : ℝ → E) (t : ℝ) (ht : t ≤ τ) : glue τ f g t = f t := by
  simp only [glue, ht, ite_true]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The glued function is `g` from `τ` on, given matching values. -/
theorem glue_right (τ : ℝ) (f g : ℝ → E) (hmatch : f τ = g τ) (t : ℝ) (ht : τ ≤ t) :
    glue τ f g t = g t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simpa only [glue, le_refl, ite_true] using hmatch
  · simp only [glue, not_le.mpr h, ite_false]

omit [NormedSpace ℝ E] in
/-- Continuous functions with matching values glue continuously. -/
theorem glue_continuous (τ : ℝ) (f g : ℝ → E) (hmatch : f τ = g τ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (glue τ f g) := by
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro t ht
  change t = τ at ht
  subst t
  exact hmatch

/-- Matching the value and derivative gives the derivative even at the joining time. -/
theorem glue_hasDerivWithinAt (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (f g f' g' : ℝ → E) (hmatch : f τ = g τ) (hmatch' : f' τ = g' τ)
    (hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t)
    (hg : ∀ t ∈ Icc τ S, HasDerivWithinAt g (g' t) (Icc τ S) t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (glue τ f g) (glue τ f' g' t) (Icc 0 S) t := by
  obtain ⟨w, hwl, hwr, hw⟩ := PDE.Analysis.Evolution.glue_ode_solution_Icc
    (fun s _ ↦ glue τ f' g' s) hτ0 hτS f g hmatch
    (fun s hs ↦ by rw [glue_left τ f' g' s hs.2]; exact hf s hs)
    (fun s hs ↦ by rw [glue_right τ f' g' hmatch' s hs.1]; exact hg s hs)
  have heq : EqOn (glue τ f g) w (Icc 0 S) := fun y hy ↦ by
    rcases le_total y τ with h | h
    · rw [glue_left τ f g y h, hwl y ⟨hy.1, h⟩]
    · rw [glue_right τ f g hmatch y h, hwr y ⟨h, hy.2⟩]
  exact (hw t ht).congr heq (heq ht)

end Euler.TimeIntervalGlue
