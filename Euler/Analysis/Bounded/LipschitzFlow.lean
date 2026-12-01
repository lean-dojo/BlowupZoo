/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.ODE.Gronwall
import PDE.Analysis.Evolution.ODE.Nonautonomous.Lipschitz
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# The global flow of a bounded, uniformly Lipschitz velocity

A continuous velocity field `v(t, x)` that is bounded and uniformly Lipschitz in `x` has a global
two-time flow `X(s, t, x)`: the solution at time `t` of `ẋ = v(t, x)` started from `x` at time `s`.
Existence is LeanPDE's global Picard theorem `exists_eq_hasDerivAt_of_lipschitz`, and ODE
uniqueness gives the cocycle and inverse identities. Grönwall's inequality gives the Lipschitz
dependence on the initial point. These flows are the particle maps of §3.2 and §3.8 at the level of
bounded continuous fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 1.6, 11 and 13.1.
-/

public section

noncomputable section

open Set Function Metric
open scoped Topology NNReal
open PDE.Analysis.Evolution (exists_eq_hasDerivAt_of_lipschitz)

namespace Euler.BoundedLipschitzFlow

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A velocity field on `ℝ × E` that is jointly continuous, uniformly Lipschitz in space with
constant `lipschitzConstant`, and bounded by `speedBound`. -/
structure Data where
  /-- The velocity field `v(t, x)`. -/
  velocity : ℝ → E → E
  /-- Joint continuity in time and space. -/
  continuous : Continuous (Function.uncurry velocity)
  /-- The uniform spatial Lipschitz constant. -/
  lipschitzConstant : ℝ≥0
  /-- Each time slice is Lipschitz with the uniform constant. -/
  lipschitz : ∀ t, LipschitzWith lipschitzConstant (velocity t)
  /-- The uniform speed bound. -/
  speedBound : ℝ≥0
  /-- The velocity is bounded by `speedBound` everywhere. -/
  speed : ∀ t x, ‖velocity t x‖ ≤ speedBound

namespace Data

variable {E} [CompleteSpace E] (V : Data E)

/-- Through every point `(s, x)` passes a global integral curve of the velocity. -/
theorem curve_exists (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t, HasDerivAt α (V.velocity t (α t)) t :=
  exists_eq_hasDerivAt_of_lipschitz V.continuous V.lipschitz s x

/-- The flow map: `V.flow s t x` is the position at time `t` of the integral curve through `x`
at time `s`. -/
@[expose] def flow (s t : ℝ) (x : E) : E := (V.curve_exists s x).choose t

/-- The flow from time `s` to the same time `s` is the identity. -/
@[simp] theorem flow_initial (s : ℝ) (x : E) : V.flow s s x = x :=
  (V.curve_exists s x).choose_spec.1

/-- The flow solves the ODE in its second time argument. -/
theorem flow_hasDerivAt (s t : ℝ) (x : E) :
    HasDerivAt (fun r ↦ V.flow s r x) (V.velocity t (V.flow s t x)) t :=
  (V.curve_exists s x).choose_spec.2 t

/-- The flow is continuous in its second time argument. -/
theorem flow_continuous_time (s : ℝ) (x : E) : Continuous (fun t ↦ V.flow s t x) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (V.flow_hasDerivAt s t x).continuousAt)

/-- Every integral curve through `x` at time `s` coincides with the flow. -/
theorem flow_unique (s : ℝ) (x : E) (α : ℝ → E)
    (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t) (hαs : α s = x) :
    α = fun t ↦ V.flow s t x := by
  apply ODE_solution_unique_univ (v := V.velocity) (s := fun _ ↦ Set.univ)
    (t₀ := s) (fun t ↦ (V.lipschitz t).lipschitzOnWith)
    (fun t ↦ ⟨hα t, Set.mem_univ _⟩)
    (fun t ↦ ⟨V.flow_hasDerivAt s t x, Set.mem_univ _⟩)
  simpa only [V.flow_initial] using hαs

/-- The cocycle identity `X(s, t) ∘ X(r, s) = X(r, t)`. -/
theorem flow_cocycle (r s t : ℝ) (x : E) :
    V.flow s t (V.flow r s x) = V.flow r t x := by
  have h := V.flow_unique s (V.flow r s x) (fun t ↦ V.flow r t x)
    (fun t ↦ V.flow_hasDerivAt r t x) rfl
  exact (congrFun h t).symm

/-- Running the flow from `s` to `t` and back to `s` is the identity. -/
@[simp] theorem flow_inverse (s t : ℝ) (x : E) :
    V.flow t s (V.flow s t x) = x := by
  rw [V.flow_cocycle, V.flow_initial]

/-- Each trajectory is Lipschitz in time with constant the speed bound. -/
theorem flow_lipschitz_time (s : ℝ) (x : E) :
    LipschitzWith V.speedBound (fun t ↦ V.flow s t x) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (V.flow_hasDerivAt s t x).differentiableAt)
  intro t
  rw [(V.flow_hasDerivAt s t x).deriv]
  exact_mod_cast V.speed t (V.flow s t x)

omit [CompleteSpace E] in
/-- A two-sided Grönwall estimate for global trajectories. -/
private theorem trajectory_distance (α β : ℝ → E)
    (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t)
    (hβ : ∀ t, HasDerivAt β (V.velocity t (β t)) t) (a b : ℝ) :
    dist (α b) (β b) ≤ dist (α a) (β a) * Real.exp (V.lipschitzConstant * |b - a|) := by
  have hαc : Continuous α := continuous_iff_continuousAt.mpr (fun t ↦ (hα t).continuousAt)
  have hβc : Continuous β := continuous_iff_continuousAt.mpr (fun t ↦ (hβ t).continuousAt)
  by_cases hab : a ≤ b
  · have h := dist_le_of_trajectories_ODE V.lipschitz hαc.continuousOn
      (fun t _ ↦ (hα t).hasDerivWithinAt) hβc.continuousOn
      (fun t _ ↦ (hβ t).hasDerivWithinAt) (le_refl (dist (α a) (β a))) b ⟨hab, le_rfl⟩
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using h
  · have hba : b ≤ a := le_of_not_ge hab
    have hlip (t : ℝ) : LipschitzWith V.lipschitzConstant
        (fun x ↦ -V.velocity (-t) x) := (V.lipschitz (-t)).neg
    have hαr (t : ℝ) :
        HasDerivAt (fun r ↦ α (-r)) (-V.velocity (-t) (α (-t))) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hα (-t)).scomp t (hasDerivAt_neg t)
    have hβr (t : ℝ) :
        HasDerivAt (fun r ↦ β (-r)) (-V.velocity (-t) (β (-t))) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hβ (-t)).scomp t (hasDerivAt_neg t)
    have h := dist_le_of_trajectories_ODE hlip
      (hαc.comp continuous_neg).continuousOn (fun t _ ↦ (hαr t).hasDerivWithinAt)
      (hβc.comp continuous_neg).continuousOn (fun t _ ↦ (hβr t).hasDerivWithinAt)
      (le_refl (dist (α (-(-a))) (β (-(-a))))) (-b) ⟨by linarith, le_rfl⟩
    have he : -b - (-a) = |b - a| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      ring
    simpa only [Function.comp_apply, neg_neg, he] using h

/-- Grönwall bound: two trajectories at time `t` are at most `e^{L|t-s|}` times their initial
distance apart. -/
theorem flow_distance_initial (s t : ℝ) (x y : E) :
    dist (V.flow s t x) (V.flow s t y) ≤
      dist x y * Real.exp (V.lipschitzConstant * |t - s|) := by
  simpa only [V.flow_initial] using V.trajectory_distance
    (fun t ↦ V.flow s t x) (fun t ↦ V.flow s t y)
    (fun t ↦ V.flow_hasDerivAt s t x) (fun t ↦ V.flow_hasDerivAt s t y) s t

end Data

end Euler.BoundedLipschitzFlow
