/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import PDE.Solution.Singularity.FiniteTime.NonlinearHeat.ConstantBlowUp
import FloatLib.Numerics.Automation.Interval

/-!
# Blowup of `u' = u ^ p`

For `p > 1` and `u(0) = u₀ > 0` the equation `u' = u ^ p` has the solution

`u(t) = ((p - 1) (T - t)) ^ (-1 / (p - 1))`, where `T = u₀ ^ (1 - p) / (p - 1)`,

which tends to infinity as `t` increases to `T`. `PowerODE.blowup` says that `T` is the exact
lifespan: a solution on a closed interval `[0, T']` has `T' < T` and is this one. So the maximal
solution lives on `[0, T)` and blows up at `T`.

This is level 0 of the blowup ladder of this repository, which climbs from here to the
Navier–Stokes equations, and levels 1 to 3 reduce to it. Along the steepest characteristic of a
Burgers solution the negative slope solves `w' = w ^ 2` (`Burgers.Blowup`, the next level), the
moment of a solution of `u_t - Δu = u²` against the first Dirichlet eigenfunction grows at least
like `η' = η² - λ η` (`Heat.Blowup`), and the velocity gradient at the origin of the explicit
solution of the vortex stretching model is twice a solution of `w' = w ^ 2` (`Stretching.Blowup`).

## How it works

The ODE theory is LeanPDE's: the solution `NonlinearHeat.odeSolution p u₀` and the blowup time
`NonlinearHeat.odeBlowUpTime p u₀` sit next to the spatially constant solution
`NonlinearHeat.constantBlowUp` of `u_t = Δu + u ^ p`, the same function of time. A solution stays
above `u₀`: whenever it equals `u₀`, its derivative `u₀ ^ p` is positive. Then `u ^ (1 - p)` has
right derivative `1 - p`, so it is the affine function `u₀ ^ (1 - p) - (p - 1) t`. This function
stays positive on `[0, T']` because `u` does, which is `T' < T`, and solving for `u` gives the
formula (`NonlinearHeat.lt_odeBlowUpTime_and_eqOn`).

## Main results

* `PowerODE.blowup`: existence, the derivative, norm blowup at `odeBlowUpTime p u₀`, and that every
  solution on `[0, T']` has `T' < odeBlowUpTime p u₀` and equals `odeSolution p u₀` there.
* `PowerODE.blowupTime_five_quarters_two`: for `p = 5 / 4` and `u₀ = 2` the blowup time
  `4 / 2 ^ (1 / 4)` lies in `(3.3635, 3.3636)`, enclosed by FloatLib's `interval`.
-/

@[expose] public noncomputable section

open Set
open PDE.Solution.Singularity.FiniteTime PDE.Solution.Singularity.FiniteTime.NonlinearHeat

namespace PowerODE

variable {p u₀ : ℝ}

/-- **Blowup of `u' = u ^ p`.** For `p > 1` and `u₀ > 0` the blowup time is positive, the
solution starts at `u₀`, solves `u' = u ^ p` before the blowup time and blows up in norm there,
and every solution on a closed interval `[0, T]`, continuous with right derivatives on `[0, T)`,
has `T` before the blowup time and equals the explicit solution on `[0, T]`. -/
theorem blowup (hp : 1 < p) (hu₀ : 0 < u₀) :
    0 < odeBlowUpTime p u₀ ∧ odeSolution p u₀ 0 = u₀ ∧
      (∀ t < odeBlowUpTime p u₀, HasDerivAt (odeSolution p u₀) (odeSolution p u₀ t ^ p) t) ∧
      NormBlowsUpAt (odeSolution p u₀) (odeBlowUpTime p u₀) ∧
      ∀ ⦃T : ℝ⦄ ⦃u : ℝ → ℝ⦄, 0 ≤ T → u 0 = u₀ → ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ p) (Ici t) t) →
        T < odeBlowUpTime p u₀ ∧ EqOn u (odeSolution p u₀) (Icc 0 T) :=
  ⟨odeBlowUpTime_pos hp hu₀, odeSolution_zero hp hu₀, fun _ ht ↦ hasDerivAt_odeSolution hp ht,
    normBlowsUpAt_odeSolution hp,
    fun _ _ hT h0 hc hd ↦ lt_odeBlowUpTime_and_eqOn hp hu₀ hT h0 hc hd⟩

/-- For `p = 5 / 4` and `u₀ = 2` the blowup time `4 / 2 ^ (1 / 4)` lies in `(3.3635, 3.3636)`. -/
theorem blowupTime_five_quarters_two :
    3.3635 < odeBlowUpTime (5 / 4) 2 ∧ odeBlowUpTime (5 / 4) 2 < 3.3636 := by
  unfold odeBlowUpTime
  constructor <;> interval

end PowerODE
