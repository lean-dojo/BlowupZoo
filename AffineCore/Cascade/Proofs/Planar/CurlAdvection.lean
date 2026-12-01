/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Planar

/-!
# Lemma 3.2 (iii): the curl of the advection term

For a divergence-free velocity `u` of class `C^2`, the curl of `(u · ∇) u` is `u · ∇ (curl u)`
(`CurlAdvectionStatement.proof`, from `BoussinesqBlowup.curl_advect`). This is the step from the
velocity equation to the vorticity equation.
-/

public section

noncomputable section

namespace AffineCore.Planar

open BoussinesqBlowup

/-- Lemma 3.2 (iii). If `u` is `C^2` and `div u = 0` everywhere, then
`curl ((u · ∇) u) = u · ∇ (curl u)` at every point. -/
theorem CurlAdvectionStatement.proof : CurlAdvectionStatement := by
  intro u hu hdiv x
  rw [show (fun y ↦ ∑ i : Fin 2, advect u (fun y' ↦ (u y') i) y • e i) =
      fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ advect u (fun z ↦ (u z) i) y) by
    funext y; ext j; fin_cases j <;> simp [e, Fin.sum_univ_two]]
  exact curl_advect u hu hdiv x

end AffineCore.Planar
