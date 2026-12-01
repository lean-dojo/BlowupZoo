/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.OverTiltProfile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.ReducedSystem.Dressed.OverTiltFlow
public import BoussinesqBlowup.ReducedSystem.Prufer

/-!
# The parking time of the undressed run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `flat_parking_exists_beta_aux`: Bounds on the over-tilt target in the window when `Cv * (tan ψ₀ /
  ψ₀) = 1` and `C ≥ Cv`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace ReducedSystem

/-- Bounds on the over-tilt target in the window when `Cv * (tan ψ₀ / ψ₀) = 1` and `C ≥ Cv`. For
`u ∈ [0, D]` it lies between `1` and `C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27)`, and on the middle
stretch `[u0, D - u0]`, where both blends are switched off, it equals the bare hump
`1 + σv * u * (1 - u / D) ^ 2`. -/
theorem flat_parking_exists_beta_aux {ψ₀ σv D u C Cv : ℝ} (hτ : Cv * (tan ψ₀ / ψ₀) = 1)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) (hC : Cv ≤ C) :
    1 ≤ flatBeta ψ₀ σv D u C ∧ flatBeta ψ₀ σv D u C ≤ C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) ∧
    (u0 ≤ u → u ≤ D - u0 → flatBeta ψ₀ σv D u C = 1 + σv * u * (1 - u / D) ^ 2) := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ hD hu0 huD
  have hh0 : 0 ≤ bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) :=
    mul_nonneg hb0 (by linarith)
  have hh1 : bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ 4 * σv * D / 27 :=
    (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
  have hCτ : 1 ≤ C * (tan ψ₀ / ψ₀) := by nlinarith
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have e : flatBeta ψ₀ σv D u C = C * (tan ψ₀ / ψ₀) * (1 - flatStep (u / u0))
      + (1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0) := by
    unfold flatBeta flatHump; ring
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, ?_⟩
  intro hu1 hu2
  have hH₁ : flatStep (u / u0) = 1 := flatStep_of_one_le _ ((one_le_div hu0pos).mpr hu1)
  have hH₂ : flatStep ((u - D + u0) / u0) = 0 :=
    flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hu0pos.le)
  rw [e, hH₁, hH₂]
  unfold bProfile; ring

end ReducedSystem
end BoussinesqBlowup
