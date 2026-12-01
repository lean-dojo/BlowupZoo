/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Core.Numerics.CertifiedBounds
public import CAS.IntegrationTactic

/-!
# The pulse energy debt

On the pulse the squared field `XE²` carries the factor `e^{-2ξ}` over `ξ ∈ [0, 13]`, and the
constant part of the scaled energy in equation (A.19) of Appendix A.3 is the negative term
`(1 - e^{-26}) / 4`. The integral is evaluated exactly as `pulseEnergyDebt`, which lies within
`1.3 · 10⁻¹²` of `1/4`. The pulse amplitude estimates of Appendix A.5 subtract this debt.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the constant term `(1 - e⁻²⁶)/4` of (A.19).
-/

public section

noncomputable section

open MeasureTheory

namespace NavierStokes.RadialSchedule

/-- The exact negative part of the scaled pulse energy in equation (A.19). -/
theorem pulse_negative_energy_integral :
    (∫ z in (0 : ℝ)..13, (1 / 2 : ℝ) * Real.exp (-2 * z)) =
      (1 - Real.exp (-26)) / 4 := by
  cas

/-- The constant energy debt `(1 - e^{-26}) / 4` of the pulse. -/
@[expose] def pulseEnergyDebt : ℝ := (1 - Real.exp (-26)) / 4

/-- The exact debt lies less than `1.3 · 10⁻¹²` below `1/4`. -/
theorem pulse_energy_debt_bounds_tight :
    (2499999999987 / 10000000000000 : ℝ) < pulseEnergyDebt ∧ pulseEnergyDebt < 1 / 4 := by
  refine ⟨Core.CertifiedBounds.pulse_energy_debt_lower, ?_⟩
  unfold pulseEnergyDebt
  linarith only [Real.exp_pos (-26 : ℝ)]

end NavierStokes.RadialSchedule
