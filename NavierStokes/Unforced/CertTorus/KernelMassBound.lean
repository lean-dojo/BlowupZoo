/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.DecayStatements
public import PDE.Analysis.Topology.Limits

/-!
# The integral over `ℝ³` of `(|y - z| + √τ)⁻⁴` is at most `5/√τ`

The pointwise bound of the Leray kernel has a mass with an explicit constant: for `τ > 0` and every
`y`, `z ↦ (‖y - z‖ + √τ)⁻⁴` is integrable on `ℝ³` and its integral is at most `5/√τ`.
`Breakdown.FarField.kernelMassBound_holds` proves this proposition, `KernelMassBound`, in polar
coordinates: with `a = √τ`, the radial integral `∫₀^∞ r² (r + a)⁻⁴ dr` is `1/(3a)`, so the mass is
`4π/(3√τ)`. `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it as a hypothesis of
`Breakdown.FarField.innerSplitBound_of_mass` and `Breakdown.FarField.kernelConvDeriv_of_mass`.

## Motivation

The decay estimates replace the Leray kernel by its pointwise bound `(|x| + √τ)⁻⁴`. The mass
of this bound, with an explicit constant, is the first input: the proposition
`KernelMassBound`. It serves the decay of the far field in the proof that a weak profile
gives a profile, on the way from a cell system to the statement on the torus (question
`unforced`).

## The idea

The integrand is radial about `y`. In polar coordinates the integral is `4π` times
`∫₀^∞ r² (r + a)⁻⁴ dr` with `a = √τ`. The function
`-(r + a)⁻¹ + a (r + a)⁻² - (a²/3) (r + a)⁻³` is an antiderivative of the integrand and tends
to zero at infinity, so the radial integral is `1/(3a)`. The mass is `4π/(3√τ)`, and
`4π/3 ≤ 5`.

## Main results

* **general lemma** `Breakdown.FarField.kernelMassBound_holds`: the proposition `KernelMassBound`.
  For `τ > 0` and every `y`, `z ↦ (‖y - z‖ + √τ)⁻⁴` is integrable on `ℝ³` and its integral is
  at most `5/√τ`.

The module has 3 private lemmas: the antiderivative, its limit, and the radial integral.

## Relations

`Breakdown.FarField.KernelMassBound` is defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as a hypothesis of
`Breakdown.FarField.innerSplitBound_of_mass` and `Breakdown.FarField.kernelConvDeriv_of_mass`.

## What stays open

Nothing: the bound is a computation of an integral, proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.FarField.Internal

private theorem quarticRadial_antideriv_hasDerivAt {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t : ℝ => -(t + a)⁻¹ + a * ((t + a)⁻¹) ^ 2 - a ^ 2 / 3 * ((t + a)⁻¹) ^ 3)
      (r ^ 2 * ((r + a) ^ 4)⁻¹) r := by
  have hne : r + a ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t + a) 1 r := (hasDerivAt_id' r).add_const a
  have hu : HasDerivAt (fun t : ℝ => (t + a)⁻¹) (-(1 : ℝ) / (r + a) ^ 2) r := h1.inv hne
  have h := ((hu.neg).add ((hu.pow 2).const_mul a)).sub ((hu.pow 3).const_mul (a ^ 2 / 3))
  refine h.congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, inv_pow]
  push_cast
  field_simp
  ring

private theorem quarticRadial_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ 2 * ((r + a) ^ 4)⁻¹) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ((r + a) ^ 4)⁻¹ = (3 * a)⁻¹ := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun t : ℝ => -(t + a)⁻¹ + a * ((t + a)⁻¹) ^ 2 - a ^ 2 / 3 * ((t + a)⁻¹) ^ 3)
      (x ^ 2 * ((x + a) ^ 4)⁻¹) x := fun x hx => quarticRadial_antideriv_hasDerivAt ha hx
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ 2 * ((x + a) ^ 4)⁻¹ := by
    intro x hx
    have : 0 < x + a := by linarith [hx.out]
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp tendsto_cubic_inv_add_atTop_nhds_zero, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp tendsto_cubic_inv_add_atTop_nhds_zero]
  have : a ≠ 0 := ha.ne'
  field_simp
  ring

end Breakdown.FarField.Internal

namespace Breakdown.FarField

open Internal in
/-- The proposition `KernelMassBound`. For `τ > 0` and every `y`, `z ↦ (‖y - z‖ + √τ)⁻⁴` is
integrable on `ℝ³` and its integral is at most `5/√τ`. -/
theorem kernelMassBound_holds : KernelMassBound := by
  intro τ hτ y
  have ha : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  set a := Real.sqrt τ with ha_def
  obtain ⟨hint, hval⟩ := quarticRadial_integral ha
  have hfin : Module.finrank ℝ Space = 3 := by simp
  have hI : Integrable (fun x : Space => ((‖x‖ + a) ^ 4)⁻¹) := by
    rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => ((r + a) ^ 4)⁻¹), hfin]
    simpa only [smul_eq_mul] using hint
  have hV : volume.real (Metric.ball (0 : Space) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
  have hE : ∫ x : Space, ((‖x‖ + a) ^ 4)⁻¹ = 4 * π / (3 * a) := by
    rw [integral_fun_norm_addHaar volume (fun r : ℝ => ((r + a) ^ 4)⁻¹), hfin, hV]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [hval]
    field_simp
  refine ⟨?_, ?_⟩
  · exact hI.comp_sub_left y
  · rw [integral_sub_left_eq_self (fun x : Space => ((‖x‖ + a) ^ 4)⁻¹) volume y, hE]
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_lt_d2
    field_simp
    nlinarith

end Breakdown.FarField
