/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Restrict
public import NavierStokes.Unforced.Uniqueness.LocalEnergy
public import NavierStokes.Unforced.Uniqueness.PressureReplace
public import NavierStokes.Unforced.Uniqueness.DifferenceEstimate
import PDE.Analysis.ODE.DifferentialInequalities

/-!
# Uniqueness of smooth solutions of bounded energy on `ℝ³`

Two smooth solutions on `[0, T]` with viscosity one and bounded energy that start from the same data
coincide, if one of them is bounded with bounded gradient. The main result is
`Breakdown.eq_of_isSolutionOn`: for solutions `(u, p)` and `(v, q)` with `EnergyBoundedOn T u`,
`EnergyBoundedOn T v`, `GradientBoundedOn T u` and `u 0 = v 0`, `u t = v t` for all `t` in `[0, T]`.
The proof is a Gronwall argument for the energy in a ball whose radius tends to infinity.
`Breakdown.agree_of_mildRegular` uses it.

## Motivation

The breakdown argument produces one solution that follows the profile. To conclude that no global
smooth solution of bounded energy starts from the same data, any such solution must coincide with
it. This module proves the uniqueness. It is step 3 of the chain from a profile to the breakdown
on `ℝ³` (question `unforced`).

## The idea

Let `u` and `v` be smooth solutions on `[0, T]` with viscosity one, both of bounded energy, with
`u` and `∇u` bounded, and `u(0) = v(0)`. Put `w = v - u` and `E_r(t) = ½ ∫ χ⁴ |w(t)|²` with the
radial cutoff `χ` at radius `r`. The local energy identity gives the derivative of `E_r`, and the
pressure term is rewritten as pairings with second derivatives of a Newtonian potential. All
terms together are at most `2 B E_r + K (1 + B)(A² + A⁶) / r`, where `B` bounds `u` and `∇u` and
`A` the energy. Since `E_r(0) = 0`, the inequality of Gronwall bounds `E_r(t)` by a constant
times `1/r`. The cutoff energy is monotone in `r`, so letting `r` tend to infinity gives
`w(t) = 0`.

## Main results

* **all** `Breakdown.eq_of_isSolutionOn`: let `(u, p)` and `(v, q)` be smooth solutions of the
  equations with viscosity one on `[0, T]`, both with `∫ |·|² dx` bounded on `[0, T]`, and let
  `u` and its first derivative be bounded on `[0, T] × ℝ³`. If `u(0) = v(0)`, then
  `u(t) = v(t)` for all `t` in `[0, T]`.

## Relations

Uses `Breakdown.hasDerivAt_cutoffEnergy` of `NavierStokes.Unforced.Uniqueness.LocalEnergy`,
`Breakdown.integral_pressure_difference` of `NavierStokes.Unforced.Uniqueness.PressureReplace`
and `Breakdown.differenceRHS_le` of `NavierStokes.Unforced.Uniqueness.DifferenceEstimate`. Used
by `Breakdown.agree_of_mildRegular` in `NavierStokes.Unforced.Uniqueness.Blowup`.

## What stays open

Nothing: the theorem is proved as stated. It asks for a bounded gradient of one of the two
solutions only; in the breakdown argument that solution is the one built from the mild
solution.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown

/-- Two smooth solutions of bounded energy with the same data agree if one has bounded gradient. If
`(u, p)` and `(v, q)` are solutions on `[0, T]` with viscosity one, both with `∫ |·|² dx` bounded on
`[0, T]`, `u` and `∇u` are bounded on `[0, T] × ℝ³`, and `u(0) = v(0)`, then `u(t) = v(t)` for all
`t` in `[0, T]`. The proof gets the derivative of `cutoffEnergy r (v - u)` from
`Breakdown.hasDerivAt_cutoffEnergy` and `Breakdown.integral_pressure_difference`, bounds it with
`Breakdown.differenceRHS_le`, concludes `cutoffEnergy r (v t - u t) ≤ M / r` by the Gronwall
inequality `PDE.Analysis.le_of_hasDerivAt_le_mul_add`, and lets `r → ∞`. -/
theorem eq_of_isSolutionOn {T : ℝ} {u v : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hu : IsSolutionOn T u p) (hv : IsSolutionOn T v q) (hEu : EnergyBoundedOn T u)
    (hEv : EnergyBoundedOn T v) (hB : GradientBoundedOn T u) (h0 : u 0 = v 0) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | htpos
  · rw [← h]; exact h0
  obtain ⟨Au, hAu⟩ := id hEu
  obtain ⟨Av, hAv⟩ := id hEv
  obtain ⟨B, hBd⟩ := id hB
  obtain ⟨K, hK⟩ := differenceRHS_le
  have hT : 0 ≤ T := ht.1.trans ht.2
  set A := Real.sqrt (2 * |Au| + 2 * |Av|) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = 2 * |Au| + 2 * |Av| := Real.sq_sqrt (by positivity)
  have hdata : ∀ τ ∈ Ioo 0 T, IsDifferenceData A B B (u τ) (v τ - u τ) := by
    intro τ hτ
    have hτ' := Ioo_subset_Icc_self hτ
    have hus := hu.contDiff_velocity hτ'
    have hvs := hv.contDiff_velocity hτ'
    refine ⟨⟨hvs.sub hus, ?_, hA0, ?_⟩, hus, hu.incompressible τ hτ',
      fun x => (hBd τ hτ' x).1, fun x => (hBd τ hτ' x).2⟩
    · intro x
      have hf : fderiv ℝ (v τ - u τ) x = fderiv ℝ (v τ) x - fderiv ℝ (u τ) x :=
        fderiv_sub (hvs.differentiable (by simp) x) (hus.differentiable (by simp) x)
      have e1 := hv.incompressible τ hτ' x
      have e2 := hu.incompressible τ hτ' x
      unfold divergenceAt at e1 e2 ⊢
      rw [hf]
      simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, e1, e2,
        sub_zero]
    · rw [hA2]
      simpa only [Pi.sub_apply] using
        lintegral_norm_sub_sq_le hus.continuous (hAu τ hτ') (hAv τ hτ')
  set M := exp (|2 * B| * T) * exp (|2 * B| * T) * T * |K * (1 + B) * (A ^ 2 + A ^ 6)| with hM
  have hbound : ∀ r : ℝ, 1 ≤ r → cutoffEnergy r (v t - u t) ≤ M / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    have hderiv : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => cutoffEnergy r (v τ - u τ))
        (differenceRHS r (u τ) (v τ - u τ)) τ := by
      intro τ hτ
      convert hasDerivAt_cutoffEnergy hu hv hr0 hτ using 1
      rw [integral_pressure_difference hu hv hEu hEv hr0 hτ]
      simp only [differenceRHS, Pi.sub_apply, add_sub_cancel]
    have hy0 : cutoffEnergy r (v 0 - u 0) = 0 := by
      simp [cutoffEnergy, h0]
    have key := le_of_hasDerivAt_le_mul_add (L := 2 * B) (c := K * (1 + B) * (A ^ 2 + A ^ 6) / r)
      hT (Breakdown.Internal.CutoffEnergy.continuousOn_cutoffEnergy_sub hu hv hr0) hderiv
      (fun τ hτ => hK A B B (u τ) (v τ - u τ) (hdata τ hτ) r hr) hy0 t ht
    rw [abs_div, abs_of_pos hr0] at key
    rw [hM, mul_div_assoc]
    simpa only [mul_div_assoc] using key
  have hw : ContDiff ℝ ∞ (v t - u t) := (hv.contDiff_velocity ht).sub (hu.contDiff_velocity ht)
  have hwc : Continuous (fun x => ‖(v t - u t) x‖ ^ 2) := hw.continuous.norm.pow 2
  funext x₀
  set R := max 1 ‖x₀‖ with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun x => cutoffPow r x * ‖(v t - u t) x‖ ^ 2) :=
    fun r hr => Internal.CutoffEnergy.integrable_cutoffPow_mul hr hwc
  have hFR : ∀ r : ℝ, R ≤ r →
      (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤ 2 * M / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hR0 hr
    have h1 : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤
        ∫ x, cutoffPow r x * ‖(v t - u t) x‖ ^ 2 :=
      integral_mono (hint R hR0) (hint r hr0)
        (fun x => mul_le_mul_of_nonneg_right (cutoffPow_mono hR0 hr x) (by positivity))
    have h2 := hbound r (hR1.trans hr)
    unfold cutoffEnergy at h2
    rw [mul_div_assoc]
    linarith
  have htend : Tendsto (fun r : ℝ => 2 * M / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop R).mono hFR)
  have hnn : ∀ x, 0 ≤ cutoffPow R x * ‖(v t - u t) x‖ ^ 2 := fun x =>
    mul_nonneg (pow_nonneg (radialCutoff_nonneg R x) 4) (by positivity)
  have hzero : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) = 0 :=
    le_antisymm hle (integral_nonneg hnn)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => hnn x) (hint R hR0)).1 hzero
  have hcont : Continuous (fun x => cutoffPow R x * ‖(v t - u t) x‖ ^ 2) :=
    (Breakdown.contDiff_cutoffPow hR0).continuous.mul hwc
  have hfun := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae
  have hx := congrFun hfun x₀
  have hone : cutoffPow R x₀ = 1 := by
    simp [cutoffPow, radialCutoff_eq_one hR0 (le_max_right 1 ‖x₀‖)]
  rw [hone, one_mul, Pi.zero_apply] at hx
  have hw0 : (v t - u t) x₀ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx)
  rw [Pi.sub_apply, sub_eq_zero] at hw0
  exact hw0.symm

end Breakdown
