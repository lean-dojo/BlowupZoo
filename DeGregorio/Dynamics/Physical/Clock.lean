/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.DynamicRescaling
public import PDE.Fluid.DeGregorio.DynamicRescaling.Scales
public import PDE.Analysis.Evolution.ODE.ReciprocalClock
public import PDE.Analysis.Evolution.Core.FiniteTimeBlowup
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The physical clock of a rescaled De Gregorio trajectory

In the rescaled coordinates, `Cω` is the vorticity multiplier and also the physical
clock rate. A uniformly negative logarithmic rate makes `Cω` decay; its reciprocal
is the growing physical amplitude. The general reciprocal-clock estimates show that
the clock covers exactly the interval before a positive finite lifetime, which is at most
`Cω(0) / γ` for a rate at most `-γ` (`lifetime_le`). For the scales `ofRates cl cw` of two
continuous rates with `-γ' ≤ cw ≤ -γ < 0`, the lifetime lies in `[1/γ', 1/γ]`
(`lifetime_ofRates_le`, `inv_le_lifetime_ofRates`).

The rescaled solution, its normalization, and its rate bounds are hypotheses here.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.1, the clock `t(τ)` of (3.3) and the bound `t(∞) ≤ C⁻¹` when `c_ω ≤ -C < 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open PDE.Analysis.Evolution PDE.Analysis.Evolution.ODE

namespace DeGregorio.DynamicRescalingData

/-- Total physical time accumulated by the forward rescaled trajectory. -/
def lifetime (data : DynamicRescalingData) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), data.vorticityScale τ

variable {data : DynamicRescalingData}

/-- The clock ODE and its initial value identify physical time with the integral
of the vorticity multiplier. Only forward-time scale laws are required. -/
private theorem physicalTime_eq_integral
    (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
    (hinitial : data.physicalTime 0 = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    data.physicalTime τ = ∫ s in (0 : ℝ)..τ, data.vorticityScale s := by
  have hcont : ContinuousOn data.vorticityScale (Icc 0 τ) := by
    intro s hs
    exact (hlaws s hs.1).vorticityScale_hasDerivAt.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable data.vorticityScale volume 0 τ :=
    hcont.intervalIntegrable_of_Icc hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (hlaws s ((uIcc_of_le hτ ▸ hs).1)).physicalTime_hasDerivAt) hint
  simpa only [hinitial, sub_zero] using hftc.symm

variable {γ : ℝ}
  (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
  (hpositive : ∀ τ ∈ Ici (0 : ℝ), 0 < data.vorticityScale τ)
  (hrate : ∀ τ ∈ Ici (0 : ℝ), data.vorticityRate τ ≤ -γ)

include hlaws hpositive

private theorem inverseScale_hasDerivAt {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ (data.vorticityScale s)⁻¹)
      (-data.vorticityRate τ * (data.vorticityScale τ)⁻¹) τ :=
  (hlaws τ hτ).inv_vorticityScale_hasDerivAt (hpositive τ hτ).ne'

include hrate in
/-- Negative logarithmic rate makes the physical clock rate integrable. -/
private theorem vorticityScale_integrableOn (hγ : 0 < γ) :
    IntegrableOn data.vorticityScale (Ioi (0 : ℝ)) := by
  simpa only [inv_inv] using integrableOn_reciprocal_amplitude
    (fun s ↦ (data.vorticityScale s)⁻¹) data.vorticityRate γ
    (inv_pos.mpr (hpositive 0 (by simp)))
    (fun s hs ↦ inverseScale_hasDerivAt hlaws hpositive hs) hrate hγ

include hrate in
/-- The limiting physical time is strictly positive. It is finite because the
clock rate is integrable. -/
theorem lifetime_pos (hγ : 0 < γ) : 0 < data.lifetime := by
  simpa only [lifetime, inv_inv] using reciprocal_amplitude_tail_pos
    (fun s ↦ (data.vorticityScale s)⁻¹) data.vorticityRate γ
    (inv_pos.mpr (hpositive 0 (by simp)))
    (fun s hs ↦ inverseScale_hasDerivAt hlaws hpositive hs) hrate hγ (t := 0) le_rfl

/-- The physical clock is strictly increasing on the forward rescaled-time domain. -/
theorem physicalTime_strictMonoOn : StrictMonoOn data.physicalTime (Ici (0 : ℝ)) := by
  exact strictMonoOn_physicalTime_of_hasDerivAt_pos data.physicalTime data.vorticityScale
    (Ici 0) (convex_Ici 0) (fun τ hτ ↦ (hlaws τ hτ).physicalTime_hasDerivAt)
    (fun τ hτ ↦ hpositive τ (interior_subset hτ))

include hrate in
/-- Every time before the lifetime is reached at a finite rescaled time.
This range statement is needed to transfer a full limit, not just a subsequential one. -/
theorem physicalTime_image (hγ : 0 < γ) (hinitial : data.physicalTime 0 = 0) :
    data.physicalTime '' Ici (0 : ℝ) = Ico 0 data.lifetime := by
  have heq : EqOn data.physicalTime
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, data.vorticityScale s) (Ici 0) :=
    fun _ hτ ↦ physicalTime_eq_integral hlaws hinitial hτ
  rw [heq.image_eq]
  simpa only [lifetime, inv_inv] using image_reciprocal_clock_Ici
    (fun s ↦ (data.vorticityScale s)⁻¹) data.vorticityRate γ
    (inv_pos.mpr (hpositive 0 (by simp)))
    (fun s hs ↦ inverseScale_hasDerivAt hlaws hpositive hs) hrate hγ

include hrate in
/-- Positive rescaled times cover the open physical lifespan. Keeping the
initial point separate lets the PDE use ordinary derivatives only after time zero. -/
theorem physicalTime_image_Ioi (hγ : 0 < γ) (hinitial : data.physicalTime 0 = 0) :
    data.physicalTime '' Ioi (0 : ℝ) = Ioo 0 data.lifetime := by
  have hmono := physicalTime_strictMonoOn hlaws hpositive
  have himage := physicalTime_image hlaws hpositive hrate hγ hinitial
  ext t
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have ht : data.physicalTime τ ∈ Ico 0 data.lifetime := by
      rw [← himage]
      exact ⟨τ, hτ.le, rfl⟩
    refine ⟨?_, ht.2⟩
    simpa only [hinitial] using hmono (show 0 ∈ Ici (0 : ℝ) by simp) hτ.le hτ
  · intro ht
    obtain ⟨τ, hτ, htime⟩ := himage.symm ▸ (show t ∈ Ico 0 data.lifetime from
      ⟨ht.1.le, ht.2⟩)
    refine ⟨τ, lt_of_le_of_ne hτ ?_, htime⟩
    intro hzero
    have : t = 0 := by simpa only [← hzero, hinitial] using htime.symm
    exact ht.1.ne' this

include hrate in
/-- The physical clock tends to its lifetime from below. -/
theorem physicalTime_tendsto (hγ : 0 < γ) (hinitial : data.physicalTime 0 = 0) :
    Tendsto data.physicalTime atTop (𝓝[<] data.lifetime) := by
  have hlimit := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (vorticityScale_integrableOn hlaws hpositive hrate hγ) tendsto_id
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply hlimit.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (physicalTime_eq_integral hlaws hinitial hτ).symm
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hmem : data.physicalTime τ ∈ data.physicalTime '' Ici (0 : ℝ) := ⟨τ, hτ, rfl⟩
    rw [physicalTime_image hlaws hpositive hrate hγ hinitial] at hmem
    exact hmem.2

include hrate in
/-- Negative logarithmic rate makes the physical amplitude grow without bound. -/
theorem inverseScale_tendsto_atTop (hγ : 0 < γ) :
    Tendsto (fun τ ↦ (data.vorticityScale τ)⁻¹) atTop atTop :=
  amplitude_scale_tendsto_atTop (fun τ ↦ (data.vorticityScale τ)⁻¹)
    data.vorticityRate γ (inv_pos.mpr (hpositive 0 (by simp)))
    (fun τ hτ ↦ inverseScale_hasDerivAt hlaws hpositive hτ) hrate hγ

include hrate in
/-- The vorticity multiplier tends to zero as the physical amplitude grows. -/
theorem vorticityScale_tendsto_zero (hγ : 0 < γ) :
    Tendsto data.vorticityScale atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp
    (inverseScale_tendsto_atTop hlaws hpositive hrate hγ)

include hrate in
/-- **The lifetime from the rate.** A logarithmic rate at most `-γ < 0` bounds the physical
lifetime by `Cω(0) / γ`; for `Cω(0) = 1` this is the bound `t(∞) ≤ C⁻¹` of Section 3.1 of Chen,
Hou and Huang. Proof: LeanPDE's `reciprocal_amplitude_tail_le` at time `0`, for the amplitude
`1 / Cω`. -/
theorem lifetime_le (hγ : 0 < γ) : data.lifetime ≤ data.vorticityScale 0 / γ := by
  have h := reciprocal_amplitude_tail_le (fun τ ↦ (data.vorticityScale τ)⁻¹) data.vorticityRate γ
    (inv_pos.mpr (hpositive 0 (by simp))) (fun τ hτ ↦ inverseScale_hasDerivAt hlaws hpositive hτ)
    hrate hγ le_rfl
  simpa only [inv_inv, mul_zero, Real.exp_zero, mul_one, lifetime] using h

omit hlaws hpositive

/-! ### The lifetime of the scales of two continuous rates -/

/-- A continuous rate `c` with `c ≤ a` at every forward time has `∫₀^τ c ≤ a τ` for `τ ≥ 0`. -/
private theorem integral_le_mul {c : ℝ → ℝ} {a τ : ℝ} (hc : Continuous c) (hτ : 0 ≤ τ)
    (h : ∀ s, 0 ≤ s → c s ≤ a) : ∫ s in (0 : ℝ)..τ, c s ≤ a * τ := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hτ (hc.intervalIntegrable 0 τ)
    intervalIntegrable_const fun s hs ↦ h s hs.1
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono.trans_eq (mul_comm τ a)

/-- A continuous rate `c` with `a ≤ c` at every forward time has `a τ ≤ ∫₀^τ c` for `τ ≥ 0`. -/
private theorem mul_le_integral {c : ℝ → ℝ} {a τ : ℝ} (hc : Continuous c) (hτ : 0 ≤ τ)
    (h : ∀ s, 0 ≤ s → a ≤ c s) : a * τ ≤ ∫ s in (0 : ℝ)..τ, c s := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hτ intervalIntegrable_const
    (hc.intervalIntegrable 0 τ) fun s hs ↦ h s hs.1
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact (mul_comm a τ).trans_le hmono

/-- **The lifetime of `ofRates cl cw` from the rate.** For continuous rates `cl` and `cw` with
`cw ≤ -γ < 0` at every forward time, the lifetime is at most `1/γ`: `lifetime_le`, with the initial
scale `1`. This is the bound `t(∞) ≤ C⁻¹` of Section 3.1 of Chen, Hou and Huang. -/
theorem lifetime_ofRates_le {cl cw : ℝ → ℝ} {γ : ℝ} (hcl : Continuous cl) (hcw : Continuous cw)
    (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ) : (ofRates cl cw).lifetime ≤ 1 / γ := by
  simpa only [vorticityScale_ofRates_zero] using
    lifetime_le (fun τ _ ↦ satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ)
      (fun τ _ ↦ vorticityScale_ofRates_pos cl cw τ) hrate hγ

/-- The lifetime of `ofRates cl cw` is at least `1/γ'` when the vorticity rate `cw` is
continuous, at most `-γ < 0` and at least `-γ'` at every forward time, with `γ' > 0`: the clock
rate `exp (∫₀^τ cw)` is at least `exp (-γ' τ)`, and the upper rate makes it integrable. -/
theorem inv_le_lifetime_ofRates {cl cw : ℝ → ℝ} {γ γ' : ℝ} (hcw : Continuous cw) (hγ : 0 < γ)
    (hupper : ∀ τ, 0 ≤ τ → cw τ ≤ -γ) (hγ' : 0 < γ') (hlower : ∀ τ, 0 ≤ τ → -γ' ≤ cw τ) :
    1 / γ' ≤ (ofRates cl cw).lifetime := by
  have hcont : Continuous fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, cw s) :=
    Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hcw.intervalIntegrable a b) 0)
  have hint : IntegrableOn (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, cw s)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).mono' hcont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (integral_le_mul hcw (le_of_lt hτ) hupper)
  have hge : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (-γ' * τ) ≤ Real.exp (∫ s in (0 : ℝ)..τ, cw s) :=
    fun τ hτ ↦ Real.exp_le_exp.mpr (mul_le_integral hcw (le_of_lt hτ) hlower)
  calc 1 / γ' = ∫ τ in Ioi (0 : ℝ), Real.exp (-γ' * τ) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hγ'), mul_zero, Real.exp_zero, neg_div_neg_eq]
    _ ≤ ∫ τ in Ioi (0 : ℝ), Real.exp (∫ s in (0 : ℝ)..τ, cw s) :=
      integral_mono_ae (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ') 0) hint
        ((ae_restrict_mem measurableSet_Ioi).mono hge)
    _ = (ofRates cl cw).lifetime := rfl

end DeGregorio.DynamicRescalingData
