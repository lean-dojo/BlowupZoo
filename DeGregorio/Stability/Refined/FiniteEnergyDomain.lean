/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntervalMultiplier
public import DeGregorio.Stability.Refined.DerivativeEstimate
public import DeGregorio.Stability.Refined.EnergyDomain
public import DeGregorio.Stability.Refined.InteractionDomain

/-!
# Refined derivative domains from finite energy

The domain construction here is shared by initialization and evolution. Energy
and Hilbert estimates give seventeen fields; the raw velocity pairing and its two
fluxes are hypotheses, proved by different endpoint arguments in the two cases.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

namespace DeGregorio.LinearStability.Refined

/-- Finite weighted energies give the nonlocal, comparison, and damping domains.
The raw velocity pairing and its endpoint fluxes are hypotheses; zero germs and
weighted coefficient traces are two sufficient conditions for these three fields. -/
theorem derivativeDomain_of_weighted_energy
    {L CD CKX : ℝ} {f u omega omegaX A AX B D2 phi K KX : ℝ → ℝ}
    {kf kw : ℝ≥0}
    (hL : 0 < L) (hf : LipschitzWith kf f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hfneg : ∀ x ∈ Ioo 0 L, f x < 0)
    (homega : LipschitzWith kw omega) (hc : HasCompactSupport omega)
    (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hd0 : deriv omega 0 = 0)
    (hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (homegaX : Measurable omegaX)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : Measurable A) (hAX : Measurable AX) (hB : Measurable B)
    (hD : Measurable D2) (hphim : Measurable phi) (hKm : Measurable KX)
    (hK : Continuous K)
    (hDbound : ∀ x ∈ Ioo 0 L, |D2 x| ≤ CD)
    (hKbound : ∀ x ∈ Ioo 0 L, |KX x| ≤ CKX)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hcompare : ∀ x ∈ Ioo 0 L,
      |B x - K x| ≤ (1 / 10 : ℝ) * √(phi x) * √(derivativeEnergyWeight L f x))
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < boundaryWeight L A AX phi x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(boundaryWeight L A AX phi x))
      2 (volume.restrict (Ioo 0 L)))
    (hraw : IntegrableOn
      (fun x ↦ transportProfile (-u L / L) u x * A x * omegaX x) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ transportProfile (-u L / L) u x * A x * omega x)
      (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun x ↦ transportProfile (-u L / L) u x * A x * omega x)
      (𝓝[<] L) (𝓝 0))
    (hE0 : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L))
    (hE1 : IntegrableOn
      (fun x ↦ omegaX x ^ 2 * derivativeEnergyWeight L f x) (Ioo 0 L)) :
    DerivativeDomain L u omega omegaX A AX B D2 phi (derivativeEnergyWeight L f) K KX := by
  have hom : Measurable omega := homega.continuous.measurable
  have hpsi : ∀ x ∈ Ioo 0 L, 0 < derivativeEnergyWeight L f x :=
    fun x hx ↦ derivativeEnergyWeight_pos hx (hfneg x hx)
  have hphiAE : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hphi x hx
  have hpsiAE : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ derivativeEnergyWeight L f x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hpsi x hx).le
  have hW0 := hW.mono fun _ hx ↦ hx.le
  have hpsim := measurable_derivativeEnergyWeight (L := L) hf.continuous.measurable
  have hω0 := memLp_mul_sqrt_of_integrable_weighted_sq_ae hom.aestronglyMeasurable
    hphim.aestronglyMeasurable hphiAE hE0
  have hω1 := memLp_mul_sqrt_of_integrable_weighted_sq_ae homegaX.aestronglyMeasurable
    hpsim.aestronglyMeasurable hpsiAE hE1
  have hquot := memLp_div_id_of_derivativeEnergy hf hf0 hfL hfneg
    homegaX.aestronglyMeasurable hE1
  have hX2 : MemLp omegaX 2 (volume.restrict (Ioo 0 L)) := by
    have hi := memLp_mul_of_continuousOn_tendsto hquot measurable_id.aestronglyMeasurable
      continuousOn_id (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    apply hi.ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_div_cancel₀ _ hx.1.ne'
  have hω2 := (homega.continuous.memLp_of_hasCompactSupport hc
    (μ := volume) (p := 2)).restrict (Ioo 0 L)
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  refine {
    omega_deriv := hderiv
    energy_zero := hω0
    energy_one := hω1
    derivative_quotient := hquot
    profile_product := memLp_profile_product_of_energy hA homega hc hodd hphiAE hW0 hE0
    boundary_weight := memLp_boundaryWeight_of_energy hA hAX hphim
      hom.aestronglyMeasurable hphiAE hW0 hE0
    damping := ?_
    comparison_derivative := ?_
    comparison_pairing := ?_
    comparison_error := ?_
    comparison_left := ?_
    comparison_right := ?_
    left_pairing := integrable_left_pairing_of_energy hL hAX homega hc hodd hzeroL
      hregular hd0 hu hu0 hphiAE hW0 hE0
    right_pairing := integrable_right_pairing_of_energy hL hAX homega hc hodd hzeroL
      hregular hd0 hu hu0 hphiAE hW0 hE0
    left_density := integrable_left_density_of_energy hAX hom.aestronglyMeasurable hphiAE hW0 hE0
    right_density := memLp_right_density_of_energy hAX hom.aestronglyMeasurable hphiAE hW0 hE0
    velocity_derivative := integrable_velocity_derivative_of_energy hL hA hAX hphim
      homega hc hodd hzeroL hregular hd0 hu hu0 hphiAE hW hn hE0
    velocity_raw := hraw
    velocity_left := hleft
    velocity_right := hright }
  · have hb : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖D2 x‖ ≤ CD :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hDbound x hx
    simpa only [IntegrableOn, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using
      hE1.bdd_mul hD.aestronglyMeasurable hb
  · have hb : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖KX x‖ ≤ CKX :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hKbound x hx
    exact hω2.integrable_sq.bdd_mul hKm.aestronglyMeasurable hb
  · apply (hω2.integrable_mul hX2).mul_bdd hK.measurable.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hCK x ⟨hx.1.le, hx.2.le⟩
  · exact integrable_cross_of_weighted_bound hom.aestronglyMeasurable
      homegaX.aestronglyMeasurable (hB.sub hK.measurable).aestronglyMeasurable
      hω0 hω1 ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hcompare x hx)
  · have hcω := homega.continuous
    have hcont : Continuous (fun x ↦ K x * omega x ^ 2) := by fun_prop
    simpa only [hodd.map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  · have hcω := homega.continuous
    have hcont : Continuous (fun x ↦ K x * omega x ^ 2) := by fun_prop
    simpa only [hzeroL, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((hcont.tendsto L).mono_left (nhdsWithin_le_nhds (s := Iio L)))

end DeGregorio.LinearStability.Refined
