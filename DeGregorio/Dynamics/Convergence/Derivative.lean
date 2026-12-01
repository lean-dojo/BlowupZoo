/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Similarity.Trajectory
public import PDE.Spaces.Sobolev.GraphSpace.RealLine.WeightedWeakLimit
public import PDE.Analysis.MeasureTheory.Lp.WeightedWeakLimit

/-!
# The weighted `H¹` bound of the limiting profile

Chen, Hou and Huang show that the limiting perturbation `ω_∞ = Ω - ω̄` satisfies
`ω_∞ ∈ L²(φ)` and `ω_∞,x ∈ L²(ψ)` (Section 3.3 of their paper, applied for `a = 1` at the end of
Section 4.4.1). We prove this bound in a quantitative form, for every stationary limit `Ω` of the
constructed solution and the reference `f₀`:

  `E(Ω - f₀)² = ∫₀¹⁰ (Ω - f₀)² φ + (1/50) ∫₀¹⁰ ((Ω - f₀)')² ψ ≤ E_*²`,

with both densities integrable. The `L²(φ)` part converges strongly, by the time-derivative
estimate; the derivative part passes to the limit by weak lower semicontinuity on compact
subintervals of `(0, 10)`, where `ψ` is bounded.

The statement concerns the perturbation `Ω - f₀`, not `Ω`: the reference has a nonzero slope at
the origin and is in neither `L²(φ)` nor, with its derivative, `L²(ψ)`.

## Main results

* `LocalInitialization.profile_energy`: `E(Ω - f₀)² ≤ E_*²` for every stationary limit `Ω` of the
  constructed solution, with both energy densities integrable.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3 and the end of Section 4.4.1.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology Sobolev

namespace DeGregorio.Dynamics

open DynamicRescalingData Profiles Stability Certificates EvolvedSpatial
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- On `(0, 10)` the derivative of `U - f₀` is almost everywhere the weak derivative
coordinate of `U` minus the classical derivative of `f₀`. -/
theorem ae_deriv_realLineRepresentative_sub (U : W^{1,2}(ℝ^1)) :
    ∀ᵐ x ∂ν, deriv (fun y ↦ realLineRepresentative U y - f₀ y) x =
      realLineCoordinateCLM (singleDerivIndex 1 0) U x - deriv f₀ x := by
  have hloc := locallyIntegrableOn_univ.mp
    (hasWeakTimeDerivativeOn_realLineCoordinates U).locallyIntegrable_g
  have hd : ∀ᵐ x ∂volume, HasDerivAt (realLineRepresentative U)
      (realLineCoordinateCLM (singleDerivIndex 1 0) U x) x :=
    SobolevSpace.Slices.ae_hasDerivAt_lineRepresentative_of_locallyIntegrable hloc
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hxI.1], hxI.2⟩
  have href : DifferentiableAt ℝ f₀ x :=
    ((contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn (by norm_num)) x
      hx').differentiableAt (isOpen_Ioo.mem_nhds hx')
  exact (hx.sub href.hasDerivAt).deriv

variable (p : LocalInitialization (energyThreshold ^ 2)) {g : GlobalNormalizedH2Trajectory p.datum}
  {times : Set ℝ}
  (result : PhysicalStationaryLimit (actualFields g.fields.vorticity) g.forwardRate g.forwardRate
    times)

local notation "data" => ofRates g.forwardRate g.forwardRate
local notation "T" => DynamicRescalingData.lifetime data
local notation "τ" => DynamicRescalingData.rescaledTime data
local notation "Ω" => realLineRepresentative result.profile

include p in
/-- The weighted `H¹` bound of the limiting perturbation: `Ω - f₀` has integrable energy
densities and paper energy at most `E_*²`. -/
theorem LocalInitialization.profile_energy :
    WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ Ω x - f₀ x) ∧
      weightedEnergySquared originCutoff rightCutoff f₀ (fun x ↦ Ω x - f₀ x) ≤
        energyThreshold ^ 2 := by
  have hρ := g.continuous_forwardRate
  have hrate : ∀ s ∈ Ici (0 : ℝ), g.forwardRate s ≤ -(67 / 100) :=
    fun _ hs ↦ p.forwardRate_le g hs
  have hT := result.lifetime_pos
  have hw0 : 0 ≤ᵐ[ν] weight :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (weight_pos hx).le
  have hψ0 : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ ψ x :=
    fun _ hx ↦ (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le
  have hf₀ : Continuous f₀ :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  -- Forward slices, extended constantly before time zero.
  set σ : ℝ → ℝ := fun t ↦ max (τ t) 0 with hσdef
  have hσ (t : ℝ) : 0 ≤ σ t := le_max_right _ _
  have hστ : ∀ᶠ t in 𝓝[<] T, σ t = τ t := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact max_eq_left (rescaledTime_ofRates_nonneg hρ (by norm_num) hrate ⟨ht.1.le, ht.2⟩)
  have hG (t x : ℝ) : DynamicRescalingData.vorticityScale data (τ t) *
      (physicallyReconstructedFields data (actualFields g.fields.vorticity)).vorticity
        (DynamicRescalingData.spatialScale data (τ t) * x) t = g.fields.vorticity x (τ t) :=
    vorticityScale_mul_physicallyReconstructedFields x t
  -- The base coordinates converge in `L²`.
  have hbase : Tendsto (fun t ↦ realLineCoordinateCLM (baseIndex 1 1) (g.sliceH1 (τ t)))
      (𝓝[<] T) (𝓝 (realLineCoordinateCLM (baseIndex 1 1) result.profile)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine result.vorticity_L2_tendsto.congr' ?_
    filter_upwards [hστ] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [realLineCoordinate_ae_representative (g.sliceH1 (τ t)),
      realLineCoordinate_ae_representative result.profile] with x hx hU
    rw [Pi.sub_apply, hx, hU, g.realLineRepresentative_sliceH1, hG]
    change _ = g.fields.vorticity x (σ t) - _
    rw [ht]
  -- The `L²(φ)` part of the energy converges.
  have hfin (t : ℝ) :
      MemLp (fun x ↦ (g.fields.vorticity x (σ t) - f₀ x) * √(weight x)) 2 ν :=
    memLp_mul_sqrt_of_integrable_weighted_sq_ae
      ((g.contDiff_one_vorticity (hσ t)).continuous.sub hf₀).aestronglyMeasurable
      measurable_weight.aestronglyMeasurable hw0
      (p.global_weightedEnergyIntegrable g (hσ t)).vorticity
  have hlim := result.memLp_weighted
  set X : ℝ → ℝ := fun t ↦ ∫ x in Ioo 0 10, (g.fields.vorticity x (σ t) - f₀ x) ^ 2 * weight x
    with hXdef
  set X' : ℝ := ∫ x in Ioo 0 10, (Ω x - f₀ x) ^ 2 * weight x with hX'def
  have hsq {q : ℝ → ℝ} (hq : MemLp (fun x ↦ q x * √(weight x)) 2 ν) :
      ‖hq.toLp _‖ ^ 2 = ∫ x in Ioo 0 10, q x ^ 2 * weight x := by
    rw [norm_toLp_mul_sqrt_eq_sqrt_integral hq hw0, Real.sq_sqrt (setIntegral_nonneg
      measurableSet_Ioo fun x hx ↦ mul_nonneg (sq_nonneg _) (weight_pos hx).le)]
  have hX : Tendsto X (𝓝[<] T) (𝓝 X') := by
    have hconv : Tendsto (fun t ↦ (hfin t).toLp _) (𝓝[<] T) (𝓝 (hlim.toLp _)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine result.vorticity_weighted_tendsto.congr' ?_
      filter_upwards [hστ] with t ht
      apply eLpNorm_congr_ae
      filter_upwards [(hfin t).coeFn_toLp, hlim.coeFn_toLp] with x hx hU
      rw [Pi.sub_apply, hx, hU, hG, ht]
      ring
    have h := ((continuous_norm.tendsto _).comp hconv).pow 2
    simp only [Function.comp_def, hsq] at h
    exact h
  -- Each slice obeys the derivative bound with the remaining energy.
  have henergy (t : ℝ) : IntegrableOn
      (fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) (g.sliceH1 (τ t)) x -
        deriv f₀ x) ^ 2 * ψ x) (Ioo 0 10) ∧
      ∫ x in Ioo 0 10, (realLineCoordinateCLM (singleDerivIndex 1 0) (g.sliceH1 (τ t)) x -
        deriv f₀ x) ^ 2 * ψ x ≤ 50 * (energyThreshold ^ 2 - X t) := by
    have hae := ae_deriv_realLineRepresentative_sub (g.sliceH1 (τ t))
    rw [g.realLineRepresentative_sliceH1] at hae
    have hcongr : (fun x ↦ deriv (fun y ↦ g.fields.vorticity y (σ t) - f₀ y) x ^ 2 * ψ x)
        =ᵐ[ν] fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) (g.sliceH1 (τ t)) x -
          deriv f₀ x) ^ 2 * ψ x := by
      filter_upwards [hae] with x hx
      rw [hx]
    have hint := (p.global_weightedEnergyIntegrable g (hσ t)).derivative
    refine ⟨hint.congr hcongr, ?_⟩
    rw [← integral_congr_ae hcongr]
    have hE := p.energy_le g (hσ t)
    rw [weightedEnergySquared_eq_weak_energies] at hE
    have hmix : ∫ x in Ioo 0 10, deriv (fun y ↦ g.fields.vorticity y (σ t) - f₀ y) x ^ 2 *
        derivativeWeight x = (1 / 50) * ∫ x in Ioo 0 10,
          deriv (fun y ↦ g.fields.vorticity y (σ t) - f₀ y) x ^ 2 * ψ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [derivativeWeight_eq]; ring)
    rw [hmix] at hE
    change X t + _ ≤ _ at hE
    linarith
  have hM : Tendsto (fun t ↦ 50 * (energyThreshold ^ 2 - X t)) (𝓝[<] T)
      (𝓝 (50 * (energyThreshold ^ 2 - X'))) :=
    (tendsto_const_nhds.sub hX).const_mul 50
  obtain ⟨hint, hbound⟩ := integral_sq_realLineDerivative_sub_mul_le
    (fun t ↦ p.norm_sliceH1_le g (τ t)) hbase
    Stability.Nonlocal.Canonical.continuousOn_profile_deriv
    (LinearStability.continuousOn_derivativeEnergyWeight
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
      fun x hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne)
    hψ0 hM (Eventually.of_forall henergy)
  -- Back to the derivative of `Ω - f₀`.
  have hcongr : (fun x ↦ deriv (fun y ↦ Ω y - f₀ y) x ^ 2 * ψ x) =ᵐ[ν]
      fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) result.profile x -
        deriv f₀ x) ^ 2 * ψ x := by
    filter_upwards [ae_deriv_realLineRepresentative_sub result.profile] with x hx
    rw [hx]
  have hvort : IntegrableOn (fun x ↦ (Ω x - f₀ x) ^ 2 * weight x) (Ioo 0 10) := by
    have h := (memLp_two_iff_integrable_sq hlim.aestronglyMeasurable).mp hlim
    refine h.congr ?_
    filter_upwards [hw0] with x hx
    rw [mul_pow, Real.sq_sqrt hx]
  refine ⟨⟨hvort, hint.congr hcongr.symm⟩, ?_⟩
  rw [weightedEnergySquared_eq_weak_energies]
  have hmix : ∫ x in Ioo 0 10, deriv (fun y ↦ Ω y - f₀ y) x ^ 2 * derivativeWeight x =
      (1 / 50) * ∫ x in Ioo 0 10, deriv (fun y ↦ Ω y - f₀ y) x ^ 2 * ψ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [derivativeWeight_eq]; ring)
  rw [hmix, integral_congr_ae hcongr]
  change X' + _ ≤ _
  linarith

end DeGregorio.Dynamics
