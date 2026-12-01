/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EvolvedSpatial.DerivativePairing
public import DeGregorio.Stability.SpatialNonlinear.Production

/-!
# Weighted energy along the rescaled evolution

The residual pairing of the differentiated perturbation energy equals the
complete spatial production `weightedEnergyProduction`. The spatial production
estimates bound its quadratic, cubic, and forcing contributions.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 11, the energy estimate (11.1).
-/

/-!
## The residual pairing is the paper energy production

The velocity and normalization rate are the Hilbert quantities. Spatial
transport, interaction integrability and Hilbert cancellation are derived from
the slice hypotheses and fixed certificates. The compact profile is only C²
inside its support; no differentiability across its endpoint slope jumps is used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

variable {g : ℝ → ℝ → ℝ} {t : ℝ}
local notation "q" => (fun x : ℝ ↦ g x t - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "F" => stationaryResidual 1 c₀ c₀ f₀ u₀
local notation "L" => linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u
local notation "N" => stationaryResidual 1 c c q u

/-- The differentiated energy pairing equals the complete spatial
production. -/
theorem actualResidualPairing_eq_weightedEnergyProduction
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hgodd : Function.Odd (fun x ↦ g x t))
    (hgs : ∀ x, 10 ≤ x → g x t = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (nonlinearCert : NonlinearWeightCertificate)
    (hvX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u₀) x)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    (hforcing : WeightedEnergyIntegrable originCutoff rightCutoff f₀ F) :
    actualResidualPairing g t =
      weightedEnergyProduction originCutoff rightCutoff f₀ q c₀ c u₀ u := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hql := hgl.sub hf
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hql hqc
  have hD := (nonlocalCert.domains hql.continuous.measurable.aestronglyMeasurable
    henergy.vorticity).2.2.2
  have hB₀ := vorticity_pairing_of_evolved_energy hg hgodd (hgs 10 le_rfl) henergy
    (contDiff_one_interpolatedVelocity exactSlopes)
    (interpolatedVelocity_zero exactSlopes) (by norm_num : c₀ * 10 + u₀ 10 = 0) hD
  have hN₀ := vorticity_pairing_of_evolved_energy hg hgodd (hgs 10 le_rfl) henergy
    hu (by simp [hilbertPVVelocity]) (by norm_num : c * 10 + u 10 = 0)
    (integrable_nonlinear_vorticity_damping hg hgc henergy nonlinearCert)
  have hI := integrable_interaction_of_evolved_energy hg hgodd hgs henergy nonlocalCert
  have heqL (x : ℝ) :
      q x * L x * φ x =
        q x * stationaryResidual 1 c₀ c₀ q u₀ x * φ x +
          interactionCoefficient c c u (deriv u) f₀ (deriv f₀) x * (q x * φ x) := by
    unfold linearizedTransport stationaryResidual interactionCoefficient
    ring
  have hL₀ : IntegrableOn (fun x ↦ q x * L x * φ x) (Ioo 0 10) := by
    apply (hB₀.1.add hI).congr
    exact Eventually.of_forall fun x ↦ (heqL x).symm
  have hL₀eq :
      (∫ x in Ioo (0 : ℝ) 10, q x * L x * φ x) =
        (∫ x in Ioo (0 : ℝ) 10,
          dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ) x * q x ^ 2 * φ x) +
        interactionTerm 10 c c u (deriv u) f₀ (deriv f₀) q φ := by
    simp_rw [heqL]
    rw [integral_add hB₀.1 hI, hB₀.2]
    rfl
  have hL₁ := linear_derivative_pairing_of_evolved_energy hg hgodd hgs henergy
    refinedCert hvX huX
  have hcurvature := (isHilbertPair_derivative_quotients_sub_canonical
    hg hgodd hgs henergy).memLp_right.restrict (Ioo (0 : ℝ) 10)
  have hN₁ := nonlinear_derivative_pairing_of_evolved_energy hg hgc henergy
    nonlinearCert huX hcurvature
  have hFm : Measurable F := by
    have hfm := hf.continuous.measurable
    have hum := (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
    unfold stationaryResidual
    fun_prop
  have hφ : ∀ᵐ x ∂ν, 0 ≤ φ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (energyWeight_pos hx).le
  have hψ : ∀ᵐ x ∂ν, 0 ≤ ψ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le
  have ho := (contDiff_originCutoff (n := 1)).continuous.measurable
  have hr := (contDiff_rightCutoff (n := 1)).continuous.measurable
  have hF₀ := integrable_weighted_pair_of_memLp
    (henergy.memLp_vorticity ho hr hf.continuous.measurable hql.continuous.measurable
      (fun _ hx ↦ profileCombination_exactSlopes_neg hx))
    (hforcing.memLp_vorticity ho hr hf.continuous.measurable hFm
      (fun _ hx ↦ profileCombination_exactSlopes_neg hx)) hφ
  have hF₁ := integrable_weighted_pair_of_memLp
    (henergy.memLp_derivative hf.continuous.measurable
      (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx))
    (hforcing.memLp_derivative hf.continuous.measurable
      (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)) hψ
  have hsum₀ :
      (∫ x in Ioo (0 : ℝ) 10, q x * actualResidual g t x * φ x) =
        (∫ x in Ioo (0 : ℝ) 10, q x * F x * φ x) +
        (∫ x in Ioo (0 : ℝ) 10, q x * L x * φ x) +
        ∫ x in Ioo (0 : ℝ) 10, q x * N x * φ x := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 10,
          (q x * F x * φ x + q x * L x * φ x) + q x * N x * φ x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [actualResidual_eq_sum hg hgc hx]
        ring
      _ = _ := by
        have h := integral_add (hF₀.add hL₀) hN₀.1
        simp only [Pi.add_apply] at h
        rw [h, integral_add hF₀ hL₀]
  have hsum₁ :
      (∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv (actualResidual g t) x * ψ x) =
        (∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv F x * ψ x) +
        (∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv L x * ψ x) +
        ∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv N x * ψ x := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 10,
          (deriv q x * deriv F x * ψ x + deriv q x * deriv L x * ψ x) +
            deriv q x * deriv N x * ψ x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [deriv_actualResidual_eq_sum hg hgc hx (hvX x hx) (huX x hx)]
        ring
      _ = _ := by
        have h := integral_add (hF₁.add hL₁.1) hN₁.1
        simp only [Pi.add_apply] at h
        rw [h, integral_add hF₁ hL₁.1]
  have hforce₀ :
      (∫ x in Ioo (0 : ℝ) 10, q x * F x * φ x) =
        ∫ x in Ioo (0 : ℝ) 10, F x * q x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  have hforce₁ :
      (∫ x in Ioo (0 : ℝ) 10, deriv q x * deriv F x * ψ x) =
        ∫ x in Ioo (0 : ℝ) 10, deriv F x * deriv q x * ψ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  unfold actualResidualPairing
  rw [hsum₀, hsum₁, hL₀eq, hN₀.2, hL₁.2, hN₁.2, hforce₀, hforce₁]
  unfold weightedEnergyProduction linearEnergyProduction nonlinearEnergyProduction
  ring

end DeGregorio.Stability.EvolvedSpatial
end
end
