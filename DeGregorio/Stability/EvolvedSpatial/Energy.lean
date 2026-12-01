/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Perturbations.Domains
public import DeGregorio.Stability.Nonlocal.ProfileDomain
public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Profiles.EnergyWeights.Comparison

/-!
# Perturbation energy and its linear certificates

Finite weighted energy supplies the reference-profile comparison bounds.
These bounds verify the vorticity and derivative transport domains and
assemble the certificates for a solution slice.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the estimate (4.35), and Lemma 4.2; supplementary material, Section 11, the
  linear terms of (11.1).
-/

/-!
## Spatial linear damping for an evolved finite-energy slice

The perturbation is a compact odd C² solution slice minus the canonical Hermite
profile. Finite paper energy gives the origin jet, all refined and nonlocal
domains, and all transport integrability and flux conditions. The coefficient
`AX` is the right derivative of the fixed profile coefficient, including at
spline knots. The other hypotheses concern fixed coefficients and the two
distinct six-vector matrices.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal ContDiff

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" =>
  _root_.DeGregorio.LinearStability.energyWeight
    10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₁" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv
local notation "B₁" => (fun x : ℝ ↦ deriv (deriv u₀) x * ψ x)
local notation "D₁" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)
local notation "W₁" => Refined.boundaryWeight 10 A₁ AX φ
local notation "n₁" => Refined.numerators 10 A₁ AX

/-- The spatial production of any admissible evolved slice is bounded by
`-3/20` times its paper energy. Every hypothesis besides the five solution-slice
conditions is a fixed spatial certificate. -/
private theorem linearEnergyProduction_le_of_evolved_energy
    {g K KX : ℝ → ℝ} {CKX : ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (cert : NonlocalCertificate c₀)
    (hKm : Measurable KX) (hK : Continuous K)
    (hKd : ∀ x ∈ Ioo 0 10, HasDerivWithinAt K (KX x) (Ioi x) x)
    (hmono : ∀ x ∈ Ioo 0 10, 0 ≤ KX x)
    (hKbound : ∀ x ∈ Ioo 0 10, |KX x| ≤ CKX)
    (hcompare : ∀ x ∈ Ioo 0 10, |B₁ x - K x| ≤ (1 / 10 : ℝ) * √(φ x) * √(ψ x))
    (hS1 : ∀ x ∈ Ioo 0 10,
      Refined.derivativeDensity D₁ ψ x ≤ -(1 / 4 : ℝ) * ψ x)
    (hW1 : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W₁ x)
    (hn1 : ∀ i, MemLp (fun x ↦ n₁ i x / √(W₁ x)) 2 (volume.restrict (Ioo 0 10)))
    (htrace1 : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      W₁ n₁ momentPairSwap ^ 4) < 16) :
    linearEnergyProduction originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x)
      c₀ (-hilbertPVVelocity (fun x ↦ g x - f₀ x) 10 / 10)
      u₀ (hilbertPVVelocity (fun x ↦ g x - f₀ x)) ≤
      -(energyDecay / 2) * weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g x - f₀ x) := by
  have hgc := hasCompactSupport_of_odd hgodd hgsupport
  obtain ⟨CD, _, hDbound⟩ := exists_bound_derivativeDampingCoefficient_exactSlopes
  let q : ℝ → ℝ := fun x ↦ g x - f₀ x
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hq : LipschitzWith (kg + kf) q := hgl.sub hf
  have hqodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hqsupport : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgsupport exactSlopes
  have hfneg : ∀ x ∈ Ioo 0 10, f₀ x < 0 :=
    fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx
  have hq2 : ContDiffAt ℝ 2 q 0 :=
    (contDiffOn_two_sub_interpolatedProfile hg).contDiffAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hqd0 : deriv q 0 = 0 := derivative_zero_of_derivativeEnergy
    (by norm_num : (0 : ℝ) < 10) hf (odd_interpolatedProfile exactSlopes).map_zero
    (interpolatedProfile_eq_zero exactSlopes (by norm_num)) hfneg
    (hq2.derivWithin (m := 1) (by norm_num)).continuousAt henergy.derivative
  have hd := derivativeDomain_evolved_interpolatedProfile_of_weighted_energy
    hg hgodd hgsupport measurable_refinedCoefficientRightDeriv hKm hK
    hDbound hKbound hcompare hW1 hn1 henergy
  have ht := derivativeTransportDomain_evolved_interpolatedProfile_of_weighted_energy
    hg hDbound henergy
  obtain ⟨hG0, hG1, hqW, hD⟩ := cert.domains
    hq.continuous.measurable.aestronglyMeasurable henergy.vorticity
  exact linearEnergyProduction_le_energy_of_spatial_certificates
    hq hqodd hqsupport hq2 hqd0
    (fun x _ ↦ originCutoff_add_rightCutoff x)
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx) hfneg
    hG0 hG1 cert.reserve_nonneg cert.weight_pos cert.vectors cert.trace_lt hqW hD
    (fun x _ ↦ ((contDiff_one_interpolatedVelocity exactSlopes).differentiable
      one_ne_zero x).hasDerivAt)
    ht.derivative ht.weight_derivative
    (continuousOn_refinedCoefficient_exactSlopes hfneg)
    (fun _ hx ↦ hasDerivWithinAt_refinedCoefficient_exactSlopes_right hx)
    hK.continuousOn hKd hmono hcompare hS1 hW1 hn1 htrace1 hd
    ht.derivative_term ht.transport_term ht.left_flux ht.right_flux

end DeGregorio.Stability.EvolvedSpatial
end
end

/-!
## Evolved spatial damping with the comparison interpolant

The comparison is the exact clamped linear interpolant of the velocity
curvature times the derivative weight. Its continuity, right derivative,
measurability, and finite derivative bound are proved. Nonnegative derivatives
reduce to finitely many consecutive nodal inequalities. The hypotheses are fixed
coefficient inequalities and the two distinct six-vector certificates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" =>
  _root_.DeGregorio.LinearStability.energyWeight
    10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₁" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv
local notation "D₁" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)
local notation "W₁" => Refined.boundaryWeight 10 A₁ AX φ
local notation "n₁" => Refined.numerators 10 A₁ AX

/-- All hypotheses concern fixed spatial coefficients or matrices. The comparison
derivative is the right derivative of the interpolant and is bounded automatically. -/
private theorem linearEnergyProduction_le_of_evolved_energy_and_comparison
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (cert : NonlocalCertificate c₀)
    (hnodal : ∀ i < 360000, Comparison.nodalValue i ≤ Comparison.nodalValue (i + 1))
    (hcompare : ∀ x ∈ Ioo 0 10,
      |deriv (deriv u₀) x * ψ x - Comparison.coefficient x| ≤
        (1 / 10 : ℝ) * √(φ x) * √(ψ x))
    (hS1 : ∀ x ∈ Ioo 0 10,
      Refined.derivativeDensity D₁ ψ x ≤ -(1 / 4 : ℝ) * ψ x)
    (hW1 : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W₁ x)
    (hn1 : ∀ i, MemLp (fun x ↦ n₁ i x / √(W₁ x)) 2 (volume.restrict (Ioo 0 10)))
    (htrace1 : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      W₁ n₁ momentPairSwap ^ 4) < 16) :
    linearEnergyProduction originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x)
      c₀ (-hilbertPVVelocity (fun x ↦ g x - f₀ x) 10 / 10)
      u₀ (hilbertPVVelocity (fun x ↦ g x - f₀ x)) ≤
      -(energyDecay / 2) * weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g x - f₀ x) := by
  exact linearEnergyProduction_le_of_evolved_energy hg hgodd hgsupport henergy cert
    Comparison.measurable_rightDeriv Comparison.continuous_coefficient
    (fun x _ ↦ Comparison.hasDerivWithinAt_coefficient_right x)
    (Comparison.rightDeriv_nonneg_iff.mpr hnodal)
    (fun x _ ↦ Comparison.abs_rightDeriv_le x) hcompare hS1 hW1 hn1 htrace1

end DeGregorio.Stability.EvolvedSpatial
end
end

/-!
## Fixed certificates imply evolved spatial energy damping

The comparison estimate is derived from the two polynomial factor margins,
using the certified profile signs. The fixed hypotheses are collected in one
structure, which contains no solution-dependent condition. The two Gram
matrices belong to different estimates and stay separate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" =>
  _root_.DeGregorio.LinearStability.energyWeight
    10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₁" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv
local notation "D₁" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)
local notation "W₁" => Refined.boundaryWeight 10 A₁ AX φ
local notation "n₁" => Refined.numerators 10 A₁ AX

/-- Fixed conditions for the refined derivative estimate. The comparison
margin is polynomial in the profile jets, velocity curvature, and interpolant. -/
structure RefinedCertificate where
  /-- The finite consecutive nodal inequalities imply monotonicity of K. -/
  nodal_mono : ∀ i < 360000, Comparison.nodalValue i ≤ Comparison.nodalValue (i + 1)
  /-- Origin-factor margin on the support of the origin cutoff. -/
  origin_margin : ∀ x ∈ Ioo 0 6,
    0 ≤ Comparison.margin x (f₀ x) (originProfileFactor f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x)
  /-- Right-factor margin on the support of the right cutoff. -/
  right_margin : ∀ x ∈ Ioo 4 10,
    0 ≤ Comparison.margin x (f₀ x) (rightProfileFactor 10 f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x)
  /-- The S₁ density inequality. -/
  density_bound : ∀ x ∈ Ioo 0 10,
    Refined.derivativeDensity D₁ ψ x ≤ -(1 / 4 : ℝ) * ψ x
  /-- The refined boundary reserve is positive almost everywhere. -/
  weight_pos : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W₁ x
  /-- All six normalized refined numerator vectors belong to L². -/
  vectors : ∀ i, MemLp (fun x ↦ n₁ i x / √(W₁ x)) 2 (volume.restrict (Ioo 0 10))
  /-- The refined trace-fourth bound, distinct from the nonlocal matrix bound. -/
  trace_lt : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
    W₁ n₁ momentPairSwap ^ 4) < 16

/-- Two fixed certificates give the spatial linear energy inequality at
every C² compact odd finite-energy solution slice. The origin jet, transport
fluxes, nonlocal memberships, and derivative domain are derived. -/
theorem linearEnergyProduction_le_of_fixed_certificates
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate) :
    linearEnergyProduction originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x)
      c₀ (-hilbertPVVelocity (fun x ↦ g x - f₀ x) 10 / 10)
      u₀ (hilbertPVVelocity (fun x ↦ g x - f₀ x)) ≤
      -(energyDecay / 2) * weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ g x - f₀ x) := by
  apply linearEnergyProduction_le_of_evolved_energy_and_comparison
    hg hgodd hgsupport henergy nonlocalCert
    refinedCert.nodal_mono ?_ refinedCert.density_bound refinedCert.weight_pos
    refinedCert.vectors refinedCert.trace_lt
  intro x hx
  exact Comparison.comparison_of_factor_margins hx (Comparison.coefficient x)
    (fun hl ↦ refinedCert.origin_margin x ⟨hx.1, hl⟩)
    (fun hr ↦ refinedCert.right_margin x ⟨hr, hx.2⟩)

end DeGregorio.Stability.EvolvedSpatial
end
end
