/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Domain
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.OddSupport
public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.LinearStability.Nonlocal.Coercivity
public import DeGregorio.Stability.Nonlocal.ProfileDomain
public import DeGregorio.LinearStability.Estimates.TransportDomain
public import DeGregorio.LinearStability.Evolution.TimeDecay

/-!
# Fixed-profile coercivity of the time vorticity

The fixed profile is the exact Hermite interpolant and its Hilbert velocity.
Its denominator sign and cutoff partition are certified. Fixed coefficient
bounds, the origin lower bound, positive reserve, and the six-vector Gram
certificate are hypotheses. Finite q-energy then gives every nonlocal q-domain,
without a weighted energy of q's spatial derivative. The time-vorticity
regularity and transport flux domains are hypotheses.

Singular integration by parts connects the integral of the linearized
operator to the spatial cancellation theorem, giving (12.3) of the supplementary material of
Chen, Hou and Huang (`ProfileCertificate.integral_linearized_le`).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, equation (12.3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.TimeDerivative.Coercivity

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The fixed weight in the time-vorticity energy. -/
def weight : ℝ → ℝ :=
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)

/-- The reserve of the fixed profile, with its chosen constant normalization rate. -/
def reserve (cBar : ℝ) : ℝ → ℝ :=
  interactionReserve 10 cBar cBar u₀ (deriv u₀) (deriv f₀)
    originCutoff rightCutoff weight (deriv weight)

/-- The certified denominator sign makes the time-energy weight positive. -/
theorem weight_pos {x : ℝ} (hx : x ∈ Ioo 0 10) : 0 < weight x :=
  EvolvedSpatial.energyWeight_pos hx

/-- The fixed singular weight is measurable, including its totalized endpoints. -/
theorem measurable_weight : Measurable weight :=
  EvolvedSpatial.measurable_energyWeight

/-- The exact profile and smooth cutoffs make the weight differentiable at
every interior point, including all spline knots. -/
theorem hasDerivAt_weight {x : ℝ} (hx : x ∈ Ioo 0 10) :
    HasDerivAt weight (deriv weight x) x := by
  have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hf : ContDiffAt ℝ 2 f₀ x :=
    contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt (isOpen_Ioo.mem_nhds hx')
  have hfd : DifferentiableAt ℝ f₀ x := hf.differentiableAt (by norm_num)
  have hfdd : DifferentiableAt ℝ (deriv f₀) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ho := (contDiff_originCutoff (n := 1)).differentiable one_ne_zero x
  have hr := (contDiff_rightCutoff (n := 1)).differentiable one_ne_zero x
  have hp : DifferentiableAt ℝ
      (profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)) x := by
    unfold profileCombination originProfileFactor rightProfileFactor
    fun_prop
  have hn : DifferentiableAt ℝ (singularKernel 10 (1 / 200) (1 / 250)) x := by
    have hx0 := hx.1.ne'
    have hxL : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    unfold singularKernel
    cas using And.intro hx0 hxL
  exact (hn.mul (hp.inv (profileCombination_exactSlopes_neg hx).ne)).hasDerivAt

/-- Fixed-profile hypotheses for q-only coercivity: the nonlocal certificate, a
singular origin lower bound, and pointwise positivity of the reserve. The reserve
sign gives the nonnegativity and almost-everywhere positivity fields of the
nonlocal certificate. -/
structure ProfileCertificate (cBar : ℝ) extends EvolvedSpatial.NonlocalCertificate cBar where
  /-- Positive coefficient in the singular origin lower bound. -/
  originFloor : ℝ
  /-- Strict positivity of the origin lower-bound coefficient. -/
  originFloor_pos : 0 < originFloor
  /-- The fixed weight controls the second origin quotient. -/
  origin_floor : ∀ x ∈ Ioo 0 10, originFloor / x ^ 4 ≤ weight x
  /-- Positivity is required for the reciprocal square-root Gram vectors. -/
  reserve_pos : ∀ x ∈ Ioo 0 10, 0 < reserve cBar x
  reserve_nonneg := fun x hx ↦ (reserve_pos x hx).le
  weight_pos := (ae_restrict_mem measurableSet_Ioo).mono
    fun x hx ↦ mul_pos (reserve_pos x hx) (Coercivity.weight_pos hx)

/-- The fixed linearized operator has production at most `-0.3 ∫q²φ`.
All singular nonlocal domains follow from finite q-energy. The transport product
domains and vanishing endpoint fluxes are hypotheses for integration by parts. -/
theorem ProfileCertificate.integral_linearized_le
    {cBar d : ℝ} {q v : ℝ → ℝ} (cert : ProfileCertificate cBar)
    (hq : ContDiff ℝ 1 q) (hodd : Function.Odd q)
    (hsupport : ∀ x, 10 ≤ x → q x = 0)
    (hpair : IsHilbertPair q (deriv v)) (hvX : Continuous (deriv v))
    (hv : ∀ x, HasDerivAt v (deriv v x) x) (hv0 : v 0 = 0)
    (hnormal : d * 10 + v 10 = 0)
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * weight x) (Ioo 0 10))
    (htransport : TransportIBPDomain 10 cBar u₀ q weight (deriv weight)) :
    (∫ x in Ioo 0 10, linearizedTransport 1 cBar cBar d d f₀ u₀ q v x *
      q x * weight x) ≤ -(3 / 10 : ℝ) * ∫ x in Ioo 0 10, q x ^ 2 * weight x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hq (by norm_num)
  have hvPV : deriv v = hilbertPV q := hpair.eq_hilbertPV hvX hq hc
  have hv' : ∀ x, HasDerivAt v (hilbertPV q x) x := by simpa only [hvPV] using hv
  have hvL : v 10 = -d * 10 := by linarith
  have hsecond := memLp_div_sq_of_odd_supported_weighted_energy
    cert.originFloor_pos hq.continuous.aestronglyMeasurable hodd hsupport
    cert.origin_floor henergy
  have hHardy := interactionHardyDomain_of_hilbertPV (by norm_num : (0 : ℝ) < 10)
    hK hc hodd (hsupport 10 le_rfl) hsecond hv' hv0
  obtain ⟨hG0, hG1, hqW, hD⟩ :=
    cert.toNonlocalCertificate.domains hq.continuous.aestronglyMeasurable henergy
  have hW := cert.toNonlocalCertificate.weight_pos
  have hn := integrable_numerator_moments hW cert.vectors hqW
  obtain ⟨hI0, hI1⟩ := integrable_interiorInteractionIntegrands
    hK hodd hsupport hsecond hHardy hG0 hG1
  have hB := (integral_boundaryMomentDensity (c := d) (uX := hilbertPV q) hn).1
  have hC := (integral_momentCancellationDensity (deriv f₀) originCutoff rightCutoff weight
    (by norm_num : (0 : ℝ) < 10) hK hodd hsupport hsecond hv' hv0 hvL hn).1
  have hinteraction : IntegrableOn (fun x ↦
      interactionCoefficient d d v (deriv v) f₀ (deriv f₀) x * (q x * weight x))
      (Ioo 0 10) := by
    rw [hvPV]
    refine (((hI0.add hI1).add hB).add hC).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (interactionIntegrand_eq_interior_moments_cancellation hx hvL
      (originCutoff_add_rightCutoff x) (profileCombination_exactSlopes_neg hx).ne).symm
  have hcoercive := linearEnergy_le_of_hilbertPV_and_trace
    (cEll := cBar) (cOmega := cBar) (phiX := deriv weight)
    (by norm_num : (0 : ℝ) < 10) hK hodd hsupport hsecond hv' hv0 hvL hHardy
    (fun x _ ↦ originCutoff_add_rightCutoff x)
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx) hG0 hG1
    (fun x hx ↦ (cert.reserve_pos x hx).le) hW cert.vectors cert.trace_lt hqW henergy hD
  have heq := integral_linearizedTransport_mul_eq (by norm_num : (0 : ℝ) < 10)
    (fun x _ ↦ ((contDiff_one_interpolatedVelocity exactSlopes).differentiable
      one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hq.differentiable one_ne_zero x).hasDerivAt)
    (fun _ hx ↦ hasDerivAt_weight hx) (fun _ hx ↦ weight_pos hx)
    htransport hinteraction
  simp only [← mul_assoc] at heq
  rw [heq, hvPV]
  exact hcoercive

end DeGregorio.Stability.TimeDerivative.Coercivity
