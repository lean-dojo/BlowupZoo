/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Stability.Refined.EnergyDomain
public import DeGregorio.Stability.Refined.EvolvedDomain
public import DeGregorio.Profiles.Reconstruction.Signs
public import DeGregorio.Profiles.EnergyWeights.Profile
public import PDE.Analysis.Approximation.Splines.HermiteEndpointFlattening
public import DeGregorio.Profiles.Initialization
public import DeGregorio.Stability.Refined.TransportDomain
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The refined derivative domain at evolved times

A compact smooth odd solution minus the canonical Hermite profile has the evolved
spatial domain whenever its paper energy is finite. Finite derivative energy
forces its origin normalization. The reference is used only with its proven
interior C² regularity and one-sided endpoint traces. The origin slope, profile
sign, and weight-denominator sign come from fixed certificates.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability _root_.DeGregorio.LinearStability.Refined
open DeGregorio.Stability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "B₀" => (fun x : ℝ ↦ deriv (deriv u₀) x * ψ x)
local notation "D₀" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

/-- The origin singularity of the coefficient is controlled using only C²
regularity and the nonzero origin slope. No third derivative at a knot is used. -/
private theorem tendsto_sq_mul_refinedCoefficient_exactSlopes_origin :
    Tendsto (fun x ↦ x ^ 2 * A₀ x) (𝓝[>] 0)
      (𝓝 (deriv (deriv f₀) 0 * (-1 / exactSlopes 0))) := by
  have hf2 : ContDiffAt ℝ 2 f₀ 0 :=
    contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hfc : ContinuousAt (deriv (deriv f₀)) 0 :=
    ((hf2.derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
  simpa only [mul_assoc, mul_left_comm] using
    (hfc.tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin

variable {g : ℝ → ℝ}

local notation "q₀" => (fun x : ℝ ↦ g x - f₀ x)
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)

/-- Finite paper energy supplies all twenty derivative-domain fields for a
smooth compact odd solution, with the normalized PV velocities and profile
coefficients. The origin normalization of the perturbation follows from finite
derivative energy. -/
theorem derivativeDomain_evolved_interpolatedProfile_of_weighted_energy
    {AX K KX : ℝ → ℝ} {CD CKX : ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (hAX : Measurable AX)
    (hKm : Measurable KX) (hK : Continuous K)
    (hDbound : ∀ x ∈ Ioo 0 10, |D₀ x| ≤ CD)
    (hKbound : ∀ x ∈ Ioo 0 10, |KX x| ≤ CKX)
    (hcompare : ∀ x ∈ Ioo 0 10, |B₀ x - K x| ≤ (1 / 10 : ℝ) * √(φ x) * √(ψ x))
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < boundaryWeight 10 A₀ AX φ x)
    (hn : ∀ i, MemLp (fun x ↦ numerators 10 A₀ AX i x /
      √(boundaryWeight 10 A₀ AX φ x)) 2 (volume.restrict (Ioo 0 10)))
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q₀) :
    DerivativeDomain 10 (hilbertPVVelocity q₀) q₀ (deriv q₀) A₀ AX B₀ D₀ φ ψ K KX := by
  have hgc := hasCompactSupport_of_odd hgodd hgsupport
  have hfneg : ∀ x ∈ Ioo 0 10, f₀ x < 0 :=
    fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx
  have hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀) x < 0 :=
    fun _ hx ↦ profileCombination_exactSlopes_neg hx
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hqodd : Function.Odd q₀ := odd_sub_interpolatedProfile hgodd exactSlopes
  have hfL : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
  have hqL : q₀ 10 = 0 := by simp only [hgsupport 10 le_rfl, hfL, sub_self]
  have hqd : ∀ x ∈ Ioo 0 10, HasDerivAt q₀ (deriv q₀ x) x := fun x hx ↦
    have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
    (((hg.contDiffOn.sub contDiffOn_two_interpolatedProfile_exactSlopes).differentiableOn
      (by norm_num) x hx').differentiableAt (isOpen_Ioo.mem_nhds hx')).hasDerivAt
  have hpsim := measurable_derivativeEnergyWeight (L := (10 : ℝ)) hf.continuous.measurable
  have hBm : Measurable B₀ := measurable_refinedVelocityCoefficient_exactSlopes
  have hDm : Measurable D₀ := measurable_derivativeDampingCoefficient_exactSlopes c₀
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport (hgl.sub hf) hqc
  have hq2 : ContDiffAt ℝ 2 q₀ 0 := hg.contDiffAt.sub
    (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by norm_num) (by norm_num)))
  have hqd0 := derivative_zero_of_derivativeEnergy (by norm_num : (0 : ℝ) < 10) hf
    (odd_interpolatedProfile exactSlopes).map_zero hfL hfneg
    (hq2.derivWithin (m := 1) (by norm_num)).continuousAt henergy.derivative
  exact derivativeDomain_of_weighted_energy_and_weighted_traces (by norm_num) hf
    (odd_interpolatedProfile exactSlopes).map_zero hfL hfneg (hgl.sub hf) hqc
    hqodd hqL hq2 hqd0 hqd (measurable_deriv q₀)
    hu (hilbertPVVelocity_zero q₀) ((measurable_deriv (deriv f₀)).mul hpsim) hAX hBm hDm
    (measurable_energyWeight
      (contDiff_originCutoff (n := 0)).continuous.measurable
      (contDiff_rightCutoff (n := 0)).continuous.measurable hf.continuous.measurable
      (measurable_deriv f₀)) hKm
    (continuousOn_refinedCoefficient_exactSlopes hfneg) tendsto_refinedCoefficient_exactSlopes_left
    tendsto_sq_mul_refinedCoefficient_exactSlopes_origin hK hDbound hKbound
    (energyWeight_nonneg hdenneg) hcompare hW hn henergy.vorticity henergy.derivative

end DeGregorio.Profiles
end
end

/-!
## Transport domain of a smooth solution relative to the Hermite profile

The final polynomial panel supplies one-sided first and second derivative traces
of the perturbation. Interior C² regularity includes every spline knot. Together
with finite derivative energy, this gives both transport integrability conditions
and both endpoint fluxes. A bound on the damping coefficient is a fixed-profile
certificate. No global C³ regularity of the spline is needed.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability
open DeGregorio.Stability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g : ℝ → ℝ}

local notation "q₀" => (fun x : ℝ ↦ g x - f₀ x)
local notation "r₀" => (fun x : ℝ ↦ g x - Polynomial.eval x (lastProfilePolynomial exactSlopes))

/-- The perturbation inherits interior C² regularity, including every mesh knot. -/
theorem contDiffOn_two_sub_interpolatedProfile (hg : ContDiff ℝ 2 g) :
    ContDiffOn ℝ 2 q₀ (Ioo (-10) 10) :=
  hg.contDiffOn.sub contDiffOn_two_interpolatedProfile_exactSlopes

/-- The perturbation read along the last polynomial panel is `C²`. -/
private theorem contDiff_two_sub_lastProfilePolynomial (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 r₀ :=
  hg.sub (by simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
    (lastProfilePolynomial exactSlopes).contDiff_aeval (𝕜 := ℝ) 2)

/-- Just left of `10`, the perturbation agrees near each point with its last-panel version. -/
private theorem eventually_eventuallyEq_sub_lastProfilePolynomial :
    ∀ᶠ x in 𝓝[<] (10 : ℝ), q₀ =ᶠ[𝓝 x] r₀ := by
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨7999 / 800, by norm_num, subset_rfl⟩] with x hx
  exact Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
    change g y - f₀ y = g y - Polynomial.eval y (lastProfilePolynomial exactSlopes)
    rw [interpolatedProfile_eq_lastPolynomial exactSlopes ⟨hy.1.le, hy.2.le⟩]

/-- The derivative trace at the right endpoint is taken along the last panel. -/
theorem tendsto_deriv_sub_interpolatedProfile_left (hg : ContDiff ℝ 2 g) :
    Tendsto (deriv q₀) (𝓝[<] 10) (𝓝 (deriv r₀ 10)) := by
  have hrc := (contDiff_two_sub_lastProfilePolynomial hg).continuous_deriv (by norm_num)
  apply (hrc.tendsto 10).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [eventually_eventuallyEq_sub_lastProfilePolynomial (g := g)] with x he
  exact he.deriv_eq.symm

/-- The second derivative has a finite left trace despite the corner in the compact
reference extension. The polynomial is used only on the last open panel. -/
private theorem tendsto_deriv_deriv_sub_interpolatedProfile_left (hg : ContDiff ℝ 2 g) :
    Tendsto (deriv (deriv q₀)) (𝓝[<] 10) (𝓝 (deriv (deriv r₀) 10)) := by
  have hrc : ContinuousAt (deriv (deriv r₀)) 10 :=
    (((contDiff_two_sub_lastProfilePolynomial hg).contDiffAt.derivWithin (m := 1)
      (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  apply hrc.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [eventually_eventuallyEq_sub_lastProfilePolynomial (g := g)] with x he
  exact he.deriv.deriv_eq.symm

/-- All classical transport data follow from smooth solution regularity and finite
derivative energy. The hypotheses on the velocity and damping coefficient
concern only the fixed reference profile. -/
theorem derivativeTransportDomain_interpolatedProfile_of_energy
    {u : ℝ → ℝ} {c d CD : ℝ}
    (hg : ContDiff ℝ 2 g)
    (hu : Continuous u) (hud : HasDerivAt u d 0) (hu0 : u 0 = 0)
    (huL : c * 10 + u 10 = 0)
    (hDbound : ∀ x ∈ Ioo 0 10,
      |derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x| ≤ CD)
    (henergy : IntegrableOn (fun x ↦ deriv q₀ x ^ 2 * ψ x) (Ioo 0 10)) :
    DerivativeTransportDomain 10 c u q₀ ψ := by
  have hfneg : ∀ x ∈ Ioo 0 10, f₀ x < 0 :=
    fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx
  have hq2 := contDiffOn_two_sub_interpolatedProfile hg
  have hi : Ioo (0 : ℝ) 10 ⊆ Ioo (-10) 10 :=
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hq1 : ContDiffOn ℝ 1 (deriv q₀) (Ioo (-10) 10) :=
    hq2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hqXc := hq1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hq20 : ContDiffAt ℝ 2 q₀ 0 :=
    hq2.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hq10 : ContDiffAt ℝ 1 (deriv q₀) 0 := hq20.derivWithin (by norm_num)
  have hqX0 : ContinuousAt (deriv (deriv q₀)) 0 :=
    (hq10.derivWithin (m := 0) (by norm_num)).continuousAt
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hf0 := (odd_interpolatedProfile exactSlopes).map_zero
  have hfL : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
  have hqd0 := derivative_zero_of_derivativeEnergy (by norm_num : (0 : ℝ) < 10)
    hf hf0 hfL hfneg hq10.continuousAt henergy
  have hquot := memLp_div_id_of_derivativeEnergy hf hf0 hfL hfneg
    (measurable_deriv q₀).aestronglyMeasurable henergy
  have hpsim := measurable_derivativeEnergyWeight (L := (10 : ℝ)) hf.continuous.measurable
  have hpsic := continuousOn_derivativeEnergyWeight hf.continuous.continuousOn
    (fun x hx ↦ (hfneg x hx).ne)
  have hpsi : ∀ x ∈ Ioo 0 10, ψ x ≠ 0 :=
    fun x hx ↦ (derivativeEnergyWeight_pos hx (hfneg x hx)).ne'
  have hDm : Measurable (derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ)) := by
    unfold derivativeDampingCoefficient transportWeightDerivative transportProfile
    have hum := hu.measurable
    have hudm := measurable_deriv u
    have hpd := measurable_deriv ψ
    fun_prop
  have hd : IntegrableOn (fun x ↦
      derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x * ψ x * deriv q₀ x ^ 2)
      (Ioo 0 10) := by
    have hb : ∀ᵐ x ∂volume.restrict (Ioo 0 10),
        ‖derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x‖ ≤ CD :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hDbound x hx
    simpa only [IntegrableOn, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using
      henergy.bdd_mul hDm.aestronglyMeasurable hb
  refine {
    derivative := fun x hx ↦ ((hq1.differentiableOn (by norm_num) x (hi hx)).differentiableAt
      (isOpen_Ioo.mem_nhds (hi hx))).hasDerivAt
    weight_derivative := ?_
    derivative_term := integrable_transportWeightDerivative_of_damping hpsi hd
    transport_term := integrable_transport_derivative_of_weighted_traces (by norm_num)
      hu hud hu0 hpsim hpsic tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin
      tendsto_derivativeEnergyWeight_exactSlopes_left hquot (measurable_deriv (deriv q₀))
      (hqXc.mono hi) (hqX0.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_deriv_deriv_sub_interpolatedProfile_left hg)
    left_flux := tendsto_transport_derivative_flux_origin hu.continuousAt hu0
      (hq10.differentiableAt (by norm_num)).hasDerivAt hqd0
      tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin
    right_flux := tendsto_transport_derivative_flux_right hu.continuousAt huL
      tendsto_derivativeEnergyWeight_exactSlopes_left
      (tendsto_deriv_sub_interpolatedProfile_left hg) }
  intro x hx
  have hfd : DifferentiableAt ℝ f₀ x :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn (by norm_num) x
      (hi hx)).differentiableAt (isOpen_Ioo.mem_nhds (hi hx))
  have hfn : f₀ x ≠ 0 := (hfneg x hx).ne
  have hx0 := hx.1.ne'
  apply DifferentiableAt.hasDerivAt
  unfold derivativeEnergyWeight
  fun_prop

/-- For the reference PV velocity, all reference regularity and normalization
hypotheses are proved; the only remaining transport hypothesis is the damping bound. -/
theorem derivativeTransportDomain_evolved_interpolatedProfile_of_weighted_energy
    {CD : ℝ}
    (hg : ContDiff ℝ 2 g)
    (hDbound : ∀ x ∈ Ioo 0 10,
      |derivativeDampingCoefficient (-interpolatedVelocity exactSlopes 10 / 10)
        (interpolatedVelocity exactSlopes) (deriv (interpolatedVelocity exactSlopes))
        ψ (deriv ψ) x| ≤ CD)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q₀) :
    DerivativeTransportDomain 10 (-interpolatedVelocity exactSlopes 10 / 10)
      (interpolatedVelocity exactSlopes) q₀ ψ := by
  apply derivativeTransportDomain_interpolatedProfile_of_energy hg
    (contDiff_one_interpolatedVelocity exactSlopes).continuous
    (hasDerivAt_interpolatedVelocity exactSlopes 0) (interpolatedVelocity_zero exactSlopes)
    ?_ hDbound henergy.derivative
  cas

end DeGregorio.Profiles
end
end
