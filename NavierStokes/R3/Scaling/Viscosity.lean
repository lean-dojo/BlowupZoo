/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.ProblemStatement
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PDE.Common.Euclidean

/-!
# Viscosity rescaling

Section 10.4 of the paper: the viscosity-one flow gives a flow at every viscosity
`ν > 0` through `u_ν(x, t) = √ν u(x/√ν, t)`, `p_ν = ν p`, `f_ν = √ν f`. Only the
spatial coordinate changes, so the initial time, the singular time one, and the
positive-time support of the force are preserved.

The general map is `rescale a b g (t, x) = a • g (t, b x)`. The operators of the
equation transform homogeneously (`rescale_residual`), a kinetic-energy bound is
multiplied by `|a|² |b|⁻³` (`UniformFiniteEnergy.spatial_smul`), and supports are
divided by `b`. `candidate_at_viscosity` transports the candidate to viscosity `ν`,
and `normalizedGlobalSolution` transports a global competitor back to viscosity one.
The support lemmas are stated for an affine change of time as well, since the
parabolic compression of Corollary 10.6 reuses them.

## Main definitions

* `rescale`: the spatial coordinate and amplitude change.

## Main results

* `rescale_residual`: the residual transforms homogeneously.
* `candidate_at_viscosity`: the candidate at every viscosity `ν > 0`.
* `normalizedGlobalSolution`: a global competitor at viscosity `ν` gives one at viscosity
  one.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, fourth paragraph: the rescaling (10.22).
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.ProblemStatement

/-- A uniform kinetic-energy bound survives an amplitude `a` and a nonzero spatial
dilation `b`, with the bound multiplied by `|a|² |b|⁻³`. -/
theorem UniformFiniteEnergy.spatial_smul {times : Set ℝ} {u : VelocityField}
    (hu : UniformFiniteEnergy times u) (a b : ℝ) (hb : b ≠ 0) :
    UniformFiniteEnergy times (fun z ↦ a • u (z.1, b • z.2)) := by
  have henergy (t : ℝ) : kineticEnergy (fun z ↦ a • u (z.1, b • z.2)) t =
      (‖a‖ ^ 2 * |(b ^ 3)⁻¹|) * kineticEnergy u t := by
    simp only [kineticEnergy, norm_smul, mul_pow]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume (fun x : ℝ^3 ↦ ‖u (t, x)‖ ^ 2) b]
    have hd : Module.finrank ℝ ℝ^3 = 3 := by simp
    rw [hd]
    simp only [smul_eq_mul]
    ring
  obtain ⟨E, hE, hu⟩ := hu
  have hc : 0 ≤ ‖a‖ ^ 2 * |(b ^ 3)⁻¹| := by positivity
  refine ⟨(‖a‖ ^ 2 * |(b ^ 3)⁻¹|) * E, mul_nonneg hc hE, fun t ht ↦ ?_⟩
  obtain ⟨hI, hB⟩ := hu t ht
  refine ⟨?_, (henergy t).trans_le (mul_le_mul_of_nonneg_left hB hc)⟩
  simpa only [SquareIntegrableAtTime, norm_smul, mul_pow] using
    (hI.comp_smul hb).const_mul (‖a‖ ^ 2)

/-- The support of the slice `x ↦ a • f (b x)` lies in `b⁻¹ K` when that of `f` lies in `K`. -/
theorem tsupport_spatialScale_subset {V : Type*} [Zero V] [SMulZeroClass ℝ V]
    {f : ℝ^3 → V} {K : Set ℝ^3} (hf : tsupport f ⊆ K)
    (a b : ℝ) (hb : b ≠ 0) :
    tsupport (fun x : ℝ^3 ↦ a • f (b • x)) ⊆
      (fun x : ℝ^3 ↦ b⁻¹ • x) '' K := by
  intro x hx
  have hscaled : b • x ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.const_smul b)
      (tsupport_smul_subset_right (fun _ : ℝ^3 ↦ a) (fun x ↦ f (b • x)) hx)
  exact ⟨b • x, hf hscaled, by simp [smul_smul, hb]⟩

/-- The pullback `a • f (c t + d, b x)` with time slope `c > 0` and offset `d ≤ 0`
keeps a force compactly supported in positive time. -/
theorem CompactPositiveTimeSupport.affineScale {f : VelocityField}
    (hf : CompactPositiveTimeSupport f) (a b c d : ℝ) (hb : b ≠ 0)
    (hc : 0 < c) (hd : d ≤ 0) :
    CompactPositiveTimeSupport
      (fun z : SpaceTime ↦ a • f (c * z.1 + d, b • z.2)) := by
  have hsub : tsupport (fun z : SpaceTime ↦ a • f (c * z.1 + d, b • z.2)) ⊆
      (fun z : SpaceTime ↦ ((z.1 - d) / c, b⁻¹ • z.2)) '' tsupport f := by
    intro z hz
    have hz' : (c * z.1 + d, b • z.2) ∈ tsupport f :=
      tsupport_comp_subset_preimage f
        (((continuous_fst.const_mul c).add continuous_const).prodMk
          (continuous_snd.const_smul b))
        (tsupport_smul_subset_right (fun _ : SpaceTime ↦ a)
          (fun z ↦ f (c * z.1 + d, b • z.2)) hz)
    refine ⟨_, hz', Prod.ext ?_ (by simp [smul_smul, hb])⟩
    field_simp
    ring
  refine ⟨(hf.1.image (((continuous_fst.sub continuous_const).div_const c).prodMk
    (continuous_snd.const_smul b⁻¹))).of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  rintro _ hz
  obtain ⟨w, hw, rfl⟩ := hsub hz
  exact ⟨div_pos (sub_pos.mpr (hd.trans_lt (hf.2 hw).1)) hc, mem_univ _⟩

end NavierStokesR3.ProblemStatement

namespace NavierStokesR3.ViscosityScaling

open NavierStokes.ProblemStatement Set
open scoped ContDiff

/-- Spatial coordinate and amplitude change, with time left fixed. -/
def rescale {V : Type*} [SMul ℝ V] (a b : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ a • g (z.1, b • z.2)

/-- Rescaling in space preserves smoothness on any slab `times × ℝ³`. -/
private theorem rescale_smooth_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {times : Set ℝ} {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g (times ×ˢ univ))
    (a b : ℝ) : ContDiffOn ℝ ∞ (rescale a b g) (times ×ˢ univ) :=
  (hg.comp (contDiff_fst.prodMk (contDiff_snd.const_smul b)).contDiffOn
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)).const_smul a

/-- Rescaling in space preserves global smoothness. -/
private theorem rescale_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    ContDiff ℝ ∞ (rescale a b g) :=
  (hg.comp (contDiff_fst.prodMk (contDiff_snd.const_smul b))).const_smul a

/-- The time derivative of `a • g (t, b x)` is `a` times the original one at `b x`. -/
private theorem rescale_temporalDerivative (a b : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    temporalDerivative (rescale a b u) t x = a • temporalDerivative u t (b • x) := by
  unfold temporalDerivative rescale
  simp only [← Pi.smul_def, fderiv_const_smul_field]
  rfl

/-- The spatial derivative of `a • g (t, b x)` picks up the factor `a b`. -/
private theorem rescale_spatialDerivative (a b : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    spatialDerivative (rescale a b u) t x = (a * b) • spatialDerivative u t (b • x) := by
  unfold spatialDerivative rescale
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  rw [fderiv_comp_smul b (f := fun y : ℝ^3 ↦ u (t, y))]
  simp only [smul_smul]

/-- The divergence of a rescaled field picks up the factor `a b`. -/
theorem rescale_divergence (a b : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    spatialDivergence (rescale a b u) t x = (a * b) * spatialDivergence u t (b • x) := by
  simp [spatialDivergence, rescale_spatialDerivative, Finset.mul_sum]

/-- Advection of a rescaled field picks up the factor `a² b`. -/
theorem rescale_advection (a b : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    advection (rescale a b u) t x = (a ^ 2 * b) • advection u t (b • x) := by
  simp only [advection, rescale_spatialDerivative, rescale, smul_apply, map_smul,
    smul_smul]
  congr 1
  ring

/-- The pressure gradient of a rescaled field picks up the factor `a b`. -/
theorem rescale_gradient (a b : ℝ) (p : PressureField) (t : ℝ) (x : ℝ^3) :
    pressureGradient (rescale a b p) t x = (a * b) • pressureGradient p t (b • x) := by
  unfold pressureGradient rescale
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  rw [fderiv_comp_smul b (f := fun y : ℝ^3 ↦ p (t, y))]
  simp [smul_smul, Finset.smul_sum]

/-- The Laplacian of a rescaled field picks up the factor `a b²`. -/
theorem rescale_laplacian (a b : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    spatialLaplacian (rescale a b u) t x = (a * b ^ 2) • spatialLaplacian u t (b • x) := by
  simp only [spatialLaplacian, rescale_spatialDerivative, smul_apply]
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_comp_smul b (f := fun y : ℝ^3 ↦ spatialDerivative u t y (coordinateVector i))]
  simp only [smul_apply, smul_smul]
  congr 1
  ring

/-- Multiplying lengths and velocities by `a` multiplies viscosity by `a²`. -/
theorem rescale_residual (μ a : ℝ) (ha : a ≠ 0) (u : VelocityField)
    (p : PressureField) (t : ℝ) (x : ℝ^3) :
    ProblemStatement.navierStokesResidual (a ^ 2 * μ)
      (rescale a a⁻¹ u) (rescale (a ^ 2) a⁻¹ p) t x =
      a • ProblemStatement.navierStokesResidual μ u p t (a⁻¹ • x) := by
  have h1 : a ^ 2 * a⁻¹ = a := by field_simp
  have h2 : (a ^ 2 * μ) * (a * a⁻¹ ^ 2) = a * μ := by field_simp
  simp only [ProblemStatement.navierStokesResidual, rescale_temporalDerivative,
    rescale_advection, rescale_laplacian, rescale_gradient, smul_add, smul_sub,
    smul_smul, h1, h2]

/-- The rescaling `a • u (t, a⁻¹ x)` with `a > 0` preserves unbounded speed as `t ↑ 1`. -/
private theorem rescale_speed_unbounded {u : VelocityField} (hu : SpeedUnboundedAtOne u)
    {a : ℝ} (ha : 0 < a) : SpeedUnboundedAtOne (rescale a a⁻¹ u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu (M / a) (div_pos hM ha) δ hδ
  refine ⟨t, a • x, ht, hnear, ?_⟩
  simpa [rescale, ha.ne', norm_smul, Real.norm_of_nonneg ha.le, mul_comm] using
    (div_lt_iff₀ ha).mp hlarge

/-- The dilation `a • u (t, a⁻¹ x)`, `a² p (t, a⁻¹ x)` carries a candidate at viscosity `μ`
to one at viscosity `a² μ`, with support `a K`. -/
private theorem rescale_candidate {μ : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (h : ProblemStatement.CandidateProperties μ u p f K)
    {a : ℝ} (ha : 0 < a) :
    ProblemStatement.CandidateProperties (a ^ 2 * μ)
      (rescale a a⁻¹ u) (rescale (a ^ 2) a⁻¹ p) (rescale a a⁻¹ f)
      ((fun x : ℝ^3 ↦ a • x) '' K) := by
  refine {
    velocity_smooth := rescale_smooth_on h.velocity_smooth _ _
    pressure_smooth := rescale_smooth_on h.pressure_smooth _ _
    support_compact := h.support_compact.image (continuous_id.const_smul a)
    velocity_support := ?_
    pressure_support := ?_
    force_smooth := rescale_smooth h.force_smooth _ _
    force_support := by
      unfold rescale; simpa only [one_mul, add_zero] using
        h.force_support.affineScale a a⁻¹ 1 0 (inv_ne_zero ha.ne') one_pos le_rfl
    zero_initial_velocity := ?_
    divergence_free := ?_
    navier_stokes := ?_
    energy_bounded := h.energy_bounded.spatial_smul a a⁻¹ (inv_ne_zero ha.ne')
    speed_unbounded := rescale_speed_unbounded h.speed_unbounded ha
  }
  · intro t ht
    simpa only [rescale, inv_inv] using
      ProblemStatement.tsupport_spatialScale_subset (h.velocity_support t ht)
        a a⁻¹ (inv_ne_zero ha.ne')
  · intro t ht
    simpa only [rescale, inv_inv] using
      ProblemStatement.tsupport_spatialScale_subset (h.pressure_support t ht)
        (a ^ 2) a⁻¹ (inv_ne_zero ha.ne')
  · intro x
    simp only [rescale, h.zero_initial_velocity, smul_zero]
  · intro t ht x
    rw [rescale_divergence, h.divergence_free t ht, mul_zero]
  · intro t ht x
    rw [rescale_residual μ a ha.ne', h.navier_stokes t ht]
    rfl

/-- The same dilation carries a global solution at viscosity `μ` to one at `a² μ`. -/
def rescaleGlobalSolution {μ : ℝ} {f : VelocityField}
    (h : ProblemStatement.GlobalFiniteEnergySolution μ f) (a : ℝ) (ha : a ≠ 0) :
    ProblemStatement.GlobalFiniteEnergySolution (a ^ 2 * μ) (rescale a a⁻¹ f) := by
  refine {
    velocity := rescale a a⁻¹ h.velocity
    pressure := rescale (a ^ 2) a⁻¹ h.pressure
    velocity_smooth := rescale_smooth_on h.velocity_smooth _ _
    pressure_smooth := rescale_smooth_on h.pressure_smooth _ _
    zero_initial_velocity := ?_
    divergence_free := ?_
    navier_stokes := ?_
    energy_bounded := h.energy_bounded.spatial_smul a a⁻¹ (inv_ne_zero ha)
  }
  · intro x
    simp only [rescale, h.zero_initial_velocity, smul_zero]
  · intro t ht x
    rw [rescale_divergence, h.divergence_free t ht, mul_zero]
  · intro t ht x
    rw [rescale_residual μ a ha, h.navier_stokes t ht]
    rfl

/-- The velocity/force dilation appropriate for a positive target viscosity. -/
def scaledVelocity (ν : ℝ) (u : VelocityField) : VelocityField :=
  rescale (Real.sqrt ν) (Real.sqrt ν)⁻¹ u

/-- Pressure amplitude is the target viscosity. -/
def scaledPressure (ν : ℝ) (p : PressureField) : PressureField :=
  rescale ν (Real.sqrt ν)⁻¹ p

/-- Section 10.4: the rescaled candidate at viscosity `ν > 0`, still singular at time one
with force compactly supported in positive time. -/
theorem candidate_at_viscosity {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (h : ProblemStatement.CandidateProperties 1 u p f K)
    {ν : ℝ} (hν : 0 < ν) :
    ProblemStatement.CandidateProperties ν (scaledVelocity ν u) (scaledPressure ν p)
      (scaledVelocity ν f) ((fun x : ℝ^3 ↦ Real.sqrt ν • x) '' K) := by
  simpa only [scaledVelocity, scaledPressure, Real.sq_sqrt hν.le, mul_one] using
    rescale_candidate h (Real.sqrt_pos.mpr hν)

/-- A hypothetical global solution at viscosity `ν` for the transformed force
would give a global viscosity-one solution for the original force. -/
def normalizedGlobalSolution {ν : ℝ} (hν : 0 < ν) {f : VelocityField}
    (h : ProblemStatement.GlobalFiniteEnergySolution ν (scaledVelocity ν f)) :
    ProblemStatement.GlobalFiniteEnergySolution 1 f := by
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hcoef : (Real.sqrt ν)⁻¹ ^ 2 * ν = 1 := by grind
  have hforce : rescale (Real.sqrt ν)⁻¹ ((Real.sqrt ν)⁻¹)⁻¹ (scaledVelocity ν f) = f := by
    funext z
    simp [scaledVelocity, rescale, smul_smul, hs]
  simpa only [hcoef, hforce] using
    rescaleGlobalSolution h (Real.sqrt ν)⁻¹ (inv_ne_zero hs)

end NavierStokesR3.ViscosityScaling
