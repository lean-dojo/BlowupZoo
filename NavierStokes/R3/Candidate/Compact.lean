/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Candidate.ForceDecay
import NavierStokes.Iteration.Candidate.ResidualLimits

/-!
# The compact whole-space fields behind the periodic construction

Proposition 10.1 localizes the stage fields in space before periodizing them. Before
periodization, the cut potential, direct field and pressure agree with the periodic fields
near every point of the inner cube and vanish outside the support cylinder. A second, larger
cutoff `outerCutoff` applied to the smooth force gives a force on `ℝ³` with compact spatial
support. Since derivatives are local, the periodic equation, divergence condition and speed
blowup transfer to the compact fields (`of_periodic_local_model`).

## Main definitions

* `Properties`: the properties of the compact whole-space fields.
* `compactForce`: the force multiplied by the outer cutoff.

## Main results

* `of_periodic_local_model`: a compact candidate from its periodic local model.
* `of_localized_fields`: Proposition 10.1 before periodization.

## Implementation notes

The paper proves Lemmas 10.2 and 10.3 directly for the cut fields on `ℝ³`. We reuse the periodic
construction instead: its force (`MixedPeriodicAssembly.exists_candidate_force`) times
`outerCutoff` is the residual of the cut fields (`local_model_equation`), since `outerCutoff` is
one on the support cylinder and the cut fields agree with the periodic ones wherever it is nonzero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 10.1: Proposition 10.1 and equation (10.4).
-/

noncomputable section

namespace NavierStokes.R3CompactCandidate

open Set Filter ProblemStatement SpatialLocalization
open scoped ContDiff Topology

/-- The properties of the compact whole-space fields that are inherited from the periodic
candidate: smoothness, zero datum, incompressibility, the forced equation, and speed blowup. -/
structure Properties (u : VelocityField) (p : PressureField) (f : VelocityField) : Prop where
  /-- The candidate velocity is smooth on the presingular spacetime domain. -/
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  /-- The candidate pressure is smooth on the presingular spacetime domain. -/
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  /-- The candidate velocity vanishes pointwise at time zero. -/
  zero_initial_velocity : ∀ x, u (0, x) = 0
  /-- The candidate velocity is spatially divergence-free for `0 ≤ t < 1`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0
  /-- The forced Navier–Stokes equation holds pointwise for `0 < t < 1`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual u p t x = f (t, x)
  /-- The candidate speed is unbounded as time approaches one. -/
  speed_unbounded : SpeedUnboundedAtOne u

/-- The spatial cutoff dilated by two, equal to one on the support cylinder. -/
def outerCutoff (x : ℝ^3) : ℝ := spatialCutoff ((1 / 2 : ℝ) • x)

/-- The support cylinder dilated by two, outside which `outerCutoff` vanishes. -/
def outerSupport : Set ℝ^3 := (fun x : ℝ^3 ↦ (2 : ℝ) • x) '' supportCylinder

/-- The dilated support cylinder is compact. -/
theorem outerSupport_compact : IsCompact outerSupport :=
  isCompact_supportCylinder.image (by fun_prop)

/-- The outer cutoff equals one on the support cylinder. -/
private theorem outerCutoff_one {x : ℝ^3} (hx : x ∈ supportCylinder) : outerCutoff x = 1 := by
  have hr := hx.1
  have hz := hx.2
  change radialSquare x ≤ 1 / 16 at hr
  have hrad : |16 * radialSquare ((1 / 2 : ℝ) • x)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (radialSquare_nonneg _))]
    simp only [radialSquare, PiLp.smul_apply, smul_eq_mul] at hr ⊢
    nlinarith
  have hax : |4 * ((1 / 2 : ℝ) • x) 2| ≤ 1 / 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
    norm_num
    linarith
  exact congrArg₂ (· * ·) (SmoothCutoffs.cutoff_one_of_abs_le hrad)
    (SmoothCutoffs.cutoff_one_of_abs_le hax) |>.trans (one_mul 1)

/-- The outer cutoff is supported in the inner cube. -/
private theorem outerCutoff_ne_zero_inner {x : ℝ^3} (hx : outerCutoff x ≠ 0) :
    x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  have hm : (1 / 2 : ℝ) • x ∈ supportCylinder := spatialCutoff_support_subset hx
  intro i
  have hb := supportCylinder_coordinate_bound hm i
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul] at hb
  norm_num at hb
  change |x i| < 1 - 1 / 4
  linarith

/-- The support cylinder lies in the inner cube. -/
private theorem supportCylinder_inner {x : ℝ^3} (hx : x ∈ supportCylinder) :
    x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  have hb := supportCylinder_coordinate_bound hx i
  change |x i| < 1 - 1 / 4
  linarith

/-- The force multiplied by the outer cutoff. -/
def compactForce (f : VelocityField) : VelocityField := fun z ↦ outerCutoff z.2 • f z

/-- The cut force is smooth when the force is. -/
theorem compactForce_smooth {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (compactForce f) :=
  ((spatialCutoff_contDiff.comp (by fun_prop) : ContDiff ℝ ∞ outerCutoff).comp
    contDiff_snd).smul hf

/-- At every time the cut force vanishes off the dilated cylinder. -/
theorem compactForce_eq_zero (f : VelocityField) (t : ℝ) {x : ℝ^3} (hx : x ∉ outerSupport) :
    compactForce f (t, x) = 0 := by
  have h : outerCutoff x = 0 := by
    by_contra h
    exact hx ⟨(1 / 2 : ℝ) • x, spatialCutoff_support_subset h, by simp [smul_smul]⟩
  simp [compactForce, h]

/-- A field vanishing off the closed support cylinder vanishes near every point off it. -/
private theorem eventually_zero_outside {V : Type*} [Zero V] {g : SpaceTime → V}
    (hg : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    {z : SpaceTime} (hz : z.2 ∉ supportCylinder) : g =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  have hn : {z : SpaceTime | z.2 ∉ supportCylinder} ∈ 𝓝 z :=
    (isClosed_supportCylinder.isOpen_compl.preimage continuous_snd).mem_nhds hz
  filter_upwards [hn] with y hy
  exact hg y.1 y.2 hy

/-- A field vanishing off the support cylinder and locally equal on the inner cube to a smooth
field is smooth. -/
private theorem local_model_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g G : SpaceTime → V} (hG : ContDiffOn ℝ ∞ G preSingularDomain)
    (hs : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
      G =ᶠ[𝓝 z] g) : ContDiffOn ℝ ∞ g preSingularDomain := by
  intro z hz
  by_cases hx : z.2 ∈ supportCylinder
  · exact (hG z hz).congr_of_eventuallyEq
      ((he z (supportCylinder_inner hx)).symm.filter_mono nhdsWithin_le_nhds)
      (he z (supportCylinder_inner hx)).self_of_nhds.symm
  · exact contDiffWithinAt_const.congr_of_eventuallyEq
      ((eventually_zero_outside hs hx).filter_mono nhdsWithin_le_nhds) (hs z.1 z.2 hx)

/-- A field vanishing off the support cylinder and locally equal on the inner cube to a
divergence-free field is divergence-free. -/
private theorem local_model_divergence {u U : VelocityField}
    (hs : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
      U =ᶠ[𝓝 z] u) {t : ℝ}
    (hd : ∀ x, spatialDivergence U t x = 0) : ∀ x, spatialDivergence u t x = 0 := by
  intro x
  by_cases hx : x ∈ supportCylinder
  · unfold spatialDivergence spatialDerivative
    rw [ResidualRegularity.space_fderiv_congr (he (t, x) (supportCylinder_inner hx)).symm]
    exact hd x
  · unfold spatialDivergence spatialDerivative
    rw [ResidualRegularity.space_fderiv_congr (eventually_zero_outside hs (z := (t, x)) hx)]
    simp

/-- Fields vanishing off the support cylinder and locally equal on the inner cube to a solution
with force `f` solve the equation with force `compactForce f`. -/
private theorem local_model_equation {u U : VelocityField} {p P : PressureField} {f : VelocityField}
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p)
    {t : ℝ} (hNS : ∀ x, navierStokesResidual U P t x = f (t, x)) :
    ∀ x, navierStokesResidual u p t x = compactForce f (t, x) := by
  intro x
  by_cases hx : x ∈ supportCylinder
  · have hi := supportCylinder_inner hx
    rw [← ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi), hNS]
    simp [compactForce, outerCutoff_one hx]
  · have hzero := ResidualRegularity.residual_eq_zero_of_eventually_zero
      (eventually_zero_outside hu (z := (t, x)) hx)
      (eventually_zero_outside hp (z := (t, x)) hx)
    rw [hzero]
    by_cases hχ : outerCutoff x = 0
    · simp [compactForce, hχ]
    · have hi := outerCutoff_ne_zero_inner hχ
      have he := ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi)
      rw [hNS, hzero] at he
      simp [compactForce, he]

/-- A field locally equal on the inner cube to a periodic field of unbounded speed has
unbounded speed. -/
private theorem local_model_unbounded {u U : VelocityField}
    (hper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) U)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hb : SpeedUnboundedAtOne U) : SpeedUnboundedAtOne u := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hb M hM δ hδ
  let y := PeriodicResidualLimits.representative x
  have hperiods : UnitSpatialPeriodsOn univ (fun z : SpaceTime ↦ U (t, z.2)) :=
    fun _ _ z i ↦ hper t ⟨ht.1.le, ht.2⟩ z i
  have heq : U (t, y) = U (t, x) :=
    (CompactForceDecay.periodic_integerShift hperiods t
      (PeriodicResidualLimits.nearestIndex x)).sub_eq x
  have hlocal : U (t, y) = u (t, y) :=
    (he (t, y) (PeriodicResidualLimits.representative_mem_innerCube x)).self_of_nhds
  exact ⟨t, y, ht, hnear, by rwa [← hlocal, heq]⟩

/-- Extract a compact whole-space candidate from its periodic local model. -/
theorem of_periodic_local_model {u U : VelocityField} {p P : PressureField} {f : VelocityField}
    (h : CandidateProperties U P f)
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p) :
    Properties u p (compactForce f) := by
  refine ⟨local_model_smooth h.velocity_smooth hu heu,
    local_model_smooth h.pressure_smooth hp hep, ?_,
    fun t ht ↦ local_model_divergence hu heu (h.divergence_free t ht),
    fun t ht ↦ local_model_equation hu hp heu hep (h.navier_stokes t ht),
    local_model_unbounded h.velocity_periodic heu h.speed_unbounded⟩
  intro x
  by_cases hx : x ∈ supportCylinder
  · rw [← (heu (0, x) (supportCylinder_inner hx)).self_of_nhds]
    exact h.zero_initial_velocity x
  · exact hu 0 x hx

/-- The compact velocity: the time-activated sum of the cut curl field and the cut direct field. -/
def velocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z ↦ cutVelocity A z + cutPotential B z)

/-- The compact pressure: the time-activated cut pressure. -/
def pressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (cutPressure P)

/-- The periodic velocity: the time-activated periodization of both parts of `velocity`. -/
def periodicVelocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z ↦ SpatialLocalization.periodicVelocity A z +
    PeriodicLocalization.periodize (cutPotential B) z)

/-- The periodic pressure: the time-activated periodized pressure. -/
def periodicPressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure P)

/-- The compact velocity vanishes off the support cylinder. -/
theorem velocity_supported (A B : VelocityField) (t : ℝ) (x : ℝ^3)
    (hx : x ∉ supportCylinder) : velocity A B (t, x) = 0 := by
  have hv : cutVelocity A (t, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ cutVelocity A (t, y))
      (fun hm ↦ hx (cutVelocity_tsupport A t hm))
  have hc : spatialCutoff x = 0 := by
    by_contra hn
    exact hx (spatialCutoff_support_subset hn)
  simp [velocity, TimeLocalization.activatedVelocity, cutPotential, hv, hc]

/-- The compact pressure vanishes off the support cylinder. -/
theorem pressure_supported (P : PressureField) (t : ℝ) (x : ℝ^3)
    (hx : x ∉ supportCylinder) : pressure P (t, x) = 0 := by
  have hc : spatialCutoff x = 0 := by
    by_contra hn
    exact hx (spatialCutoff_support_subset hn)
  simp [pressure, TimeLocalization.activatedPressure, cutPressure, hc]

/-- Proposition 10.1 before periodization: the cut stage fields form a compact whole-space
candidate with force `compactForce f`. -/
theorem of_localized_fields {A B : VelocityField} {P : PressureField} {f : VelocityField}
    (h : CandidateProperties (periodicVelocity A B) (periodicPressure P) f) :
    Properties (velocity A B) (pressure P) (compactForce f) := by
  refine of_periodic_local_model h (velocity_supported A B) (pressure_supported P)
    (fun z hz ↦ ?_) fun z hz ↦ ?_
  · filter_upwards [(SpatialLocalization.periodicVelocity_eventuallyEq_cut A hz).add
      (PeriodicLocalization.periodize_eventuallyEq (cutPotential_supported B) hz)] with w hw
    change SmoothCutoffs.timeSwitch w.1 • _ = SmoothCutoffs.timeSwitch w.1 • _
    exact congrArg (SmoothCutoffs.timeSwitch w.1 • ·) hw
  · filter_upwards [SpatialLocalization.periodicPressure_eventuallyEq_cut P hz] with w hw
    exact congrArg (fun p : ℝ ↦ SmoothCutoffs.timeSwitch w.1 * p) hw

end NavierStokes.R3CompactCandidate
