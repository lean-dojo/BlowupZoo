/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Candidate.ResidualLimits
import NavierStokes.Original.Iteration.Diagonal.DirectAngular

/-!
# Periodic assembly of a mixed curl and direct field

The velocity here is the curl of a potential `A` plus a direct angular field
`v`, as in the proof of Proposition 9.9 (Section 9.5).  The two parts are cut
off and periodized separately: `A` through the spatial potential cutoff and
`v` as a vector field, so no compactly supported potential for an arbitrary
angular mean is needed.  Near the plateau the cut and periodic fields agree
with the original ones, and at the origin the periodic velocity equals the
original velocity.  Given one-sided extensions and vanishing joint jets of
the original residual, the periodic residual has endpoint limits at every
point of the torus, jointly and locally uniformly, as required by Lemma 10.2.
The last result transfers blow-up of the axis speed to the periodic field.

## Main definitions

* `velocity`, `cutVelocity`, `periodicVelocity`: the uncut, cut and periodic velocities.
* `originalResidual`, `cutResidual`, `periodicResidual`: their residuals.
* `boundaryLimits`: the boundary tensors of the periodic residual.

## Main results

* `periodicVelocity_origin`: at the origin the periodic velocity equals the uncut velocity.
* `exists_candidate_force`: a smooth force satisfying `CandidateProperties`.

## Implementation notes

The paper completes the whole-space construction first and periodizes it in Corollary 10.6, after
rescaling the support into the cube `Q0`. Our spatial cutoff is already supported in one period
cube, so we periodize the cut fields before the endpoint analysis and obtain the limits of
Lemma 10.2 for the periodic residual directly.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 10.1: the localized fields (10.4); Lemma 10.2: the derivative limits
  (10.6); the proof of Corollary 10.6: the periodic sums.
-/

noncomputable section

namespace NavierStokes.MixedPeriodicAssembly

open ProblemStatement Set Filter
open scoped Topology ContDiff BigOperators

/-- The velocity `curl A + v`. -/
def velocity (A v : VelocityField) : VelocityField :=
  fun z ↦ SpatialCurl.spatialCurl A z + v z

/-- Spatial localization keeps every potential-cutoff derivative. -/
def cutVelocity (A v : VelocityField) : VelocityField :=
  fun z ↦ SpatialLocalization.cutVelocity A z + SpatialLocalization.cutPotential v z

/-- Periodize the cut potential and the cut direct field separately. -/
def periodicVelocity (A v : VelocityField) : VelocityField :=
  fun z ↦ SpatialLocalization.periodicVelocity A z +
    PeriodicLocalization.periodize (SpatialLocalization.cutPotential v) z

/-- The Navier–Stokes residual of the uncut mixed velocity with pressure `p`. -/
def originalResidual (A v : VelocityField) (p : PressureField) : VelocityField :=
  fun z ↦ navierStokesResidual (velocity A v) p z.1 z.2

/-- The Navier–Stokes residual of the cut velocity and cut pressure. -/
def cutResidual (A v : VelocityField) (p : PressureField) : VelocityField :=
  fun z ↦ navierStokesResidual (cutVelocity A v)
    (SpatialLocalization.cutPressure p) z.1 z.2

/-- The Navier–Stokes residual of the periodized velocity and pressure. -/
def periodicResidual (A v : VelocityField) (p : PressureField) : VelocityField :=
  fun z ↦ navierStokesResidual (periodicVelocity A v)
    (SpatialLocalization.periodicPressure p) z.1 z.2

/-- The periodic velocity is smooth wherever both inputs are smooth on the whole space. -/
private theorem periodicVelocity_smoothOn {A v : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set ℝ^3)))
    (hv : ContDiffOn ℝ ∞ v (times ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (periodicVelocity A v) (times ×ˢ (univ : Set ℝ^3)) :=
  (SpatialLocalization.periodicVelocity_smoothOn hA).add
    (PeriodicLocalization.contDiffOn_periodize (SpatialLocalization.cutPotential_supported v)
      ((SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul hv))

/-- The periodic velocity has unit spatial periods. -/
private theorem periodicVelocity_periodic (A v : VelocityField) (times : Set ℝ) :
    UnitSpatialPeriodsOn times (periodicVelocity A v) := by
  intro t ht x i
  simp only [periodicVelocity,
    SpatialLocalization.periodicVelocity_periodic A times t ht x i,
    PeriodicLocalization.unitSpatialPeriodsOn_periodize
      (SpatialLocalization.cutPotential v) times t ht x i]

/-- On the inner cube of half-width `1/4`, the periodic velocity agrees near each point with the cut
velocity. -/
private theorem periodicVelocity_eventuallyEq_cut (A v : VelocityField) {z : SpaceTime}
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicVelocity A v =ᶠ[𝓝 z] cutVelocity A v :=
  (SpatialLocalization.periodicVelocity_eventuallyEq_cut A hz).add
    (PeriodicLocalization.periodize_eventuallyEq
      (SpatialLocalization.cutPotential_supported v) hz)

/-- On the plateau, the cut velocity agrees near each point with the uncut velocity. -/
private theorem cutVelocity_eventuallyEq (A v : VelocityField) {z : SpaceTime}
    (hz : z.2 ∈ SpatialLocalization.plateau) :
    cutVelocity A v =ᶠ[𝓝 z] velocity A v :=
  (SpatialCurl.spatialCurl_eventuallyEq
    (SpatialLocalization.cutPotential_eventuallyEq A hz)).add
      (SpatialLocalization.cutPotential_eventuallyEq v hz)

/-- At the origin the periodic velocity equals the uncut velocity at every time. -/
theorem periodicVelocity_origin (A v : VelocityField) (t : ℝ) :
    periodicVelocity A v (t, 0) = velocity A v (t, 0) :=
  ((periodicVelocity_eventuallyEq_cut A v (z := (t, 0))
    (SpatialLocalization.plateau_subset_innerCube SpatialLocalization.zero_mem_plateau)).trans
      (cutVelocity_eventuallyEq A v SpatialLocalization.zero_mem_plateau)).self_of_nhds

/-- Spatial divergence is additive for fields differentiable in space at the point. -/
theorem spatialDivergence_add {u v : VelocityField} {t : ℝ} {x : ℝ^3}
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hv : DifferentiableAt ℝ (fun y ↦ v (t, y)) x) :
    spatialDivergence (fun z ↦ u z + v z) t x =
      spatialDivergence u t x + spatialDivergence v t x := by
  simp only [spatialDivergence, spatialDerivative, fderiv_fun_add hu hv,
    _root_.add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- The periodic velocity is divergence free when the cut direct field is. The divergence of the
periodized direct field is computed on one local copy at the nearest lattice representative. -/
private theorem periodicVelocity_divergence_free {A v : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set ℝ^3)))
    (hv : ContDiffOn ℝ ∞ v (times ×ˢ (univ : Set ℝ^3)))
    (hd : ∀ t ∈ times, ∀ x, spatialDivergence (SpatialLocalization.cutPotential v) t x = 0)
    {t : ℝ} (ht : t ∈ times) (x : ℝ^3) :
    spatialDivergence (periodicVelocity A v) t x = 0 := by
  have hleft := (SpatialLocalization.periodicVelocity_smoothOn hA).contDiff_prodMk_right ht
  have hright := ContDiffOn.contDiff_prodMk_right
    (PeriodicLocalization.contDiffOn_periodize (SpatialLocalization.cutPotential_supported v)
      ((SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul hv)) ht
  change spatialDivergence (fun z ↦ SpatialLocalization.periodicVelocity A z +
    PeriodicLocalization.periodize (SpatialLocalization.cutPotential v) z) t x = 0
  rw [spatialDivergence_add
    (hleft.differentiable (by simp) x) (hright.differentiable (by simp) x),
    SpatialLocalization.periodicVelocity_divergence_free hA ht x,
    zero_add]
  have hs := SpatialLocalization.cutPotential_supported v
  have hp : UnitSpatialPeriodsOn univ (fun z ↦ spatialDivergence
      (PeriodicLocalization.periodize (SpatialLocalization.cutPotential v)) z.1 z.2) := by
    intro t ht x i
    unfold spatialDivergence spatialDerivative
    have he := ResidualRegularity.space_fderiv_periods
      (PeriodicLocalization.unitSpatialPeriodsOn_periodize
        (SpatialLocalization.cutPotential v) univ)
      t ht x i
    dsimp only at he ⊢
    rw [he]
  rw [← ((CompactForceDecay.periodic_integerShift hp t
    (PeriodicResidualLimits.nearestIndex x)).sub_eq x)]
  exact (ResidualRegularity.spatialDivergence_congr (PeriodicLocalization.periodize_eventuallyEq hs
    (z := (t, PeriodicResidualLimits.representative x))
    (PeriodicResidualLimits.representative_mem_innerCube x))).trans (hd t ht _)

/-- The cut residual depends only on the germs of the potential, direct field and pressure. -/
private theorem cutResidual_eventuallyEq {A A' v v' : VelocityField} {p p' : PressureField}
    {z : SpaceTime} (hA : A =ᶠ[𝓝 z] A') (hv : v =ᶠ[𝓝 z] v') (hp : p =ᶠ[𝓝 z] p') :
    cutResidual A v p =ᶠ[𝓝 z] cutResidual A' v' p' := by
  have hAc : SpatialLocalization.cutPotential A =ᶠ[𝓝 z]
      SpatialLocalization.cutPotential A' := by
    filter_upwards [hA] with w hw
    simp only [SpatialLocalization.cutPotential, hw]
  have hvc : SpatialLocalization.cutPotential v =ᶠ[𝓝 z]
      SpatialLocalization.cutPotential v' := by
    filter_upwards [hv] with w hw
    simp only [SpatialLocalization.cutPotential, hw]
  have hpc : SpatialLocalization.cutPressure p =ᶠ[𝓝 z]
      SpatialLocalization.cutPressure p' := by
    filter_upwards [hp] with w hw
    simp only [SpatialLocalization.cutPressure, hw]
  exact ResidualRegularity.residual_eventuallyEq
    ((SpatialCurl.spatialCurl_eventuallyEq hAc).add hvc) hpc

/-- One-sided extensions of the potential, direct field and pressure give a one-sided extension
of the cut residual. -/
private def cutResidualExtension {A v : VelocityField} {p : PressureField} {x : ℝ^3}
    (eA : JointResidualLimits.OneSidedExtension A x)
    (ev : JointResidualLimits.OneSidedExtension v x)
    (ep : JointResidualLimits.OneSidedExtension p x) :
    JointResidualLimits.OneSidedExtension (cutResidual A v p) x where
  value := cutResidual eA.value ev.value ep.value
  domain := (eA.domain ∩ ev.domain) ∩ ep.domain
  isOpen := (eA.isOpen.inter ev.isOpen).inter ep.isOpen
  mem := ⟨⟨eA.mem, ev.mem⟩, ep.mem⟩
  smooth := by
    have hU := (eA.isOpen.inter ev.isOpen).inter ep.isOpen
    have hc : ContDiffOn ℝ ∞ (fun z : SpaceTime ↦ SpatialLocalization.spatialCutoff z.2)
        ((eA.domain ∩ ev.domain) ∩ ep.domain) :=
      (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn
    have hAc := hc.smul (eA.smooth.mono (fun _ h ↦ h.1.1))
    have hcurl : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity eA.value)
        ((eA.domain ∩ ev.domain) ∩ ep.domain) := fun z hz ↦
      (SpatialCurl.contDiffAt_spatialCurl (hAc.contDiffAt (hU.mem_nhds hz))
        (by simp)).contDiffWithinAt
    exact ResidualRegularity.contDiffOn_residual hU
      (hcurl.add (hc.smul (ev.smooth.mono (fun _ h ↦ h.1.2))))
      (hc.mul (ep.smooth.mono inter_subset_right))
  agrees := by
    intro z hz
    have hO := (((eA.isOpen.inter ev.isOpen).inter ep.isOpen).inter
      (SpacetimeEndpoint.openPast_isOpen 1))
    apply (cutResidual_eventuallyEq (z := z) ?_ ?_ ?_).self_of_nhds
    · filter_upwards [hO.mem_nhds hz] with w hw
      exact eA.agrees ⟨hw.1.1.1, hw.2⟩
    · filter_upwards [hO.mem_nhds hz] with w hw
      exact ev.agrees ⟨hw.1.1.2, hw.2⟩
    · filter_upwards [hO.mem_nhds hz] with w hw
      exact ep.agrees ⟨hw.1.2, hw.2⟩

/-- One-sided extensions of the inputs give one-sided extensions of the cut residual. -/
theorem cutResidual_awayExtensions {A v : VelocityField} {p : PressureField}
    (eA : JointResidualLimits.AwayExtensions A)
    (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p) :
    JointResidualLimits.AwayExtensions (cutResidual A v p) := by
  intro x hx
  exact ⟨cutResidualExtension (Classical.choice (eA x hx)) (Classical.choice (ev x hx))
    (Classical.choice (ep x hx))⟩

/-- Near time `1`, every jet of the periodic residual is the corresponding cut-residual jet at the
nearest lattice representative. -/
private theorem periodicResidual_jets_locally_cut (A v : VelocityField) (p : PressureField)
    (x : ℝ^3) (n : ℕ) :
    iteratedFDeriv ℝ n (periodicResidual A v p) =ᶠ[𝓝 ((1 : ℝ), x)]
      (fun z ↦ iteratedFDeriv ℝ n (cutResidual A v p)
        (z.1, z.2 - CompactForceDecay.integerShift (PeriodicResidualLimits.nearestIndex x))) := by
  have hp := CompactForceDecay.iteratedFDeriv_periods (show UnitSpatialPeriodsOn univ
    (periodicResidual A v p) from ResidualRegularity.residual_periods isOpen_univ
      (periodicVelocity_periodic A v univ) (SpatialLocalization.periodicPressure_periodic p univ)) n
  have hm : Continuous (fun z : SpaceTime ↦
      z.2 - CompactForceDecay.integerShift (PeriodicResidualLimits.nearestIndex x)) :=
    continuous_snd.sub continuous_const
  have he : ∀ᶠ z : SpaceTime in 𝓝 ((1 : ℝ), x),
      z.2 - CompactForceDecay.integerShift (PeriodicResidualLimits.nearestIndex x) ∈
        PeriodicLocalization.innerCube (1 / 4) :=
    hm.continuousAt.preimage_mem_nhds ((PeriodicLocalization.isOpen_innerCube _).mem_nhds
      (PeriodicResidualLimits.representative_mem_innerCube x))
  filter_upwards [he] with z hz
  rw [← (CompactForceDecay.periodic_integerShift hp z.1
    (PeriodicResidualLimits.nearestIndex x)).sub_eq z.2]
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ
    (ResidualRegularity.residual_eventuallyEq (periodicVelocity_eventuallyEq_cut A v hz)
      (SpatialLocalization.periodicPressure_eventuallyEq_cut p hz)) n).self_of_nhds

/-- The boundary tensors of the periodic residual: the boundary limits of the cut residual at the
nearest lattice representative of `x`. -/
def boundaryLimits (A v : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A)
    (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p) (x : ℝ^3) :
    FormalMultilinearSeries ℝ SpaceTime ℝ^3 :=
  JointResidualLimits.boundaryLimits (cutResidual A v p)
    (cutResidual_awayExtensions eA ev ep) (PeriodicResidualLimits.representative x)

/-- Every jet of the periodic residual converges locally uniformly in space to its endpoint limit as
`t` increases to `1`. The joint limit at `(1, x)` is the cut-residual limit at the nearest lattice
representative, and the cut residual inherits vanishing joint jets from the original residual on
the plateau. -/
private theorem boundaryLimits_locallyUniform {A v : VelocityField} {p : PressureField}
    (hz : JointResidualLimits.VanishingJointJets (originalResidual A v p))
    (eA : JointResidualLimits.AwayExtensions A)
    (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p) (n : ℕ) :
    TendstoLocallyUniformly (fun t x ↦ iteratedFDeriv ℝ n (periodicResidual A v p) (t, x))
      (fun x ↦ boundaryLimits A v p eA ev ep x n) (𝓝[<] (1 : ℝ)) := by
  have hcz : JointResidualLimits.VanishingJointJets (cutResidual A v p) := fun n ↦
    (hz n).congr' ((Filter.EventuallyEq.iteratedFDeriv ℝ
      (ResidualRegularity.residual_eventuallyEq (cutVelocity_eventuallyEq A v (z := (1, 0))
        SpatialLocalization.zero_mem_plateau)
        (SpatialLocalization.cutPressure_eventuallyEq p SpatialLocalization.zero_mem_plateau))
        n).filter_mono nhdsWithin_le_nhds).symm
  apply JointResidualLimits.locallyUniform_of_joint_limits
    (F := iteratedFDeriv ℝ n (periodicResidual A v p))
  intro x
  have hc := (JointResidualLimits.boundaryLimits_joint hcz (cutResidual_awayExtensions eA ev ep) n
    (PeriodicResidualLimits.representative x)).comp
      (PeriodicResidualLimits.spatial_sub_tendsto_past
        (CompactForceDecay.integerShift (PeriodicResidualLimits.nearestIndex x)) x)
  have hj : Tendsto (iteratedFDeriv ℝ n (periodicResidual A v p))
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x)) (𝓝 (boundaryLimits A v p eA ev ep x n)) :=
    hc.congr' ((periodicResidual_jets_locally_cut A v p x n).filter_mono nhdsWithin_le_nhds).symm
  simpa only [JointResidualLimits.past_filter] using hj

/-- If the uncut axis speed tends to infinity as `t` increases to `1`, the periodic velocity is
speed-unbounded at time `1`. -/
private theorem periodicVelocity_speed_unbounded {A v : VelocityField}
    (haxis : Tendsto (fun t : ℝ ↦ ‖velocity A v (t, 0)‖) (𝓝[<] 1) atTop) :
    SpeedUnboundedAtOne (periodicVelocity A v) := by
  have hb : Tendsto (fun t : ℝ ↦ ‖periodicVelocity A v (t, 0)‖) (𝓝[<] 1) atTop := by
    simpa only [periodicVelocity_origin] using haxis
  intro M _ δ hδ
  have hlow : Ioi (max 0 (1 - δ)) ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt (by norm_num) (by linarith)))
  have hlarge := hb.eventually (eventually_gt_atTop M)
  have hbefore : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hMt, hlo⟩ := (hbefore.and (hlarge.and hlow)).exists
  exact ⟨t, 0, ⟨(le_max_left _ _).trans_lt hlo, ht⟩,
    (le_max_right _ _).trans_lt hlo, hMt⟩

/-- The mixed periodic velocity and pressure have a smooth force satisfying
`CandidateProperties` whose jets at `t = 1` are `boundaryLimits`, given smoothness on `t < 1`,
one-sided extensions, vanishing joint jets of the original residual and blow-up of the axis
speed. -/
theorem exists_candidate_force {A v : VelocityField} {p : PressureField}
    (hA : ContDiffOn ℝ ∞ A (SpacetimeEndpoint.openPast 1))
    (hv : ContDiffOn ℝ ∞ v (SpacetimeEndpoint.openPast 1))
    (hp : ContDiffOn ℝ ∞ p (SpacetimeEndpoint.openPast 1))
    (hd : ∀ t < 1, ∀ x, spatialDivergence (SpatialLocalization.cutPotential v) t x = 0)
    (hz : JointResidualLimits.VanishingJointJets (originalResidual A v p))
    (eA : JointResidualLimits.AwayExtensions A)
    (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p)
    (haxis : Tendsto (fun t : ℝ ↦ ‖velocity A v (t, 0)‖) (𝓝[<] 1) atTop) :
    ∃ F : VelocityField,
      CandidateProperties (TimeLocalization.activatedVelocity (periodicVelocity A v))
        (TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure p)) F ∧
      ContDiff ℝ ∞ F ∧
      (∀ n : ℕ, ∀ x : ℝ^3,
        iteratedFDeriv ℝ n F (1, x) = boundaryLimits A v p eA ev ep x n) := by
  have hu : ContDiffOn ℝ ∞ (periodicVelocity A v) preSingularDomain :=
    periodicVelocity_smoothOn (hA.mono (fun _ h ↦ ⟨h.1.2, h.2⟩))
      (hv.mono (fun _ h ↦ ⟨h.1.2, h.2⟩))
  have hpc : ContDiffOn ℝ ∞ (SpatialLocalization.periodicPressure p) preSingularDomain :=
    SpatialLocalization.periodicPressure_smoothOn (hp.mono (fun _ h ↦ ⟨h.1.2, h.2⟩))
  let L := boundaryLimits A v p eA ev ep
  have hlim := boundaryLimits_locallyUniform hz eA ev ep
  refine ⟨CandidateFromLimits.force _ _ hu hpc L hlim, ?_,
    CandidateFromLimits.force_smooth _ _ hu hpc L hlim,
    CandidateFromLimits.force_boundary_jets _ _ hu hpc L hlim⟩
  apply CandidateFromLimits.candidate_properties _ _ hu hpc L hlim
    (periodicVelocity_periodic A v _) (SpatialLocalization.periodicPressure_periodic p _) ?_
    (periodicVelocity_speed_unbounded haxis)
  intro t ht x
  exact periodicVelocity_divergence_free hA hv hd ht.2 x

end NavierStokes.MixedPeriodicAssembly
