/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Bounds.Excluded
import NavierStokes.Original.Actual.Base.Residual
import NavierStokes.Iteration.Endpoint.BaseError
import NavierStokes.Base.Slow.Base.Endpoint
import NavierStokes.Original.Actual.Primary.Bounds
import NavierStokes.Original.Actual.Primary.Dynamics
import NavierStokes.Original.Iteration.Localization.GaussianCoverage
import NavierStokes.Original.Actual.Primary.Covariance
import NavierStokes.Original.Actual.Initial.Mean.Basic
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Original.Actual.Primary.PhaseJetBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Excluded errors of the initialized state

Section 9.2 keeps, besides the residual, a list of errors that are carried along the iteration
rather than corrected: the residual of the fixed base, the Gaussian tails cut off from the
primary pulses (Section 7.4) and the aliases created by the gauge mean updates. Each of them has
all powers of decay for the initialized state of Proposition 9.5. The base error is the
normalized residual of the fixed slow base, continued smoothly through the regular endpoint
coordinates (`baseErrorContinuation`); all its derivatives are `O(ε^α)` for every `α`
(`normalizedBase_prefix`). The Gaussian error is the fast derivative of the Gaussian cutoff
times the attached primary solution; its Gaussian decay in the clock variable beats every
power, uniformly over the growing label set (`gaussianCoefficient_all_gains`). Both aliases have
all gains as well (`initialAlias_all_gains`).

## Main definitions

* `normalizedBase`: the base error in band `n` in slow coordinates, normalized by
  `Q_n^{2A + 1/2}`.
* `chartGaussian`: the excluded Gaussian error of a label on the full chart.

## Main results

* `normalizedBase_prefix`: the normalized base error has every power of decay.
* `gaussianCoefficient_all_gains`: the harmonics of the Gaussian error lie uniformly in every
  class, as the Gaussian error itself does.
* `initialAlias_all_gains`: the initialization alias lies in every class.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.2: the flat term with the base error `E_B` of (5.41) and the pulse-cutoff tails;
  Section 7.4: the cutoff residual (7.40), with physical derivatives `O(q^N)` for every `N`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.SelectedSignedGeometry (Native)

noncomputable section

namespace NavierStokes.SelectedInitialExcluded

open Set Filter Function WeightedClasses ProblemStatement
open scoped Topology ContDiff BigOperators

section BaseContinuation

/-- The stress force built from two profiles smooth at the profile point of `z` is smooth at `z`,
provided the radial energy is positive. -/
private theorem stressForce_contDiffAt {f g : SimilarityProfile.PhysicalProfile}
    {z : SpaceTime}
    (hf : ContDiffAt ℝ ∞ f (AxisymmetricFields.profilePoint z.1 z.2))
    (hg : ContDiffAt ℝ ∞ g (AxisymmetricFields.profilePoint z.1 z.2))
    (hr : 0 < AxisymmetricFields.radialEnergy z.2) :
    ContDiffAt ℝ ∞ (BaseResidual.stressForce f g) z := by
  have radialDivergence_contDiffAt {f : SimilarityProfile.PhysicalProfile}
      {p : SimilarityProfile.PhysicalPoint} (hf : ContDiffAt ℝ ∞ f p)
      (hs : 0 < p.2.1) (k : ℝ) :
      ContDiffAt ℝ ∞ (LeadingStress.radialDivergence k f) p := by
    have hr : ContDiffAt ℝ ∞ (fun p : SimilarityProfile.PhysicalPoint ↦
        Real.sqrt (2 * p.2.1)) p :=
      (contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity)
    have hd : ContDiffAt ℝ ∞ (SimilarityProfile.partialS f) p :=
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (hr.mul hd).add ((contDiffAt_const.mul hf).div hr (by positivity))
  have hp := AxisymmetricFields.contDiff_profilePoint.contDiffAt (x := z) (n := ∞)
  have hR : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦
      Real.sqrt (2 * AxisymmetricFields.radialEnergy z.2)) z :=
    (contDiffAt_const.mul (AxisymmetricFields.contDiff_radialEnergy.contDiffAt.comp z
      contDiffAt_snd)).sqrt (mul_pos two_pos hr).ne'
  have hf' := (radialDivergence_contDiffAt hf hr 2).comp z hp
  have hg' := (radialDivergence_contDiffAt hg hr 1).comp z hp
  have hx (i : Fin 3) : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦ z.2 i) z :=
    (AxisymmetricFields.projection i).contDiff.contDiffAt.comp z contDiffAt_snd
  exact (((hx 1).div hR (by positivity)).mul hf').smul contDiffAt_const |>.add
    (((((hx 0).neg).div hR (by positivity)).mul hf').smul contDiffAt_const) |>.add
      (hg'.neg.smul contDiffAt_const)

/-- The open set of Cartesian endpoint coordinates with positive radial energy, on which the base
error has a smooth continuation. -/
noncomputable def continuationDomain (h : ℝ) : Set SpaceTime :=
  EndpointCoordinates.cartesianDomain h ∩ {z | 0 < AxisymmetricFields.radialEnergy z.2}

/-- The continuation domain is open. -/
private theorem continuationDomain_open (h : ℝ) : IsOpen (continuationDomain h) :=
  (EndpointCoordinates.cartesianDomain_open h).inter
    (isOpen_lt continuous_const ((AxisymmetricFields.contDiff_radialEnergy (n := 0)).continuous.comp
      continuous_snd))

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- The residual of the fixed base continued through the regular endpoint coordinates: the
Navier-Stokes residual of the extended velocity and pressure minus the stress force of the extended
profiles, with the original profiles and scale schedule. -/
noncomputable def baseErrorContinuation : SpaceTime → ℝ^3 :=
  let a := AnnularSlowBase.scales H v upper B
  let d := AnnularSlowBase.coefficients H v
  fun z ↦ navierStokesResidual
    (SlowBaseEndpoint.velocityExtension a F.data.h W.axis.normalization d)
    (SlowBaseEndpoint.pressureExtension a F.data.h W.axis.normalization d) z.1 z.2 -
      BaseResidual.stressForce
        (SlowBaseEndpoint.profileExtension a F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2)
          (SlowBorelBase.bundleComponent W.axis.normalization d 3))
        (SlowBaseEndpoint.profileExtension a F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2)
          (SlowBorelBase.bundleComponent W.axis.normalization d 4)) z

/-- The continued base error is smooth on the continuation domain. -/
private theorem baseErrorContinuation_smooth :
    ContDiffOn ℝ ∞ (baseErrorContinuation H v upper B) (continuationDomain F.data.h) := by
  have ha := AnnularSlowBase.scales_strictMono H v upper B
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hu := SlowBaseEndpoint.velocityExtension_smoothOn ha F.data.h_pos F.data.h_lt_half
    hd W.axis.normalization
  have hp := SlowBaseEndpoint.pressureExtension_smoothOn ha F.data.h_pos F.data.h_lt_half
    hd W.axis.normalization
  have hres := ResidualRegularity.contDiffOn_residual (continuationDomain_open F.data.h)
    (hu.mono inter_subset_left) (hp.mono inter_subset_left)
  apply hres.sub
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact stressForce_contDiffAt
    (SlowBaseEndpoint.profileExtension_smoothAt ha F.data.h_pos F.data.h_lt_half
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 3) _ hz.1)
    (SlowBaseEndpoint.profileExtension_smoothAt ha F.data.h_pos F.data.h_lt_half
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 4) _ hz.1) hz.2

/-- Before the terminal time the continued base error is the base error. -/
private theorem baseErrorContinuation_eq {z : SpaceTime} (hz : z.1 < 1) :
    baseErrorContinuation H v upper B z = AnnularSlowBase.error H v upper B z := by
  have stressForce_congr {f g f' g' : SimilarityProfile.PhysicalProfile}
      {z : SpaceTime}
      (hf : f =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)] f')
      (hg : g =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)] g') :
      BaseResidual.stressForce f g z = BaseResidual.stressForce f' g' z := by
    simp only [BaseResidual.stressForce, SlowResidualMatching.tangentialStressForce,
      LeadingStress.radialDivergence, SimilarityProfile.partialS,
      hf.self_of_nhds, hg.self_of_nhds, hf.fderiv_eq, hg.fderiv_eq]
  have hu := SlowBaseEndpoint.velocityExtension_eventuallyEq
    (AnnularSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half W.axis.normalization
    (AnnularSlowBase.coefficients H v) hz
  have hp := SlowBaseEndpoint.pressureExtension_eventuallyEq
    (AnnularSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half W.axis.normalization
    (AnnularSlowBase.coefficients H v) hz
  have hres := ResidualRegularity.residual_congr hu hp
  have ht := SlowBaseEndpoint.profileExtension_eventuallyEq
    (AnnularSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half
    (-CoordinateAlgebra.A F.data.h - 1 / 2)
    (SlowBorelBase.bundleComponent W.axis.normalization (AnnularSlowBase.coefficients H v) 3)
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz
  have hax := SlowBaseEndpoint.profileExtension_eventuallyEq
    (AnnularSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half
    (-CoordinateAlgebra.A F.data.h - 1 / 2)
    (SlowBorelBase.bundleComponent W.axis.normalization (AnnularSlowBase.coefficients H v) 4)
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz
  exact congrArg₂ (· - ·) hres (stressForce_congr ht hax)

end BaseContinuation

section CompactNativeGeometry

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

/-- A compact set containing the native slow region: a closed ball cut by a radius lower bound, `T ≥
0` and the inequality `q_lo ≤ T + s² max(1, q_hi)^{2h}`. The last inequality keeps it away from the
point where time and the axial variable vanish together. -/
noncomputable def closedSlowSet : Set Slow :=
  Metric.closedBall 0 (BaseContextAssembly.geometryBound W U) ∩
    {p | BaseContextAssembly.geometryRadius W U ≤ p.1 ∧ 0 ≤ p.2.2 ∧
      U.qlo ≤ p.2.2 + p.2.1 ^ 2 * (max 1 U.qhi) ^ (2 * F.data.h)}

/-- The slow carrier of the region lies in the closed slow set. -/
private theorem slowCarrier_subset_closedSlowSet :
    BaseContextAssembly.slowCarrier W U ⊆ closedSlowSet W U := by
  intro p hp
  have hg := BaseContextAssembly.native_geometry W U ℕ
  have hT := hg.time 0 p hp
  have hq := U.q_mem (p.2.2, p.2.1)
    ((BaseContextAssembly.nativeStrip_mem W U _).mp hp).1
  have hs := SimilarityCoordinates.coordinateQ_spec U.coord_pos U.coord_lt_one
    (p := (p.2.2, p.2.1)) hT
  have hpow := Real.rpow_le_rpow hs.1.le (hq.2.trans (le_max_right (1 : ℝ) U.qhi))
    U.coord_pos.le
  refine ⟨?_, hg.radius 0 p hp, hT.le, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hg.bounded 0 p hp
  · have hm := mul_le_mul_of_nonneg_left hpow (sq_nonneg p.2.1)
    dsimp only [SimilarityCoordinates.forwardScalar] at hs
    linarith [hq.1, hs.2]

/-- The linear part of the band point map at scale `Q`: time `-Q T`, radius `sqrt(Q) X` and axial
coordinate `Q^D s`. -/
noncomputable def bandLinear (h Q : ℝ) : Slow →L[ℝ] SpaceTime :=
  ((-Q) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (AxisymmetricResidual.packDerivative
      ((Real.sqrt Q) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0
      ((Q ^ CoordinateAlgebra.D h) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The band point map is its linear part plus the terminal point `(1, 0)`. -/
private theorem bandPoint_affine (h Q : ℝ) (p : Slow) :
    BaseChartJets.bandPoint h Q p = bandLinear h Q p + (1, 0) := by
  apply Prod.ext
  · change 1 - Q * p.2.2 = -Q * p.2.2 + 1
    ring
  · ext i
    fin_cases i <;>
      simp [BaseChartJets.bandPoint, bandLinear, AxisymmetricResidual.packDerivative,
          coordinateVector]

/-- The band point map is smooth. -/
private theorem bandPoint_smooth (h Q : ℝ) : ContDiff ℝ ∞ (BaseChartJets.bandPoint h Q) := by
  have he : BaseChartJets.bandPoint h Q = fun p ↦ bandLinear h Q p + (1, 0) :=
    funext (bandPoint_affine h Q)
  rw [he]
  exact (bandLinear h Q).contDiff.add contDiff_const

/-- For `Q > 0`, the band point map sends the closed slow set into the continuation domain. -/
private theorem bandPoint_closed_mem {Q : ℝ} (hQ : 0 < Q) {p : Slow}
    (hp : p ∈ closedSlowSet W U) :
    BaseChartJets.bandPoint F.data.h Q p ∈ continuationDomain F.data.h := by
  have hr : 0 < p.1 := (BaseContextAssembly.geometryRadius_pos W U).trans_le hp.2.1
  constructor
  · rcases eq_or_lt_of_le hp.2.2.1 with hT | hT
    · have hz : (BaseChartJets.bandPoint F.data.h Q p).2 2 ≠ 0 := by
        change Q ^ CoordinateAlgebra.D F.data.h * p.2.1 ≠ 0
        refine mul_ne_zero (Real.rpow_pos_of_pos hQ _).ne' fun hz ↦ ?_
        have hsep := hp.2.2.2
        rw [← hT, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hsep
        exact (not_le_of_gt U.qlo_pos) hsep
      have ht : (BaseChartJets.bandPoint F.data.h Q p).1 = 1 := by
        simp only [BaseChartJets.bandPoint, ← hT, mul_zero, sub_zero]
      rw [← Prod.eta (BaseChartJets.bandPoint F.data.h Q p), ht]
      exact EndpointCoordinates.cartesian_endpoint_mem F.data.h_lt_half hz
    · exact EndpointCoordinates.past_mem_domain F.data.h_pos F.data.h_lt_half
        (BaseChartJets.bandPoint_time (h := F.data.h) hQ hT)
  · change 0 < ((Real.sqrt Q * p.1) ^ 2 + 0 ^ 2) / 2
    positivity

end CompactNativeGeometry

section PhysicalBaseJets

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

/-- For `0 < Q ≤ 1` and `D ≥ 0`, the linear part of the band point map has operator norm at most
`4`. -/
private theorem bandLinear_bound {h Q : ℝ} (hQ : 0 < Q) (hQone : Q ≤ 1)
    (hD : 0 ≤ CoordinateAlgebra.D h) : ‖bandLinear h Q‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  have hs : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hsone : Real.sqrt Q ≤ 1 := Real.sqrt_le_one.mpr hQone
  have hd : 0 ≤ Q ^ CoordinateAlgebra.D h := Real.rpow_nonneg hQ.le _
  have hdone : Q ^ CoordinateAlgebra.D h ≤ 1 := Real.rpow_le_one hQ.le hQone hD
  have hT : |Q * p.2.2| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_pos hQ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hQone).trans
      ((norm_snd_le p.2).trans (norm_snd_le p))
  have hR : |Real.sqrt Q * p.1| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsone).trans (norm_fst_le p)
  have hZ : |Q ^ CoordinateAlgebra.D h * p.2.1| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hdone).trans
      ((norm_fst_le p.2).trans (norm_snd_le p))
  change max ‖-Q * p.2.2‖ ‖AxisymmetricResidual.pack
    (Real.sqrt Q * p.1) 0 (Q ^ CoordinateAlgebra.D h * p.2.1)‖ ≤ _
  apply max_le
  · have hn : ‖-Q * p.2.2‖ = |Q * p.2.2| := by simp [Real.norm_eq_abs, abs_mul]
    rw [hn]
    linarith [norm_nonneg p]
  · have hh := (PiLp.norm_le_sum_norm (AxisymmetricResidual.pack (Real.sqrt Q * p.1) 0
      (Q ^ CoordinateAlgebra.D h * p.2.1))).trans_eq (Fin.sum_univ_three _)
    simp only [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
      AxisymmetricResidual.pack_two, norm_zero, add_zero, Real.norm_eq_abs] at hh
    linarith [norm_nonneg p]

/-- The filter of band points `bandPoint(Q_n, p)` with `n → ∞` and `p` in the slow carrier. -/
noncomputable def nativeApproachFilter : Filter SpaceTime :=
  Filter.map (fun p : ℕ × Slow ↦ BaseChartJets.bandPoint F.data.h (ChartScales.Q p.1) p.2)
    (atTop ×ˢ 𝓟 (BaseContextAssembly.slowCarrier W U))

/-- At band points of the slow carrier, the similarity variable `q` satisfies `0 < q ≤ Q_n q_hi`. -/
private theorem nativeApproach_q_bound {n : ℕ} {p : Slow}
    (hp : p ∈ BaseContextAssembly.slowCarrier W U) :
    0 < (SlowBorelBase.cartesianChart F.data.h
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ∧
    (SlowBorelBase.cartesianChart F.data.h
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ≤ ChartScales.Q n * U.qhi := by
  have ht := (BaseContextAssembly.native_geometry W U ℕ).time 0 p hp
  rw [BaseChartJets.bandPoint_chart F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n) ht]
  have hq := U.q_mem (p.2.2, p.2.1)
    ((BaseContextAssembly.nativeStrip_mem W U _).mp hp).1
  have he : (BaseChartJets.normalizedCoordinates F.data.h p).1 =
      SimilarityCoordinates.coordinateQ (2 * F.data.h) (p.2.2, p.2.1) := by
    rw [BaseChartJets.normalizedCoordinates_eq]
    rfl
  change 0 < ChartScales.Q n * (BaseChartJets.normalizedCoordinates F.data.h p).1 ∧
    ChartScales.Q n * (BaseChartJets.normalizedCoordinates F.data.h p).1 ≤ ChartScales.Q n * U.qhi
  rw [he]
  exact ⟨mul_pos (ChartScales.Q_pos n) (U.qlo_pos.trans_le hq.1),
    mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos n).le⟩

/-- The native band points approach the terminal point in the sense of
`BaseResidual.PhysicalApproach`, inside the active right cone. -/
private noncomputable def nativeApproach : BaseResidual.PhysicalApproach
    (nativeApproachFilter W U) F.data.h 0
      (NominalConeAssembly.activeRight W) where
  carrier := Metric.closedBall 0 (1 + 4 * BaseContextAssembly.geometryBound W U)
  compact := isCompact_closedBall _ _
  in_carrier := by
    rw [nativeApproachFilter, Filter.eventually_map, Filter.eventually_prod_principal_iff]
    exact Filter.Eventually.of_forall (fun n p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, bandPoint_affine]
      have hD : 0 ≤ CoordinateAlgebra.D F.data.h := by
        unfold CoordinateAlgebra.D; linarith [F.data.h_lt_half]
      have hb := (bandLinear_bound (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hD)
      have hn := (BaseContextAssembly.native_geometry W U ℕ).bounded 0 p hp
      have he := (bandLinear F.data.h (ChartScales.Q n)).le_opNorm p
      calc
        _ ≤ ‖bandLinear F.data.h (ChartScales.Q n) p‖ + ‖((1 : ℝ), (0 : ℝ^3))‖ := norm_add_le _ _
        _ ≤ 4 * ‖p‖ + 1 := by
          have hx := he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
          simpa using add_le_add_left hx 1
        _ ≤ _ := by linarith)
  past := by
    rw [nativeApproachFilter, Filter.eventually_map, Filter.eventually_prod_principal_iff]
    exact Filter.Eventually.of_forall (fun n p hp ↦
      BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp))
  radial := by
    rw [nativeApproachFilter, Filter.eventually_map, Filter.eventually_prod_principal_iff]
    exact Filter.Eventually.of_forall (fun n p hp ↦ by
      rw [BaseChartJets.bandPoint_chart F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp)]
      exact ⟨(NominalConeAssembly.activeLeft_pos W).le.trans
          ((BaseContextAssembly.native_geometry W U ℕ).x_range 0 p hp).1.le,
        ((BaseContextAssembly.native_geometry W U ℕ).x_range 0 p hp).2.le⟩)
  scale := by
    rw [nativeApproachFilter, tendsto_map'_iff]
    have hupper : Tendsto (fun p : ℕ × Slow ↦ ChartScales.Q p.1 * U.qhi)
        (atTop ×ˢ 𝓟 (BaseContextAssembly.slowCarrier W U)) (𝓝 0) := by
      have hQ : Tendsto ChartScales.Q atTop (𝓝 0) := by
        simpa only [ChartScales.epsilon, Real.rpow_zero, Real.rpow_one, one_mul] using
          ChartScales.slow_power_epsilon_tendsto_zero (h := 1) (by norm_num) 0 1 (by norm_num)
      simpa only [zero_mul, Function.comp_def] using (hQ.mul_const U.qhi).comp tendsto_fst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · rw [Filter.eventually_prod_principal_iff]
      exact Filter.Eventually.of_forall (fun n p hp ↦ (nativeApproach_q_bound W U hp).1.le)
    · rw [Filter.eventually_prod_principal_iff]
      exact Filter.Eventually.of_forall (fun n p hp ↦ (nativeApproach_q_bound W U hp).2)

variable (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- For each derivative order `m` and each `r ≥ 0`, the `m`-th derivative of the base error at band
points of the slow carrier is eventually `O(Q_n^r)`. -/
private theorem physical_error_eventual (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p ∈ BaseContextAssembly.slowCarrier W U,
      ‖iteratedFDeriv ℝ m (AnnularSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  obtain ⟨C, hC, hb⟩ := AnnularSlowBase.error_jetRate H v upper B (nativeApproach W U)
    (le_max_right _ _) m r hr
  rw [nativeApproachFilter, Filter.eventually_map, Filter.eventually_prod_principal_iff] at hb
  refine ⟨C * (max 1 U.qhi) ^ r,
      mul_nonneg hC (Real.rpow_nonneg (le_max_left _ _ |>.trans' zero_le_one) _), ?_⟩
  filter_upwards [hb] with n hn
  intro p hp
  have hq := nativeApproach_q_bound W U (n := n) hp
  have hbig : (SlowBorelBase.cartesianChart F.data.h
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ≤
        ChartScales.Q n * max 1 U.qhi :=
    hq.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (ChartScales.Q_pos n).le)
  calc
    _ ≤ C * (SlowBorelBase.cartesianChart F.data.h
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ^ r := hn p hp
    _ ≤ C * (ChartScales.Q n * max 1 U.qhi) ^ r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.1.le hbig hr) hC
    _ = _ := by rw [Real.mul_rpow (ChartScales.Q_pos n).le (by positivity)]; ring

/-- For each fixed band `n` and derivative order `m`, the `m`-th derivative of the base error is
bounded on the band points of the slow carrier. The fixed bands reach the terminal boundary away
from the axis, and the bound comes from the compact closed slow set and the continuation. -/
private theorem physical_error_fixed (n m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ BaseContextAssembly.slowCarrier W U,
      ‖iteratedFDeriv ℝ m (AnnularSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C := by
  let K := BaseChartJets.bandPoint F.data.h (ChartScales.Q n) '' closedSlowSet W U
  have hK : IsCompact K := by
    refine ((isCompact_closedBall _ _).inter_right ?_).image (bandPoint_smooth _ _).continuous
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd.snd).inter
        (isClosed_le continuous_const
          (continuous_snd.snd.add ((continuous_snd.fst.pow 2).mul continuous_const))))
  have hKU : K ⊆ continuationDomain F.data.h := by
    rintro _ ⟨p, hp, rfl⟩
    exact bandPoint_closed_mem W U (ChartScales.Q_pos n) hp
  obtain ⟨C, hC, hb⟩ := JetBounds.compact_jet_bound (continuationDomain_open F.data.h)
    (baseErrorContinuation_smooth H v upper B) hK hKU m
  refine ⟨C, hC, fun p hp ↦ ?_⟩
  have hg : baseErrorContinuation H v upper B
      =ᶠ[𝓝 (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)]
      AnnularSlowBase.error H v upper B := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp))] with y hy
    exact baseErrorContinuation_eq H v upper B hy
  have he := Filter.EventuallyEq.iteratedFDeriv ℝ hg m
  rw [← he.self_of_nhds]
  exact hb m le_rfl _ ⟨p, slowCarrier_subset_closedSlowSet W U hp, rfl⟩

/-- For each derivative order `m` and each `r ≥ 0`, the `m`-th derivative of the base error at band
points of the slow carrier is `O(Q_n^r)` uniformly in `n`. -/
private theorem physical_error_jet_bound (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U →
      ‖iteratedFDeriv ℝ m (AnnularSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  classical
  obtain ⟨C, hC, hb⟩ := physical_error_eventual W U H v upper B m r hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  choose A hA hAb using fun n ↦ physical_error_fixed W U H v upper B n m
  let D := ∑ n ∈ Finset.range N, A n / ChartScales.Q n ^ r
  have hterm (n : ℕ) : 0 ≤ A n / ChartScales.Q n ^ r :=
    div_nonneg (zero_le_one.trans (hA n)) (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le
  have hD : 0 ≤ D := Finset.sum_nonneg (fun n _ ↦ hterm n)
  refine ⟨C + D, add_nonneg hC hD, fun n p hp ↦ ?_⟩
  have hq : 0 < ChartScales.Q n ^ r := Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  by_cases hn : N ≤ n
  · exact (hN n hn p hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hq.le)
  · have hAn : A n / ChartScales.Q n ^ r ≤ D :=
      Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_range.mpr (lt_of_not_ge hn))
    have hm := mul_le_mul_of_nonneg_right (hAn.trans (le_add_of_nonneg_left hC)) hq.le
    rw [div_mul_cancel₀ _ hq.ne'] at hm
    exact (hAb n p hp).trans hm

/-- The bound `physical_error_jet_bound` holds uniformly for all derivative orders up to `m`. -/
private theorem physical_error_prefix_bound (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (AnnularSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  classical
  choose A hA hAb using fun j ↦ physical_error_jet_bound W U H v upper B j r hr
  refine ⟨∑ j ∈ Finset.range (m + 1), A j, Finset.sum_nonneg (fun j _ ↦ hA j), ?_⟩
  intro n p hp j hj
  exact (hAb j n p hp).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_range.mpr (by omega)))
      (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le)

end PhysicalBaseJets

section NormalizedBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

/-- The base error in band `n`, pulled back to slow coordinates and normalized by
`Q_n^{2A + 1/2}`. -/
noncomputable def normalizedBase (n : ℕ) (p : Slow) : ℝ^3 :=
  ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) •
    AnnularSlowBase.error H v upper B (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)

/-- The normalized base error is smooth on the slow carrier. -/
theorem normalizedBase_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (normalizedBase H v upper B n) (BaseContextAssembly.slowCarrier W U) := by
  apply contDiffOn_const.fun_smul
  apply (AnnularSlowBase.error_smooth H v upper B).comp (bandPoint_smooth _ _).contDiffOn
  intro p hp
  exact ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
    ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp), Set.mem_univ _⟩

/-- For every `α`, all derivatives of the normalized base error up to order `m` are `O(ε_n^α)` on
the slow carrier. -/
theorem normalizedBase_prefix (alpha : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (normalizedBase H v upper B n) p‖ ≤
        C * ChartScales.epsilon F.data.h n ^ alpha := by
  let a := 2 * CoordinateAlgebra.A F.data.h + 1 / 2
  let r := max 0 (F.data.h * alpha - a)
  have hr : 0 ≤ r := le_max_left _ _
  have hexp : F.data.h * alpha ≤ a + r := by grind
  obtain ⟨C, hC, hb⟩ := physical_error_prefix_bound W U H v upper B m r hr
  refine ⟨C * 4 ^ m, mul_nonneg hC (by positivity), fun n p hp j hj ↦ ?_⟩
  have ht := (BaseContextAssembly.native_geometry W U ℕ).time 0 p hp
  have he : ContDiffAt ℝ ∞
      (fun p ↦ AnnularSlowBase.error H v upper B
          (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p :=
    ((AnnularSlowBase.error_smooth H v upper B).contDiffAt
      (BaseResidual.past_isOpen.mem_nhds
        ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n) ht,
            Set.mem_univ _⟩)).comp p
      (bandPoint_smooth _ _).contDiffAt
  have hcomp := PhaseJetBounds.norm_jet_comp_affine BaseResidual.past_isOpen
    (AnnularSlowBase.error_smooth H v upper B) (bandLinear F.data.h (ChartScales.Q n)) (1, 0)
    (x := p) (by simpa only [← bandPoint_affine] using
      (show BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p ∈ BaseResidual.past from
        ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n) ht, Set.mem_univ _⟩)) j
  simp only [← bandPoint_affine] at hcomp
  have hD : 0 ≤ CoordinateAlgebra.D F.data.h := by
    unfold CoordinateAlgebra.D; linarith [F.data.h_lt_half]
  have hnorm : ‖bandLinear F.data.h (ChartScales.Q n)‖ ^ j ≤ 4 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (bandLinear_bound (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hD) j).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj)
  change ‖iteratedFDeriv ℝ j (fun p ↦ ChartScales.Q n ^ a •
    AnnularSlowBase.error H v upper B (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  have hnsmul := norm_smul (ChartScales.Q n ^ a : ℝ)
    (iteratedFDeriv ℝ j (fun p ↦ AnnularSlowBase.error H v upper B
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p)
  rw [hnsmul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (ChartScales.Q_pos n) a).le]
  calc
    _ ≤ ChartScales.Q n ^ a *
        (‖iteratedFDeriv ℝ j (AnnularSlowBase.error H v upper B)
          (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ *
            ‖bandLinear F.data.h (ChartScales.Q n)‖ ^ j) :=
      mul_le_mul_of_nonneg_left hcomp (Real.rpow_pos_of_pos (ChartScales.Q_pos n) a).le
    _ ≤ ChartScales.Q n ^ a * (C * ChartScales.Q n ^ r * 4 ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hb n p hp j hj) hnorm (by positivity)
        (mul_nonneg hC (Real.rpow_pos_of_pos (ChartScales.Q_pos n) r).le))
        (Real.rpow_pos_of_pos (ChartScales.Q_pos n) a).le
    _ = (C * 4 ^ m) * ChartScales.Q n ^ (a + r) := by
      rw [Real.rpow_add (ChartScales.Q_pos n) a r]; ring
    _ ≤ (C * 4 ^ m) * ChartScales.epsilon F.data.h n ^ alpha := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (by positivity))
      rw [ChartScales.epsilon, ← Real.rpow_mul (ChartScales.Q_pos n).le]
      exact Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hexp

/-- On the slice `θ = 0`, the stored base error is the normalized base error in slow coordinates. -/
theorem baseError_zero_angle (n : ℕ) (x : BaseContextAssembly.Point) (i : Fin 3) :
    SelectedBaseResidual.baseError H v upper B n (x, 0) i =
      normalizedBase H v upper B n (BaseContextAssembly.slowCoordinates x) i := by
  simp only [SelectedBaseResidual.baseError, SelectedBaseResidual.errorAtScale, neg_zero,
    SelectedBaseResidual.physicalPoint_zero_angle, CylindricalResidual.frame_apply,
    Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add, normalizedBase,
    BaseContextAssembly.physicalPoint, PiLp.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> simp

end NormalizedBase

section NativeGaussianBounds

open CorrectionInitialization PrimaryCopyBounds PhaseJetBounds LocalizedWaveBounds
open SelectedPrimaryBounds

variable {B N0 : ℕ}

/-- The retained Gaussian error in native coordinates: the fast (clock) derivative of the Gaussian
cutoff times the complexified attached primary velocity. -/
noncomputable def nativeGaussian (l : SignedLabel B N0) (x : Native) :
    HarmonicCalculus.ComplexVector :=
  fderiv ℝ (SelectedPrimary.gaussian l.2) x (0, (0, 1)) •
    CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 x)

/-- The native Gaussian error vanishes outside the core of the clock window. -/
private theorem mem_core_of_nativeGaussian_ne_zero (l : SignedLabel B N0) (x : Native)
    (hx : nativeGaussian l x ≠ 0) : x.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
  apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 x
  exact fun hz ↦ hx (by simp only [nativeGaussian, hz, map_zero, smul_zero])

/-- The band scale control of the native strip for Gaussian flatness, with power `h`. -/
private noncomputable def nativeBandScales : GaussianTailFlat.BandScaleControl nativeStrip where
  power := SelectedPrimary.h
  epsilon_eq := fun _ ↦ rfl

/-- The lower bound `2 r / 25` for the Gaussian length per unit slow scale, with `r` the slot
radius. -/
noncomputable def gaussianLengthLower : ℝ := 2 * SelectedPrimary.slots.radius / 25

/-- The Gaussian length lower bound is positive. -/
theorem gaussianLengthLower_pos : 0 < gaussianLengthLower := by
  unfold gaussianLengthLower
  exact div_pos (mul_pos (by norm_num) SelectedPrimary.slots.radius_pos) (by norm_num)

/-- For bands near a label, the clock length of the label is at least
`gaussianLengthLower · S_n`. -/
theorem gaussianLength_near (l : SignedLabel B N0) (n : ℕ) (hn : Near l n) :
    gaussianLengthLower * ChartScales.S n ≤ (SelectedPrimary.phases B N0 0).L l.2 := by
  have hs := SelectedSignedGeometry.S_window_le
    (show 1 ≤ BaseChartJets.cellBand
        l.2 by have := label_large l; exact Nat.le_trans (by norm_num) this)
    (near_distance hn).1
  have hl := (ChartScales.slotLength_bounds SelectedPrimary.slots.radius SelectedPrimary.h
    SelectedPrimary.slots.radius_pos.le SelectedPrimary.outgoing.data.h_pos.le (label_large l)).1
  change 2 * SelectedPrimary.slots.radius * ChartScales.S (BaseChartJets.cellBand l.2) ≤
    ChartScales.slotLength SelectedPrimary.slots.radius SelectedPrimary.h
        (BaseChartJets.cellBand l.2) at hl
  change _ ≤ ChartScales.slotLength SelectedPrimary.slots.radius SelectedPrimary.h
      (BaseChartJets.cellBand l.2)
  unfold gaussianLengthLower
  nlinarith [mul_le_mul_of_nonneg_left hs SelectedPrimary.slots.radius_pos.le]

/-- The clock length used for the Gaussian estimate: the label's clock length, raised to at least
`gaussianLengthLower · S_n`. Outside the active band window the copied field vanishes, so the
maximum only makes the bookkeeping total. -/
noncomputable def gaussianLength (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  max ((SelectedPrimary.phases B N0 0).L l.2) (gaussianLengthLower * ChartScales.S n)

/-- The Gaussian length is positive. -/
theorem gaussianLength_pos (l : SignedLabel B N0) (n : ℕ) : 0 < gaussianLength l n :=
  ((SelectedPrimary.phases B N0 0).L_pos l.2).trans_le (le_max_left _ _)

/-- For bands near a label, the Gaussian length is the label's clock length. -/
theorem gaussianLength_eq (l : SignedLabel B N0) (n : ℕ) (hn : Near l n) :
    gaussianLength l n = (SelectedPrimary.phases B N0 0).L l.2 :=
  max_eq_left (gaussianLength_near l n hn)

/-- The Gaussian decay rate of the prepared primary choice. -/
noncomputable def gaussianRate (B N0 : ℕ) : ℝ :=
  SelectedGaussianCoverage.gaussianRate (SelectedPrimary.choice B N0).prepared.M⁻¹
    (SelectedPrimary.choice B N0).prepared.u

/-- The Gaussian decay rate is positive. -/
theorem gaussianRate_pos (B N0 : ℕ) : 0 < gaussianRate B N0 :=
  SelectedGaussianCoverage.prepared_gaussian_rate_pos SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared

/-- On the clock interval `[0, L]`, the pulse envelope is at most `exp(-c (v/L - 1/2)² L)` with `c`
the Gaussian rate. -/
theorem nativeEnvelope_gaussian (l : SignedLabel B N0) {v : ℝ}
    (hv : v ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.2)) :
    pulseEnvelope l v ≤ Real.exp (-gaussianRate B N0 *
      (v / ((SelectedPrimary.phases B N0 0).L l.2) - 1 / 2) ^ 2 *
        ((SelectedPrimary.phases B N0 0).L l.2)) := by
  have hl := SelectedGaussianCoverage.prepared_lambda_lower SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
    SelectedPrimary.slots.radius_pos l.1 l.2
  have hrate := SelectedGaussianCoverage.gaussianRate_mono
    (SelectedPrimary.choice B N0).prepared.u_pos hl
  have hb := SelectedGaussianCoverage.referenceP_scaled_bound
    (u := (SelectedPrimary.phases B N0 l.1).u l.2)
    ((SelectedPrimary.phases B N0 l.1).lam_pos l.2)
    ((SelectedPrimary.phases B N0 l.1).L_pos l.2) (by norm_num : (0 : ℝ) < 1)
    (show v ∈ Icc 0 (((SelectedPrimary.phases B N0 l.1).L l.2) / 1) by
      simpa only [div_one, SelectedPrimary.length_sign l.1 l.2] using hv)
  simp only [one_mul, div_one, mul_one, SelectedPrimary.length_sign l.1 l.2] at hb
  exact hb.trans (Real.exp_le_exp.mpr (by
    have hL := ((SelectedPrimary.phases B N0 0).L_pos l.2).le
    change SelectedGaussianCoverage.gaussianRate (SelectedPrimary.choice B N0).prepared.M⁻¹
      (SelectedPrimary.choice B N0).prepared.u ≤
      SelectedGaussianCoverage.gaussianRate ((SelectedPrimary.phases B N0 l.1).lam l.2)
        ((SelectedPrimary.phases B N0 l.1).u l.2) at hrate
    unfold gaussianRate
    nlinarith [mul_le_mul_of_nonneg_right hrate
      (mul_nonneg (sq_nonneg (v / ((SelectedPrimary.phases B N0 0).L l.2) - 1 / 2)) hL)]))

/-- The copied Gaussian errors have local jets of every order `β`, uniformly over the labels and
before restoring the angular carrier. The moving edge factor stays `sqrt(ζ)` at every exponent. -/
private theorem copiedGaussian_all_gains (a β : ℝ) :
    PeriodizedWaveBounds.UniformLocalJets nativeStrip
      (fun _ _ x ↦ Real.sqrt (nativeStrip.zeta x)) β
      (fun l : SignedLabel B N0 ↦ (copyCells l).carrier)
      (copied a nativeGaussian) := by
  have nativeGaussian_zero_plateau (l : SignedLabel B N0) {x : Native}
      (hx : |x.2.2 / ((SelectedPrimary.phases B N0 0).L l.2) - 1 / 2| < 1 / 5) :
      nativeGaussian l =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hc : ContinuousAt (fun z : Native ↦ z.2.2 / ((SelectedPrimary.phases B N0 0).L l.2)) x :=
      continuousAt_snd.snd.div_const _
    have he : SelectedPrimary.gaussian l.2 =ᶠ[𝓝 x] fun _ ↦ 1 := by
      exact (GaussianTailFlat.profile_eventually_one hx).comp_tendsto hc.tendsto
    have hd : fderiv ℝ (SelectedPrimary.gaussian l.2) =ᶠ[𝓝 x]
        fderiv ℝ (fun _ : Native ↦ (1 : ℝ)) := he.fderiv
    filter_upwards [hd] with z hz
    simp only [nativeGaussian, hz, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_smul]
  let K : ℕ → SignedLabel B N0 × TorusInverse.Frequency → Set Native :=
    fun n i ↦ {x | Near i.1 n ∧ x ∈ (copyCells i.1).carrier n i.2}
  have hj := copied_uniformLocalJets (a := a) (B := B) (N0 := N0)
    (complex_velocity_native_jets.polynomial_smul (gaussian_polynomial.directional (0, (0, 1))))
  have hlocal : LocalWave nativeStrip K (fun n i x ↦ envelope i.1 n x) (1 / 2)
      (fun n i ↦ copied a nativeGaussian i.1 n i.2) := by
    refine ⟨fun n i x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg i.1 n x),
      fun n i x hx hi ↦ hj.smooth i.1 n i.2 x hx hi.2, ?_⟩
    intro m
    obtain ⟨C, hC, p, hb⟩ := hj.bounds m
    exact ⟨C, hC, p, fun n i x hx hi j hj ↦ hb i.1 n i.2 x hx hi.2 j hj⟩
  have hflat := SelectedGaussianCoverage.indexed_gaussian_weighted_all_gains hlocal nativeBandScales
    (fun n i x ↦ (copyPoint i.1 n i.2 x).2.2 / ((SelectedPrimary.phases B N0 0).L i.1.2))
    (fun n i ↦ gaussianLength i.1 n) (fun n i ↦ gaussianLength_pos i.1 n)
    gaussianLengthLower gaussianLengthLower_pos (fun _ _ ↦ le_max_right _ _)
    (gaussianRate_pos B N0)
    (fun n i x _ hi ↦ by
      rw [gaussianLength_eq i.1 n hi.1, envelope_copy i.1 n i.2 hi.2]
      exact nativeEnvelope_gaussian i.1 hi.2.2)
    (fun n i x _ _ hm ↦ by
      have hz := (nativeGaussian_zero_plateau i.1 hm).comp_tendsto
        (copyPoint_smooth i.1 n i.2).continuous.continuousAt.tendsto
      filter_upwards [hz] with y hy
      change nativeGaussian i.1 (copyPoint i.1 n i.2 y) = 0 at hy
      simp only [copied, hy, smul_zero, ite_self]) β
  have hlarge : LocalClass nativeStrip
      (fun n (i : SignedLabel B N0 × TorusInverse.Frequency) ↦ (copyCells i.1).carrier n i.2)
      (fun _ _ x ↦ Real.sqrt (nativeStrip.zeta x)) β
      (fun n i ↦ copied a nativeGaussian i.1 n i.2) := by
    apply hflat.enlarge
    intro n i x _ hi
    by_cases hn : Near i.1 n
    · exact Or.inl ⟨hn, hi⟩
    · exact Or.inr (Filter.Eventually.of_forall (fun _ ↦ ite_eq_right hn))
  exact hlarge.to_uniformLocalJets

/-- The periodized Gaussian errors lie uniformly in every class of order `β` with edge factor
`sqrt(ζ)`. -/
private theorem periodizedGaussian_all_gains (a β : ℝ) :
    LabelSumBounds.UniformClass nativeStrip (fun _ _ x ↦ Real.sqrt (nativeStrip.zeta x)) β
      (periodized a (nativeGaussian (B := B) (N0 := N0))) := by
  apply PeriodizedWaveBounds.copySum_uniformClass copyCells
    (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
  · intro l n k x hx
    by_cases hn : Near l n
    · have hf : nativeGaussian l (copyPoint l n k x) ≠ 0 := by
        exact fun hz ↦ hx (by simp only [copied, ite_eq_left hn, hz, smul_zero])
      exact mem_core_of_nativeGaussian_ne_zero l _ hf
    · exact (hx (by simp only [copied, ite_eq_right hn])).elim
  · exact copiedGaussian_all_gains a β

end NativeGaussianBounds

section InitialLabelSupport

open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-- The broad carrier of a label in band `n`: points of the common torus lift whose native slow
point and torus coordinate lie in the Gaussian source core of the label. It does not depend on the
harmonic index. -/
noncomputable def labelCarrier (l : SignedLabel B N0) (n : ℕ) : Set Point :=
  {x | ∃ k : TorusInverse.Frequency,
    (SelectedPrimary.nativeSlow l.2 (SelectedPrimary.toAbsolute n x),
      (SelectedPrimary.geometry l.1 l.2).coordinates k (SelectedPrimary.toAbsolute n x).2) ∈
      SelectedGaussianCoverage.sourceMaskCore SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared l.2}

/-- The label carrier is closed. -/
theorem labelCarrier_closed (l : SignedLabel B N0) (n : ℕ) : IsClosed (labelCarrier l n) := by
  let q : Point → Native := fun x ↦
    (SelectedPrimary.nativeSlow l.2 (SelectedPrimary.toAbsolute n x),
        (SelectedPrimary.toAbsolute n x).2)
  have hq : Continuous q :=
    (((SelectedPrimary.nativeSlow_smooth l.2).comp
        (SelectedPrimary.toAbsolute_smooth n)).continuous).prodMk
      (SelectedPrimary.toAbsolute_smooth n).continuous.snd
  have he : labelCarrier l n = q ⁻¹' SelectedGaussianCoverage.sourceRegion
      (SelectedGaussianCoverage.slowMaskCore SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared l.2)
      (SelectedPrimary.geometry l.1 l.2) SelectedPrimary.slots.radius
      (ChartScales.slotLength SelectedPrimary.slots.radius SelectedPrimary.h
          (BaseChartJets.cellBand l.2)) 1 := by
    ext x
    simp only [labelCarrier, Set.mem_ofPred_eq, mem_preimage, SelectedGaussianCoverage.sourceRegion,
      mem_inter_iff, SelectedGaussianCoverage.sourceMaskCore, mem_prod,
      HarmonicSourceSupport.nativeUnion, mem_iUnion, PeriodizedWaveBounds.nativeCell, q]
    exact exists_and_left
  rw [he]
  exact (SelectedGaussianCoverage.sourceRegion_closed
    (SelectedGaussianCoverage.slowMaskCore_closed SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.2) _ _ _ _).preimage hq

end InitialLabelSupport

section GaussianIdentification

open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-- The Gaussian error in chart `n`: the excluded slot error of the chart cutoff and chart amplitude
along the common fast direction. -/
noncomputable def chartGaussian (l : SignedLabel B N0) :
    ℕ → SelectedPrimary.FullPoint → HarmonicCalculus.ComplexVector :=
  LinearWaveBounds.excludedSlotError
      (PrimaryResidualClass.directions (SelectedPrimary.commonContext B))
    (SelectedPrimary.chartCutoff l.1 l.2) (SelectedPrimary.chartCoefficients l.1 l.2).amplitude 0

/-- Near a point whose copy lies in the clock core, the chart cutoff is the Gaussian cutoff at the
copy point. -/
theorem chartCutoff_germ (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {x : SelectedPrimary.FullPoint}
    (hc : (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∈
      (SelectedPrimary.clockWindow l.2).core) :
    SelectedPrimary.chartCutoff l.1 l.2 n =ᶠ[𝓝 x]
      fun y ↦ SelectedPrimary.gaussian l.2 (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k y) := by
  have he := PeriodicPhaseAssembly.periodicClock_germ (SelectedPrimary.geometry l.1 l.2)
    (SelectedPrimary.clockWindow l.2) (SelectedPrimary.clockWindow_injective l.1 l.2) k
    (z := SelectedPrimaryDynamics.coefficientPoint l.2 n x) hc
  filter_upwards [(SelectedPrimaryDynamics.coefficientPoint_smooth l.2
      n).continuous.continuousAt.eventually he]
    with y hy
  dsimp only [SelectedPrimaryDynamics.coefficientPoint] at hy
  change GaussianTailFlat.profile (_ / _) = GaussianTailFlat.profile (_ / _)
  rw [hy]
  rfl

/-- Near a point whose copy lies in the clock core, the chart Gaussian error is the coefficient
scale of order `2A + 1/2` times the native Gaussian error at the copy point. -/
private theorem chartGaussian_germ (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {x : SelectedPrimary.FullPoint}
    (hc : (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∈
      (SelectedPrimary.clockWindow l.2).core) :
    chartGaussian l n =ᶠ[𝓝 x] fun y ↦
      coefficientScale (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) l n •
        nativeGaussian l (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k y) := by
  have fast_nativeGaussian (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
      (x : SelectedPrimary.FullPoint) :
      fderiv ℝ (fun y ↦ SelectedPrimary.gaussian l.2
          (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k y)) x
        ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).fastField n x) =
          SelectedPrimaryDynamics.clockScale l.2 n *
            fderiv ℝ (SelectedPrimary.gaussian l.2)
                (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k x) (0, (0, 1)) := by
    change fderiv ℝ (SelectedPrimary.gaussian l.2 ∘ SelectedPrimaryDynamics.copyPoint l.1 l.2 n k) x
        _ = _
    rw [fderiv_comp x
        ((show ContDiff ℝ ∞
        (SelectedPrimary.gaussian l.2) from GaussianTailFlat.profile_contDiff.comp
      (contDiff_snd.snd.div_const _)).differentiable (by simp)).differentiableAt
      (SelectedPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k x).differentiableAt,
      ContinuousLinearMap.comp_apply,
          (SelectedPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k x).fderiv,
      SelectedPrimaryDynamics.copyLinear_fast]
    have he : (0, (0, SelectedPrimaryDynamics.clockScale l.2 n)) =
        SelectedPrimaryDynamics.clockScale l.2 n • ((0, (0, 1)) : Native) := by ext <;> simp
    rw [he, map_smul, smul_eq_mul]
  have gaussianScale_eq (l : SignedLabel B N0) (n : ℕ) :
      SelectedPrimaryDynamics.clockScale l.2 n * SelectedPrimaryDynamics.velocityScale l.2 n =
        coefficientScale (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) l n := by
    unfold SelectedPrimaryDynamics.clockScale SelectedPrimaryDynamics.velocityScale
      coefficientScale PhysicalParticularWave.ratioPower
    rw [div_mul_div_comm, ← Real.rpow_add (ChartScales.Q_pos n),
      ← Real.rpow_add (ChartScales.Q_pos (BaseChartJets.cellBand l.2))]
    have he : 1 + SelectedPrimary.h + CoordinateAlgebra.A SelectedPrimary.h =
        2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2 := by unfold CoordinateAlgebra.A; ring
    rw [he]
  have hd : fderiv ℝ (SelectedPrimary.chartCutoff l.1 l.2 n) =ᶠ[𝓝 x]
      fderiv ℝ (fun y ↦ SelectedPrimary.gaussian l.2
          (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k y)) :=
    (chartCutoff_germ l n k hc).fderiv
  filter_upwards [hd, SelectedPrimaryDynamics.amplitude_germ l.1 l.2 n k hc] with y hy ha
  simp only [chartGaussian, LinearWaveBounds.excludedSlotError,
      LinearWaveBounds.GraphDirections.fastDerivative,
    LinearWaveBounds.GraphDirections.fastField, HarmonicCalculus.along, Pi.zero_apply, smul_zero,
    add_zero, hy, ha]
  change fderiv ℝ
      (fun y ↦ SelectedPrimary.gaussian l.2 (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k y)) y
    ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).fastField n y) •
      (SelectedPrimaryDynamics.velocityScale l.2 n • _) = _
  rw [fast_nativeGaussian]
  simp only [nativeGaussian, smul_smul]
  rw [mul_right_comm, gaussianScale_eq]

/-- Near a point with no copy in the clock core, the chart Gaussian error vanishes. -/
private theorem chartGaussian_zero_no_copy (l : SignedLabel B N0) (n : ℕ)
    {x : SelectedPrimary.FullPoint} (hc : ∀ k : TorusInverse.Frequency,
      (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∉
        (SelectedPrimary.clockWindow l.2).core) :
    chartGaussian l n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(SelectedPrimaryDynamics.coefficient_zero_germs l.1 l.2 n hc).1] with y hy
  simp only [chartGaussian, LinearWaveBounds.excludedSlotError, hy, Pi.zero_apply, smul_zero,
      add_zero]

/-- On the native strip, the periodized native Gaussian error equals the chart Gaussian error. -/
private theorem periodizedGaussian_eq (l : SignedLabel B N0) (n : ℕ) {x : Native}
    (hx : x ∈ nativeStrip.domain) (θ : ℝ) :
    periodized (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) nativeGaussian l n x =
      chartGaussian l n (SelectedSignedGeometry.meanEquiv x, θ) := by
  have dynamics_copyPoint_eq (l : SignedLabel B N0) (n : ℕ) (hn : Near l n)
      (k : TorusInverse.Frequency) (x : Native) (θ : ℝ) :
      SelectedPrimaryDynamics.copyPoint l.1 l.2 n k (SelectedSignedGeometry.meanEquiv x, θ) =
        copyPoint l n k x := by
    have he := SelectedPrimary.chart_nativePoint l.1 l.2 n (CommonWindow.index_le hn.2) k
      (SelectedSignedGeometry.meanEquiv x)
    simp only [SelectedSignedGeometry.meanEquiv.symm_apply_apply] at he ⊢
    exact he
  classical
  let a := 2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2
  have hs (k : TorusInverse.Frequency) : support (copied a nativeGaussian l n k) ⊆
      (copyCells l).carrier n k := by
    intro y hy
    by_cases hn : Near l n
    · have hg : nativeGaussian l (copyPoint l n k y) ≠ 0 := by
        exact fun hz ↦ hy (by simp only [copied, ite_eq_left hn, hz, smul_zero])
      exact mem_core_of_nativeGaussian_ne_zero l _ hg
    · exact (hy (by simp only [copied, ite_eq_right hn])).elim
  by_cases hn : Near l n
  · by_cases hc : ∃ k, x ∈ (copyCells l).carrier n k
    · obtain ⟨k, hk⟩ := hc
      have hpoint := dynamics_copyPoint_eq l n hn k x θ
      have hcopy : (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k
          (SelectedSignedGeometry.meanEquiv x, θ)).2 ∈ (SelectedPrimary.clockWindow l.2).core := by
        rw [hpoint]
        exact hk
      rw [(chartGaussian_germ l n k hcopy).eq_of_nhds, hpoint]
      exact (PeriodizedWaveBounds.copySum_germ (copyCells l) n
        (copied a nativeGaussian l n) hs hk).eq_of_nhds.trans (ite_eq_left hn)
    · have hcopy : ∀ k, (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k
          (SelectedSignedGeometry.meanEquiv x, θ)).2 ∉ (SelectedPrimary.clockWindow l.2).core := by
        intro k hk
        rw [dynamics_copyPoint_eq l n hn k x θ] at hk
        exact hc ⟨k, hk⟩
      rw [(chartGaussian_zero_no_copy l n hcopy).eq_of_nhds]
      exact (PeriodizedWaveBounds.copySum_zero_germ (copyCells l) n
        (copied a nativeGaussian l n) hs (not_exists.mp hc)).eq_of_nhds
  · have hzero : (SelectedPrimary.chartCoefficients l.1 l.2).amplitude n
        (SelectedSignedGeometry.meanEquiv x, θ) = 0 := by
      rw [← periodized_velocity_eq l n hx θ]
      simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero,
      chartGaussian, LinearWaveBounds.excludedSlotError, hzero, Pi.zero_apply, smul_zero, add_zero]

/-- The chart Gaussian errors lie uniformly in every class of order `β` with edge factor `sqrt(ζ)`,
over all labels and on the full auxiliary and angular lift. -/
private theorem chartGaussian_all_gains (β : ℝ) :
    LabelSumBounds.UniformClass (HarmonicWaveInteraction.productStrip strip)
      (fun _ _ x ↦ Real.sqrt (strip.zeta x.1)) β (chartGaussian (B := B) (N0 := N0)) := by
  have hh := UniformBlockBounds.uniform_reindex SelectedSignedGeometry.meanEquiv.symm
    (periodizedGaussian_all_gains (B := B) (N0 := N0)
      (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) β)
  change LabelSumBounds.UniformClass strip (fun _ _ x ↦ Real.sqrt (strip.zeta x)) β
    (fun l n x ↦ periodized (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)
      nativeGaussian l n (SelectedSignedGeometry.meanEquiv.symm x)) at hh
  apply (uniform_lift hh).congr
  intro l n x hx
  simpa only [SelectedSignedGeometry.meanEquiv.apply_symm_apply] using
    periodizedGaussian_eq l n (x := SelectedSignedGeometry.meanEquiv.symm x.1) hx x.2

/-- Every conjugate-pair harmonic of the chart Gaussian error on `θ = 0` lies uniformly in every
class of order `β`. -/
theorem gaussianCoefficient_all_gains (β : ℝ) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformClass strip (fun _ _ x ↦ Real.sqrt (strip.zeta x)) β
      (fun l : SignedLabel B N0 ↦ fun n x ↦ ErrorHarmonics.conjugatePair 1
        (fun y ↦ chartGaussian l n (y, 0) i) j x) := by
  have hs : LabelSumBounds.UniformClass strip
      (fun _ : SignedLabel B N0 ↦ fun _ x ↦ Real.sqrt (strip.zeta x)) β
      (fun l n x ↦ chartGaussian l n (x, 0)) :=
    UniformBlockBounds.uniform_slice (chartGaussian_all_gains (B := B) (N0 := N0) β)
  have hi : LabelSumBounds.UniformClass strip
      (fun _ : SignedLabel B N0 ↦ fun _ x ↦ Real.sqrt (strip.zeta x)) β
      (fun l n x ↦ chartGaussian l n (x, 0) i) := hs.map (ContinuousLinearMap.proj i)
  exact UniformBlockBounds.pair_uniform hi 1 j

end GaussianIdentification

section FullGaussian

open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-- Where the chart Gaussian error is nonzero, the cut amplitude is nonzero. -/
theorem chartGaussian_cut_support (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : chartGaussian l n x ≠ 0) :
    x ∈ support (((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
      (SelectedPrimary.chartCutoff l.1 l.2)).amplitude n) := by
  have ha : (SelectedPrimary.chartCoefficients l.1 l.2).amplitude n x ≠ 0 := by
    intro hz
    exact hx (by simp only [chartGaussian, LinearWaveBounds.excludedSlotError,
      hz, Pi.zero_apply, smul_zero, add_zero])
  have hψ : SelectedPrimary.chartCutoff l.1 l.2 n x ≠ 0 := by
    intro hz
    have hmin : IsLocalMin (SelectedPrimary.chartCutoff l.1 l.2 n) x := by
      apply Filter.Eventually.of_forall
      intro y
      rw [hz]
      exact (GaussianTailFlat.profile_mem_Icc _).1
    exact hx (by simp only [chartGaussian, LinearWaveBounds.excludedSlotError,
      LinearWaveBounds.GraphDirections.fastDerivative, HarmonicCalculus.along, hmin.fderiv_eq_zero,
      _root_.zero_apply, Pi.zero_apply, zero_smul, smul_zero, add_zero])
  exact smul_ne_zero hψ ha

end FullGaussian

section InitialAliases

open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-- From the primary mean data, the temporal alias of the primary state lies in every class of order
`β`, on the slice `θ = 0` and on the Gaussian strip. -/
private theorem temporalAlias_all_gains_of_primaryData (d : SelectedInitialMean.PrimaryData B N0)
    (β : ℝ) :
    MeanClass strip β (fun n x ↦ VariableGaugeMean.temporalAliasState SelectedPrimary.commonGauge
      SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) (SelectedPrimary.commonContext B)
      (SelectedInitialMean.primary B N0) n (x, 0)) ∧
    MeanClass fullStrip β (VariableGaugeMean.temporalAliasState SelectedPrimary.commonGauge
      SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) (SelectedPrimary.commonContext B)
      (SelectedInitialMean.primary B N0)) := by
  have primary_axial_class (d : SelectedInitialMean.PrimaryData B N0) :
      MeanClass strip (1 - ChartScales.kappa)
        ((SelectedInitialMean.primary B N0).axialResidual (SelectedPrimary.commonContext B)) := by
    unfold SelectedInitialMean.PrimaryData at d
    have hh := MovingInitialization.zeroMean_reconstructed_bounds
      (cL := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) (cR :=
          1) SelectedPrimary.standardRegion
      SelectedPrimary.commonGauge (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      d.exponent_pos
          (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num))
          zero_lt_one
      (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos SelectedPrimary.h)
      (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale d.gauge_length (SelectedPrimary.commonContext B)
      (SelectedInitialMean.seed B N0) d.operators d.localOperators d.mean_zero d.covariance
      d.covariance_smooth d.covariance_support d.theta d.axial
    exact hh.2.2.2.1
  have hh := GaugeExcludedBounds.temporalAliasState_mean_bounds SelectedPrimary.standardRegion
    (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
    (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
    (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
    SelectedPrimary.outgoing.data.h_pos (by norm_num : (1 : ℝ) ≠ 0)
    (CommonWindow.index SelectedPrimary.h) (CommonWindow.gap SelectedPrimary.h)
    (CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    (fun n ↦ (CommonWindow.index_le_native SelectedPrimary.h n).trans (Nat.le_add_right _ _))
    BaseContextAssembly.slowScale BaseContextAssembly.one_le_slowScale (fun _ ↦ le_max_right _ _)
    (SelectedPrimary.commonContext B) (SelectedInitialMean.primary B N0)
    (SelectedInitialCoherence.primary_primitive B N0)
    (by dsimp only [GaugeExcludedBounds.movingGauge]
        rw [← SelectedInitialCoherence.commonGauge_eq_similarity]; rfl) rfl rfl
    (primary_axial_class d) β
  dsimp only [GaugeExcludedBounds.movingGauge] at hh
  rw [← SelectedInitialCoherence.commonGauge_eq_similarity] at hh
  exact hh

/-- The initialization alias lies in every class of order `β`, with no assumed estimate on a
residual or an alias. -/
theorem initialAlias_all_gains (B N0 : ℕ) (β : ℝ) :
    MeanClass strip β (SelectedInitialMean.initialAlias B N0) := by
  have pressureAlias_all_gains_of_cumulative (d : SelectedInitialMean.PrimaryData B N0)
      (hu : CorrectionState.CumulativeBounds strip (SelectedInitialMean.ranked B N0)) (β : ℝ) :
      MeanClass strip β (fun n x ↦ VariableGaugeMean.pressureAliasState SelectedPrimary.commonGauge
        (SelectedPrimary.commonContext B) (SelectedInitialMean.ranked B N0) n (x, 0)) ∧
      MeanClass fullStrip β (VariableGaugeMean.pressureAliasState SelectedPrimary.commonGauge
        (SelectedPrimary.commonContext B) (SelectedInitialMean.ranked B N0)) := by
    unfold SelectedInitialMean.PrimaryData at d
    have hW : ∀ i j, MeanClass strip 1 ((SelectedInitialMean.ranked B N0).covariance i j) := by
      intro i j
      simp only [CorrectionState.State.covariance, SelectedInitialMean.ranked,
        GaugeInitialization.rankBands, GaugeInitialization.temporalBands,
        GaugeInitialization.primaryBands, VariableGaugeMean.rankStageState,
        VariableGaugeMean.temporalStageState, VariableGaugeMean.reconstructState,
        CorrectionState.State.addIncrement, add_zero]
      exact d.covariance i j
    have hh := GaugeExcludedBounds.pressureAliasState_mean_bounds SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
      (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
      SelectedPrimary.outgoing.data.h_pos (by norm_num : (1 : ℝ) ≠ 0)
      (CommonWindow.index SelectedPrimary.h) (CommonWindow.gap SelectedPrimary.h)
      (CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.slowScale BaseContextAssembly.one_le_slowScale (fun _ ↦ le_max_right _ _)
      (SelectedPrimary.commonContext B) (SelectedInitialMean.ranked B N0)
      (SelectedInitialCoherence.ranked_primitive B N0) d.operators d.base hu hW β
    dsimp only [GaugeExcludedBounds.movingGauge] at hh
    rw [← SelectedInitialCoherence.commonGauge_eq_similarity] at hh
    exact hh
  exact (temporalAlias_all_gains_of_primaryData (SelectedInitialMean.primary_mean_data B N0)
      β).1.add
    (pressureAlias_all_gains_of_cumulative (SelectedInitialMean.primary_mean_data B N0)
      (SelectedInitialMean.rank_bounds B N0).cumulative β).1

end InitialAliases

end NavierStokes.SelectedInitialExcluded
