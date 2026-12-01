/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.AbsoluteChart
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Coherence of the constructed primary waves

The absolute chart of `NavierStokes.Actual.Primary.AbsoluteChart` gives the tangency and curl
facts of Section 7 of the paper for the primary waves. The native pulse is tangent to the
phase normal (Lemma 7.1), and tangency passes to every band through the absolute normal and
amplitude laws, which gives zero divergence of the complex mode. Section 7.4 is then realized
by one Cartesian potential per label, built from the physical lift, whose curl is the velocity
of every band.

## Main definitions

* `physicalLift`: the lift of a physical space-time point to absolute coordinates.
* `physicalPotential`, `cartesianPotential`: the potential of a label in cylindrical and in
  Cartesian components.

## Main results

* `piece_tangent`: the chart amplitude is tangent to the chart normal.
* `piece_full_divergence`: the complex mode of every band is divergence free.
* `piece_cartesian_velocity`: the curl of `cartesianPotential` is the band velocity.
* `piece_physical_pressure`: the band pressure is the rescaled `physicalPressure`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the frame `B` with columns spanning `nΦ⊥`; Lemma 7.7: the potential (7.38), whose curl
  is exactly divergence-free.
-/

noncomputable section

namespace NavierStokes.SelectedPrimaryCoherence

open Set Function Filter HarmonicCalculus
open scoped Topology ContDiff InnerProductSpace

open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary

variable {B N0 : ℕ}

/-! ## Tangency of the native pulse -/

/-- The swapped chart radial field is the radial field of the common graph. -/
theorem chart_radial_swap (B n : ℕ) (x : ChartPoint) :
    PhysicalResidualTZ.swapCylinder
      ((PrimaryResidualClass.directions (commonContext B)).radialField n x) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
        (PhysicalResidualTZ.swapCylinder x) := by
  simp [PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
    PrimaryResidualClass.directions, commonContext, CommonBaseContext.context,
    CommonBaseContext.operators, CorrectionState.graphOperators,
    CommonBaseContext.reconstruction, CommonBaseContext.radialFrequency,
    LinearWaveBounds.GraphDirections.radialField, PhysicalResidualBridge.ScaledGraph.radial,
    PhysicalResidualBridge.commonGraph, GraphCalculus.radialSpeed, RadialPullback.radialJacobian,
        PhysicalGraphBounds.radialDirection, TorusInverse.vector]
  ring

/-- The swapped chart axial field is the axial field of the common graph. -/
theorem chart_axial_swap (B n : ℕ) (U : LocalSignedRequest.SlowRegion (2 * h)) (x : ChartPoint) :
    PhysicalResidualTZ.swapCylinder ((PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n x) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
        (PhysicalResidualTZ.swapCylinder x) := by
  change PhysicalResidualTZ.swapCylinder
      (ChartScales.Q n ^ h • (((0, ((0, 1), 0)), 0) : ChartPoint)) = _
  simp [PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
    PhysicalResidualBridge.ScaledGraph.axial, PhysicalResidualBridge.commonGraph]

/-- The chart phase in band `n` read through the cylinder swap. -/
noncomputable def liftedPhase (j : Fin 2) (L : Label B N0) (n : ℕ) : ChartPoint → ℝ :=
  fun x ↦ (chartCoefficients j L).phase n (PhysicalResidualTZ.swapCylinder x)

/-- The swapped chart normal is the phase normal of the lifted phase on the common graph. -/
theorem chart_normal_lifted (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
    (chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n
        (PhysicalResidualTZ.swapCylinder x) =
      phaseNormal PhysicalResidualBridge.ScaledGraph.radius
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
        PhysicalResidualBridge.ScaledGraph.angular
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
        (liftedPhase j L n) x := by
  have he := phaseNormal_equiv PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv one_ne_zero
    (fun y : ChartPoint ↦ y.1.1) PhysicalResidualBridge.ScaledGraph.radius
    ((PrimaryResidualClass.directions (commonContext B)).radialField n)
    (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
    ((PrimaryResidualClass.directions (commonContext B)).axialField (piece U j L).strip n)
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
    PhysicalResidualBridge.ScaledGraph.angular
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
    (fun _ ↦ (one_mul _).symm) (fun y ↦ by simpa using chart_radial_swap B n y)
    (fun _ ↦ rfl) (fun y ↦ by simp only [one_smul]; exact chart_axial_swap B n U y) 1
    (liftedPhase j L n) (PhysicalResidualTZ.swapCylinder x)
  simp only [liftedPhase, one_mul, one_smul] at he ⊢
  exact he

/-- The chart phase is smooth on positive radius and time. -/
theorem chart_phase_smooth (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((chartCoefficients j L).phase n) positiveRadialChart := by
  have hm : MapsTo (absoluteChart n) positiveRadialChart positiveRadialAbsolute := by
    intro x hx
    exact ⟨mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hx.1,
      mul_pos (ChartScales.Q_pos n) hx.2⟩
  exact ((absolutePhase_smooth j L).comp (absoluteChart n).contDiff.contDiffOn hm).div_const _

/-- The chart amplitude is smooth on positive time. -/
private theorem chart_amplitude_smooth (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((chartCoefficients j L).amplitude n) positiveChart := by
  have hm : MapsTo (absoluteChart n) positiveChart positiveAbsolute := by
    exact fun x hx ↦ mul_pos (ChartScales.Q_pos n) hx
  exact ((absoluteAmplitude_smooth j L).comp (absoluteChart n).contDiff.contDiffOn hm).const_smul _

/-- The chart cutoff is smooth. -/
theorem chart_cutoff_smooth (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiff ℝ ∞ (chartCutoff j L n) :=
  (periodicGaussian_smooth j L).comp (((toAbsolute_smooth n).comp contDiff_fst).snd)

/-- The product strip of the native strip lies in positive radius and time. -/
theorem piece_domain_positive (U : LocalSignedRequest.SlowRegion (2 * h)) :
    (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)).domain ⊆
      positiveRadialChart := by
  intro x hx
  have he := (BaseContextAssembly.nativeStrip_mem nominal U x.1).mp hx
  exact ⟨BaseContextAssembly.nativeStrip_radius nominal U hx, U.time_pos _ he.1⟩

/-- The chart phase is smooth on the product strip. -/
theorem piece_phase_smooth (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((chartCoefficients j L).phase n)
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)).domain :=
  (chart_phase_smooth j L n).mono (piece_domain_positive U)

/-- On a native copy point the chart normal is the normal weight times the phase normal of the
copy. -/
private theorem chart_normal_copy (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint)
    (hx : (nativeSlow L (toAbsolute n x.1), (geometry j L).coordinates k (toAbsolute n x.1).2) ∈
      (SelectedSignedGeometry.nativeDomain certificate modulation (choice B N0).prepared).carrier
        L) :
    (chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x =
      PhysicalParticularWave.normalWeight (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand L))
        (ChartScales.carrier h n) (ChartScales.carrier h (BaseChartJets.cellBand L)) •
          (phases B N0 j).phase.normal L
            (nativeSlow L (toAbsolute n x.1),
              ((geometry j L).coordinates k (toAbsolute n x.1).2).2) := by
  have chart_normal_view (U : LocalSignedRequest.SlowRegion (2 * h))
      (j : Fin 2) (L : Label B N0) (n : ℕ)
      (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
          (x : ChartPoint) :
      (chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x =
        phaseNormal PhysicalResidualBridge.ScaledGraph.radius
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
          PhysicalResidualBridge.ScaledGraph.angular
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
          (SelectedSignedGeometry.preparedViewPhase certificate modulation slots
              (choice B N0).prepared
            j L n (CommonWindow.index h n)) (PhysicalResidualTZ.swapCylinder x) := by
    have hp : liftedPhase j L n =
        SelectedSignedGeometry.preparedViewPhase certificate modulation slots
        (choice B N0).prepared j L n (CommonWindow.index h n) := funext fun y ↦ by
      simpa only [liftedPhase, one_mul, PhysicalResidualTZ.swapCylinder_swapCylinder] using
        chartCoefficients_phase_view j L n hi (PhysicalResidualTZ.swapCylinder y)
    rw [← hp, ← chart_normal_lifted U j L n, PhysicalResidualTZ.swapCylinder_swapCylinder]
  have hp : SelectedSignedGeometry.copyPoint slots vectors_det
      (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
      n (CommonWindow.index h n) k
          (SelectedSignedGeometry.cylinderNative (PhysicalResidualTZ.swapCylinder x)) =
      (nativeSlow L (toAbsolute n x.1), (geometry j L).coordinates k (toAbsolute n x.1).2) :=
    (chart_nativePoint j L n hi k x.1).symm
  have hc : SelectedSignedGeometry.copyPoint slots vectors_det
      (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
      n (CommonWindow.index h n) k
          (SelectedSignedGeometry.cylinderNative (PhysicalResidualTZ.swapCylinder x)) ∈
      (SelectedSignedGeometry.nativeDomain certificate modulation (choice B N0).prepared).carrier
          L := by grind
  have hg := (SelectedSignedGeometry.preparedView_normal_germ certificate modulation slots
    (choice B N0).prepared j L n (CommonWindow.index h n) k hc).self_of_nhds
  dsimp only at hg
  rw [chart_normal_view U j L n hi x]
  refine hg.trans ?_
  erw [SelectedSignedGeometry.phaseNormal_pulseCoordinates, hp]
  rfl

/-- At positive time the cut amplitude is orthogonal to the chart normal. -/
private theorem piece_cutAmplitude_tangent (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    {x : ChartPoint} (hT : 0 < x.1.2.1.1) :
    normalDot ((chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x)
      (((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n x) = 0 := by
  have cutAmplitude_inside (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint)
      (hr : amplitudeRadius L (absoluteChart n x) ∈
        Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)) :
      ((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n x =
        (ChartScales.Q n ^ CoordinateAlgebra.A h *
          ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) •
            commonAmplitude j L (nativeSlow L (toAbsolute n x.1)) (toAbsolute n x.1).2 := by
    change periodicGaussian j L (toAbsolute n x.1).2 •
      (ChartScales.Q n ^ CoordinateAlgebra.A h •
        (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) •
          uncutAmplitude j L (nativeSlow L (toAbsolute n x.1)) (toAbsolute n x.1).2)) = _
    calc
      _ = (ChartScales.Q n ^ CoordinateAlgebra.A h *
          ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) •
            (periodicGaussian j L (toAbsolute n x.1).2 •
              uncutAmplitude j L (nativeSlow L (toAbsolute n x.1)) (toAbsolute n x.1).2) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = _ := congrArg (fun a : ComplexVector ↦
        (ChartScales.Q n ^ CoordinateAlgebra.A h *
          ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) • a)
        (periodic_cutoff_amplitude j L (nativeSlow L (toAbsolute n x.1)) hr (toAbsolute n x.1).2)
  have cutVelocity_native_mem (j : Fin 2) (L : Label B N0) {x : SelectedSignedGeometry.Native}
      (hT : 0 < x.1.2.2)
      (hr : PrimaryTargetBounds.profileRadius h x.1 ∈
        Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal))
      (hne : cutVelocity j L x ≠ 0) :
      x ∈ (SelectedSignedGeometry.nativeDomain certificate modulation
          (choice B N0).prepared).carrier L := by
    have hraw : rawVelocity j L x ≠ 0 := by intro he; exact hne (by simp [cutVelocity, he])
    have hg : GaussianTailFlat.profile (pulseCoordinates L x).2 ≠ 0 := by
      intro he; exact hne (by simp [cutVelocity, gaussian, he])
    have hm : spatialMask L x.1 ≠ 0 := by
      intro he
      apply hraw
      simp [rawVelocity, PartitionedCovariance.amplitude, he]
    have hu : PartitionedCovariance.cutoff slots.radius x.2.1 ≠ 0 := by
      intro he
      apply hraw
      simp [rawVelocity, PartitionedCovariance.amplitude, he]
    apply SelectedSignedGeometry.nativeCutoff_nonzero_mem certificate modulation
        (choice B N0).prepared
      slots.radius_pos L hT hr
    have hh := mul_ne_zero (mul_ne_zero hm hu) hg
    rw [spatialMask_eq] at hh
    exact hh
  have native_pulse_tangent (j : Fin 2) (L : Label B N0) {x : SelectedSignedGeometry.Native}
      (hx : x ∈ (SelectedSignedGeometry.nativeDomain certificate modulation
          (choice B N0).prepared).carrier L) :
      ⟪(phases B N0 j).phase.normal L (x.1, x.2.2), cutVelocity j L x⟫_ℝ = 0 := by
    have hz : (x.1, x.2.2) ∈
        ((PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).slot
          (phases B N0 j).V (phases B N0 j).openV).carrier L :=
      ⟨hx.1.1, (phases B N0 j).interval L ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩
    have htime : (phases B N0 j).L L * (pulseCoordinates L x).2 = x.2.2 := by
      change (phases B N0 0).L L * (x.2.2 / (phases B N0 0).L L) = x.2.2
      exact mul_div_cancel₀ _ ((phases B N0 0).L_pos L).ne'
    simp only [cutVelocity, rawVelocity, inner_smul_right, PrimaryPulseBounds.normalizedPulse,
      htime]
    dsimp only [pulseCoordinates]
    have hB : 0 < (phases B N0 j).B L :=
      lt_of_lt_of_le (by linarith [(phases B N0 j).b_pos]) ((phases B N0 j).B_bound L).1
    have hn : ((phases B N0 j).frame L).normal (x.1, x.2.2) =
        (phases B N0 j).phase.normal L (x.1, x.2.2) :=
      PrimaryODE.FrameData.ofNormalLocal_normal _ _ _ _ _ _ _ _
        (PhaseEstimates.normal_lower_bounds hB ((phases B N0 j).K_unit L)
          ((phases B N0 j).error_small L _ hz) ((phases B N0 j).normal_close L _ hz)).2.2.1
    rw [← hn]
    rw [PrimaryODE.FrameData.ambient_tangent]
    simp
  have commonAmplitude_eq_copy (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
      (Y : Plane) (k : TorusInverse.Frequency)
      (hk : cutVelocity j L (p, (geometry j L).coordinates k Y) ≠ 0) :
      commonAmplitude j L p Y =
        CurlClassBounds.complexify (cutVelocity j L (p, (geometry j L).coordinates k Y)) := by
    have hcore {x : SelectedSignedGeometry.Native} (hx : cutVelocity j L x ≠ 0) :
        x.2 ∈ (clockWindow L).core :=
      mem_core_of_outerRawVelocity_ne_zero j L x fun he ↦ hx
          (by rw [cutVelocity_eq_outer, he, smul_zero])
    unfold commonAmplitude
    apply tsum_eq_single k
    intro m hmk
    have hm : cutVelocity j L (p, (geometry j L).coordinates m Y) = 0 := by
      by_contra hh
      have he := (copyCells j L).unique 0 m k (p, Y) (hcore hh) (hcore hk)
      exact hmk he
    rw [hm, map_zero]
  classical
  by_cases hr : amplitudeRadius L (absoluteChart n x) ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
  · rw [cutAmplitude_inside j L n x hr]
    by_cases hc : ∃ k : TorusInverse.Frequency,
        cutVelocity j L
            (nativeSlow L (toAbsolute n x.1), (geometry j L).coordinates k (toAbsolute n x.1).2) ≠ 0
    · obtain ⟨k, hk⟩ := hc
      have ht : 0 < (nativeSlow L (toAbsolute n x.1)).2.2 :=
        div_pos (mul_pos (ChartScales.Q_pos n) hT) (ChartScales.Q_pos _)
      have hm := cutVelocity_native_mem j L
        (x := (nativeSlow L (toAbsolute n x.1), (geometry j L).coordinates k (toAbsolute n x.1).2))
            ht hr hk
      rw [commonAmplitude_eq_copy j L _ _ k hk, chart_normal_copy U j L n hi k x hm,
        PhysicalParticularWave.normalDot_scaled, ParticularWaveBounds.normalDot_complexify,
        native_pulse_tangent j L hm, Complex.ofReal_zero, mul_zero]
    · push Not at hc
      have hz : commonAmplitude j L (nativeSlow L (toAbsolute n x.1)) (toAbsolute n x.1).2 = 0 := by
        simp only [commonAmplitude, hc, map_zero, tsum_zero]
      rw [hz, smul_zero]
      simp [normalDot]
  · change normalDot _ (chartCutoff j L n x • (ChartScales.Q n ^ CoordinateAlgebra.A h •
      absoluteAmplitude j L (absoluteChart n x).1)) = 0
    rw [absoluteAmplitude_zero_outside j L (absoluteChart n x) hr]
    simp [normalDot]

/-- The radius coordinate of a chart point. -/
private noncomputable def chartRadiusLinear : ChartPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.fst ℝ _ ℝ)

/-- The swapped radial curve of the common graph in band `n`. -/
private noncomputable def chartRadialCurve (n : ℕ) (r : ℝ) : ChartPoint :=
  PhysicalResidualTZ.swapCylinder
    (PhysicalCurlCovariance.ScaledGraph.radialCurve
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)) r)

/-- The chart directions form a cylindrical geometry on positive radius and time. -/
theorem piece_geometry (U : LocalSignedRequest.SlowRegion (2 * h)) (B n : ℕ) :
    CurlClassBounds.CylindricalGeometry positiveRadialChart (fun x : ChartPoint ↦ x.1.1)
      ((PrimaryResidualClass.directions (commonContext B)).radialField n)
      (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
      ((PrimaryResidualClass.directions (commonContext B)).axialField
        (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n) := by
  have chart_radial_curve (B n : ℕ) :
      (PrimaryResidualClass.directions (commonContext B)).radialField n =
        fun x ↦ chartRadialCurve n (chartRadiusLinear x) := by
    funext x
    apply PhysicalResidualTZ.swapCylinder.injective
    rw [chart_radial_swap]
    simp only [chartRadialCurve, PhysicalResidualTZ.swapCylinder_swapCylinder]
    rfl
  have chartRadialCurve_smoothAt (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
      ContDiffAt ℝ ∞ (chartRadialCurve n) r :=
    PhysicalResidualTZ.swapCylinder.contDiff.contDiffAt.comp r
      (PhysicalCurlCovariance.ScaledGraph.radialCurve_smoothAt _ hr)
  have chart_radial_aux_derivative (B n : ℕ) {x : ChartPoint} (hx : x.1.1 ≠ 0)
      (v : ChartPoint) (hv : v.1.1 = 0) :
      fderiv ℝ ((PrimaryResidualClass.directions (commonContext B)).radialField n) x v = 0 := by
    rw [chart_radial_curve]
    change fderiv ℝ (chartRadialCurve n ∘ chartRadiusLinear) x v = 0
    rw [fderiv_comp x ((chartRadialCurve_smoothAt n hx).differentiableAt (by simp))
      chartRadiusLinear.differentiableAt, ContinuousLinearMap.fderiv]
    change fderiv ℝ (chartRadialCurve n) x.1.1 v.1.1 = 0
    rw [hv, map_zero]
  have ha : (PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n =
      fun _ : ChartPoint ↦ ((0, ((0, ChartScales.Q n ^ h), 0)), 0) := by
    funext x
    change ChartScales.Q n ^ h • (((0, ((0, 1), 0)), 0) : ChartPoint) = _
    simp
  rw [ha]
  refine ⟨isOpen_positiveRadialChart, chartRadiusLinear.contDiff.contDiffOn,
    fun _ hx ↦ hx.1.ne', ?_, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chart_radial_curve]
    intro x hx
    exact ((chartRadialCurve_smoothAt n hx.1.ne').comp x
      chartRadiusLinear.contDiff.contDiffAt).contDiffWithinAt
  · intro x _
    change fderiv ℝ chartRadiusLinear x _ = 1
    rw [ContinuousLinearMap.fderiv, chart_radial_curve]
    rfl
  all_goals intro x hx
  iterate 2 · change fderiv ℝ chartRadiusLinear x _ = 0; rw [ContinuousLinearMap.fderiv]; rfl
  all_goals (try rw [chart_radial_aux_derivative B n hx.1.ne' _ rfl]); simp

/-- The chart normal is `sqrt (Q n)` over the carrier frequency times the absolute normal. -/
theorem chart_normal_absolute (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
    (chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x =
      ((1 / (ChartScales.carrier h n : ℝ)) * Real.sqrt (ChartScales.Q n)) •
        absoluteNormal j L (absoluteChart n x) := by
  change phaseNormal (fun y : ChartPoint ↦ y.1.1)
    ((PrimaryResidualClass.directions (commonContext B)).radialField n)
    (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
    ((PrimaryResidualClass.directions (commonContext B)).axialField (piece U j L).strip n)
    ((chartCoefficients j L).phase n) x = _
  rw [phase_representation]
  exact phaseNormal_equiv (absoluteChart n) (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne'
    _ _ _ _ _ _ _ _ (absoluteChart_radius n) (absoluteChart_radial B n)
    (absoluteChart_angular B n) (absoluteChart_axial B n U) _ _ x

/-- The cut amplitude is tangent to the chart normal on every band. The proof
starts on a native cover and transfers to every band through the absolute normal and
amplitude laws. -/
private theorem piece_tangent (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hx : x ∈ positiveChart) :
    normalDot ((chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x)
      (((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n x) = 0 := by
  have absoluteCutAmplitude_tangent (j : Fin 2) (L : Label B N0) {x : Absolute}
      (hx : x ∈ positiveAbsolute) :
      normalDot (absoluteNormal j L x) (absoluteCutAmplitude j L x) = 0 := by
    let n := BaseChartJets.cellBand L
    have ht : 0 < ((absoluteChart n).symm x).1.2.1.1 := div_pos hx (ChartScales.Q_pos n)
    have he := piece_cutAmplitude_tangent standardRegion j L n
      (CommonWindow.index_le_native h n) ht
    rw [chart_normal_absolute, cutAmplitude_representation] at he
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    rw [PhysicalParticularWave.normalDot_scaled] at he
    have hK : (ChartScales.carrier h n : ℝ) ≠ 0 := (chartCoefficients_frequency_pos j L n).ne'
    have hc : (((1 / (ChartScales.carrier h n : ℝ)) * Real.sqrt (ChartScales.Q n) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (one_div_ne_zero hK)
        (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne')
    have ha : ((ChartScales.Q n ^ CoordinateAlgebra.A h : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).ne'
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hc ha)
  rw [chart_normal_absolute, cutAmplitude_representation, PhysicalParticularWave.normalDot_scaled,
    absoluteCutAmplitude_tangent j L (mul_pos (ChartScales.Q_pos n) hx), mul_zero]

/-- The chart normal does not vanish on positive radius and time. -/
theorem piece_normal_ne (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hx : x ∈ positiveRadialChart) :
    (chartCoefficients j L).normal (piece U j L).strip (piece U j L).directions n x ≠ 0 := by
  rw [chart_normal_absolute]
  apply smul_ne_zero
  · exact mul_ne_zero (one_div_ne_zero (chartCoefficients_frequency_pos j L n).ne')
      (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne'
  · exact absoluteNormal_ne j L ⟨mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hx.1,
      mul_pos (ChartScales.Q_pos n) hx.2⟩

/-- The exact amplitude of a piece is smooth on positive radius and time. -/
theorem piece_exactAmplitude_smooth (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((piece U j L).exactCoefficients.amplitude n) positiveRadialChart := by
  have hm : MapsTo (absoluteChart n) positiveRadialChart positiveRadialAbsolute := by
    intro x hx
    exact ⟨mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hx.1,
      mul_pos (ChartScales.Q_pos n) hx.2⟩
  exact (((absoluteExactAmplitude_smooth j L).comp (absoluteChart n).contDiff.contDiffOn
      hm).const_smul
    (ChartScales.Q n ^ CoordinateAlgebra.A h)).congr
      (fun x _ ↦ exactAmplitude_representation U j L n x)

/-- The real velocity of every band has zero cylindrical divergence, with the radial connection
term included. -/
theorem piece_full_divergence (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hx : x ∈ positiveRadialChart) :
    cylindricalDivergence (fun y : ChartPoint ↦ y.1.1)
      ((PrimaryResidualClass.directions (commonContext B)).radialField n)
      (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
      ((PrimaryResidualClass.directions (commonContext B)).axialField (piece U j L).strip n)
      (fun y i ↦ ((piece U j L).velocity n y i : ℂ)) x = 0 := by
  change cylindricalDivergence _ _ _ _
    (fun y i ↦ PrimaryResidualClass.realProjection
      (vectorMode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
        ((piece U j L).exactCoefficients.amplitude n) y i)) x = 0
  have hs : ContDiffOn ℝ ∞ (vectorMode ((chartCoefficients j L).frequency n)
      ((chartCoefficients j L).phase n) ((piece U j L).exactCoefficients.amplitude n))
      positiveRadialChart := contDiffOn_pi.mpr fun i ↦ HarmonicCalculus.contDiffOn_mode _
    (chart_phase_smooth j L n) (contDiffOn_pi.mp (piece_exactAmplitude_smooth U j L n) i)
  rw [LinearWaveResidual.cylindricalDivergence_map PrimaryResidualClass.realProjection _ _ _ _
    (fun i ↦ ((contDiffOn_pi.mp hs i).contDiffAt
      (isOpen_positiveRadialChart.mem_nhds hx)).differentiableAt (by simp))]
  convert map_zero PrimaryResidualClass.realProjection using 2
  exact CurlClassBounds.realizedCoefficient_divergence (piece_geometry U B n)
    (chartCoefficients_frequency_pos j L n).ne' (chart_phase_smooth j L n)
    ((chart_cutoff_smooth j L n).contDiffOn.smul
      ((chart_amplitude_smooth j L n).mono (fun _ hy ↦ hy.2)))
    (fun _ hy ↦ piece_normal_ne U j L n hy) (fun _ hy ↦ piece_tangent U j L n hy.2) hx

/-- The absolute free lift evaluated on the physical cylindrical graph. -/
noncomputable def physicalLift (z : ProblemStatement.SpaceTime) : Absolute :=
  (((z.2 0, (z.2 2, 1 - z.1)),
    (z.2 0) ^ ChartScales.radialExponent h • PhysicalGraphBounds.radialDirection +
      z.1 • PhysicalGraphBounds.timeDirection), z.2 1)

/-- At positive radius the absolute chart of the common graph image is the physical lift. -/
theorem absoluteChart_physical (n : ℕ) {z : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) :
    absoluteChart n (PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map z)) =
      physicalLift z := by
  apply (absoluteChart n).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
      PhysicalResidualBridge.commonGraph_eq_physicalToChart h n _ hr,
    MeanChartCompatibility.physicalToChart_apply, MeanChartCompatibility.coverMap_eq_coverPower]
  simp only [absoluteChart_symm_apply, fromAbsolute, physicalLift,
      PhysicalResidualBridge.absoluteLift,
    PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
        MeanChartCompatibility.chartScale,
    Real.rpow_neg (ChartScales.Q_pos n).le, Real.rpow_one, Real.sqrt_eq_rpow, div_eq_mul_inv]
  ext <;> ring

/-- The absolute phase read at the physical lift of a space-time point. -/
noncomputable def physicalPhase (j : Fin 2) (L : Label B N0) : ProblemStatement.SpaceTime → ℝ :=
  fun z ↦ absolutePhase j L (physicalLift z)

/-- The absolute cut amplitude read at the physical lift of a space-time point. -/
noncomputable def physicalAmplitude (j : Fin 2) (L : Label B N0) :
    ProblemStatement.SpaceTime → ComplexVector :=
  fun z ↦ absoluteCutAmplitude j L (physicalLift z)

/-- The cut chart amplitude in band `n` read through the cylinder swap. -/
noncomputable def liftedAmplitude (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ChartPoint → ComplexVector :=
  fun x ↦ ((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n
    (PhysicalResidualTZ.swapCylinder x)

/-- The preimage of positive radius and time under the cylinder swap. -/
noncomputable def liftedDomain : Set ChartPoint :=
  PhysicalResidualTZ.swapCylinder ⁻¹' positiveRadialChart

/-- The lifted domain is open. -/
theorem liftedDomain_open : IsOpen liftedDomain :=
  isOpen_positiveRadialChart.preimage PhysicalResidualTZ.swapCylinder.continuous

/-- The lifted phase is smooth on the lifted domain. -/
theorem liftedPhase_smooth (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ (liftedPhase j L n) liftedDomain :=
  (chart_phase_smooth j L n).comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn
    (fun _ hx ↦ hx)

/-- The lifted amplitude is smooth on the lifted domain. -/
private theorem liftedAmplitude_smooth (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ (liftedAmplitude j L n) liftedDomain := by
  have hc : ContDiffOn ℝ ∞
      (((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n) positiveRadialChart :=
    (chart_cutoff_smooth j L n).contDiffOn.smul
      ((chart_amplitude_smooth j L n).mono (fun _ hx ↦ hx.2))
  exact hc.comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn (fun _ hx ↦ hx)

/-- At positive radius the physical phase is the frequency times the lifted phase at the graph
image. -/
theorem physicalPhase_eq (j : Fin 2) (L : Label B N0) (n : ℕ)
    {z : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) :
    physicalPhase j L z = (chartCoefficients j L).frequency n *
      liftedPhase j L n
        ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (CommonWindow.index h n)).map z) := by
  rw [liftedPhase, chartCoefficients_phase]
  exact congrArg (absolutePhase j L) (absoluteChart_physical n hr).symm

/-- At positive radius the physical amplitude is `Q n ^ (-A)` times the lifted amplitude at the
graph image. -/
theorem physicalAmplitude_eq (j : Fin 2) (L : Label B N0) (n : ℕ)
    {z : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) :
    physicalAmplitude j L z = ChartScales.Q n ^ (-CoordinateAlgebra.A h) •
      liftedAmplitude j L n
        ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (CommonWindow.index h n)).map z) := by
  rw [liftedAmplitude, cutAmplitude_representation]
  dsimp only
  rw [absoluteChart_physical n hr, smul_smul,
    ← Real.rpow_add (ChartScales.Q_pos n), neg_add_cancel, Real.rpow_zero, one_smul]
  rfl

/-- The angular coordinate direction in space-time. -/
noncomputable def physicalAngular : ProblemStatement.SpaceTime :=
  (0, ProblemStatement.coordinateVector 1)

/-- The physical lift turns angular translation into translation of the angle. -/
theorem physicalLift_angular (z : ProblemStatement.SpaceTime) (s : ℝ) :
    physicalLift (z + s • physicalAngular) = physicalLift z + s • ((0 : AbsolutePoint), 1) := by
  ext <;> simp [physicalLift, physicalAngular, ProblemStatement.coordinateVector]

/-- The physical phase is affine in the angle, with slope the angular mode. -/
theorem physicalPhase_angular (j : Fin 2) (L : Label B N0) :
    CopyAngularInvariance.AffinePhase physicalAngular
      (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ)
      (physicalPhase j L) :=
  fun x t ↦ (congrArg (absolutePhase j L) (physicalLift_angular x t)).trans
    (absolutePhase_angular j L (physicalLift x) t)

/-- The reference Cartesian potential of the physical phase and amplitude. -/
noncomputable def physicalPotential (j : Fin 2) (L : Label B N0) :
    ProblemStatement.SpaceTime → ComplexVector :=
  PhysicalCurlCovariance.referencePotential 1 (physicalPhase j L) (physicalAmplitude j L)

/-- The physical potential is `2 pi` periodic in the angle. -/
theorem physicalPotential_periodic (j : Fin 2) (L : Label B N0) (t r z : ℝ) :
    Periodic (fun θ ↦ physicalPotential j L (t, AxisymmetricResidual.pack r θ z))
      (2 * Real.pi) := by
  have hR : CopyAngularInvariance.Invariant physicalAngular
      LinearWaveResidual.coordinateRadius := by
    intro x s
    simp [physicalAngular, LinearWaveResidual.coordinateRadius, ProblemStatement.coordinateVector]
  have ha : CopyAngularInvariance.Invariant physicalAngular (physicalAmplitude j L) := by
    intro x t
    change absoluteCutAmplitude j L (physicalLift (x + t • physicalAngular)) = _
    simp [physicalLift_angular, absoluteCutAmplitude, physicalAmplitude]
  have hturn := PhysicalCurlCovariance.vectorPotential_fullTurn
    (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L)
    hR (CopyAngularInvariance.Invariant.const (0, ProblemStatement.coordinateVector 0))
    (CopyAngularInvariance.Invariant.const physicalAngular)
    (CopyAngularInvariance.Invariant.const (0, ProblemStatement.coordinateVector 2))
    (physicalPhase_angular j L)
    ha (one_mul _)
  intro θ
  have hp : ((t, AxisymmetricResidual.pack r θ z) : ProblemStatement.SpaceTime) +
      (2 * Real.pi) • physicalAngular = (t, AxisymmetricResidual.pack r (θ + 2 * Real.pi) z) := by
    apply Prod.ext
    · simp [physicalAngular]
    · ext i
      fin_cases i <;> simp [physicalAngular, ProblemStatement.coordinateVector]
  have he := hturn (t, AxisymmetricResidual.pack r θ z)
  simp only [hp] at he ⊢
  exact he

/-- One fixed radius for each original label, chosen from its
physical scale and the positive inner support radius. -/
noncomputable def physicalAxisRadius (L : Label B N0) : ℝ :=
  Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) * PrimaryTargetBounds.leftRadius nominal / 4

/-- The axis radius is positive. -/
theorem physicalAxisRadius_pos (L : Label B N0) : 0 < physicalAxisRadius L :=
  div_pos (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos _))
      (PrimaryTargetBounds.leftRadius_pos nominal))
    (by norm_num)

/-- The physical amplitude vanishes within the axis radius. -/
private theorem physicalAmplitude_zero_axis (j : Fin 2) (L : Label B N0)
    (z : ProblemStatement.SpaceTime)
    (hz : z.2 0 ≤ physicalAxisRadius L) : physicalAmplitude j L z = 0 := by
  have absoluteAmplitude_zero_mask (j : Fin 2) (L : Label B N0) (x : AbsolutePoint)
      (hx : spatialMask L (nativeSlow L x) = 0) : absoluteAmplitude j L x = 0 := by
    have hraw (Y : Plane) : rawVelocity j L (nativeSlow L x, Y) = 0 := by
      simp [rawVelocity, PartitionedCovariance.amplitude, hx]
    have hsum : uncutAmplitude j L (nativeSlow L x) x.2 = 0 := by
      unfold uncutAmplitude
      have hh (k : TorusInverse.Frequency) :
          attachedRawVelocity j L (nativeSlow L x, (geometry j L).coordinates k x.2) = 0 := by
        simp [attachedRawVelocity, WaveEdgeExtension.nativeExtension, WaveEdgeExtension.extension,
          outerRawVelocity, hraw]
      simp only [hh, map_zero, tsum_zero]
    simp [absoluteAmplitude, hsum]
  have hr : amplitudeRadius L (physicalLift z) ∉
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) ∨
      spatialMask L (nativeSlow L (physicalLift z).1) = 0 := by
    by_cases hm : spatialMask L (nativeSlow L (physicalLift z).1) = 0
    · exact Or.inr hm
    left
    have hq := (spatialMask_q_range L _ hm).1
    have hs : 1 / 2 < Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h)
      ((nativeSlow L (physicalLift z).1).2.2, (nativeSlow L (physicalLift z).1).2.1)) := by
      apply (Real.lt_sqrt (by norm_num)).2
      linarith
    have hu : (nativeSlow L (physicalLift z).1).1 ≤ PrimaryTargetBounds.leftRadius nominal / 4 := by
      change z.2 0 / Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) ≤ _
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (ChartScales.Q_pos _))).2
      convert! hz using 1
      unfold physicalAxisRadius
      ring
    intro hx
    have hx1 := hx.1
    simp only [amplitudeRadius, PrimaryTargetBounds.profileRadius,
        BaseChartJets.normalizedCoordinates_eq,
      SimilarityHomogeneity.chartQ] at hx1
    have hn := (lt_div_iff₀ (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs)).mp hx1
    have hp := PrimaryTargetBounds.leftRadius_pos nominal
    nlinarith
  have he : absoluteAmplitude j L (physicalLift z).1 = 0 := by
    rcases hr with hr | hr
    · exact absoluteAmplitude_zero_outside j L (physicalLift z) hr
    · exact absoluteAmplitude_zero_mask j L (physicalLift z).1 hr
  simp [physicalAmplitude, absoluteCutAmplitude, he]

/-- The physical potential vanishes within the axis radius. -/
theorem physicalPotential_zero_axis (j : Fin 2) (L : Label B N0) (z : ProblemStatement.SpaceTime)
    (hz : z.2 0 ≤ physicalAxisRadius L) : physicalPotential j L z = 0 := by
  have ha := physicalAmplitude_zero_axis j L z hz
  ext i
  simp [physicalPotential, PhysicalCurlCovariance.referencePotential,
    CurlClassBounds.vectorPotential, vectorMode, mode, CurlClassBounds.coefficient,
    CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross, ha]

/-- An angle-periodic function takes the same value at two points of the plane with the same polar
image and first coordinate `r` nonzero. -/
theorem periodic_value_of_polar_eq {E : Type} (f : Plane → E)
    (hf : ∀ r, Periodic (fun θ ↦ f (r, θ)) (2 * Real.pi))
    {r θ : ℝ} (hr : r ≠ 0) {q : Plane} (hqr : q.1 = r)
    (hq : PolarCharts.polar q = PolarCharts.polar (r, θ)) : f q = f (r, θ) := by
  have hc : Real.cos q.2 = Real.cos θ := by
    apply mul_left_cancel₀ hr
    simpa only [PolarCharts.polar, hqr] using congrArg Prod.fst hq
  have hs : Real.sin q.2 = Real.sin θ := by
    apply mul_left_cancel₀ hr
    simpa only [PolarCharts.polar, hqr] using congrArg Prod.snd hq
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  have he : q.2 = θ + n * (2 * Real.pi) := by nlinarith [hn]
  rw [← Prod.eta q, hqr, he]
  exact ((hf r).int_mul n) θ

/-- The complete periodic potential gives a forward representation at every
positive cylindrical radius, including angles outside the chosen inverse chart. -/
theorem globalPotential_forward {a : ℝ} (ha : 0 < a)
    (B : ProblemStatement.SpaceTime → ComplexVector)
    (hper : ∀ t r z : ℝ, Periodic (fun θ ↦ B (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi))
    (hzero : ∀ z : ProblemStatement.SpaceTime, z.2 0 ≤ a → B z = 0)
    {z : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) :
    PhysicalCurlCovariance.globalCartesianPotential a B (z.1, CylindricalResidual.chart z.2) =
      CylindricalResidual.frame (z.2 1) (PhysicalCurlCovariance.realVector (B z)) := by
  classical
  have he : PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2) =
      PolarCharts.polar (z.2 0, z.2 1) := by
    simp [PhysicalGraphBounds.radialProjection_apply, CylindricalResidual.chart, PolarCharts.polar]
  by_cases hc : ∃ j : PolarCharts.Index, PolarCharts.polar (z.2 0, z.2 1) ∈
      PolarCharts.chartDomain a j
  · obtain ⟨j, hj⟩ := hc
    rw [PhysicalCurlCovariance.globalCartesianPotential_eq_local ha B hper j
        (by simpa only [he] using hj)]
    let f : Plane → ℝ^3 := fun p ↦
      CylindricalResidual.frame p.2 (PhysicalCurlCovariance.realVector
        (B (z.1, AxisymmetricResidual.pack p.1 p.2 (z.2 2))))
    have hf (r : ℝ) : Periodic (fun θ ↦ f (r, θ)) (2 * Real.pi) := by
      intro θ
      dsimp only [f]
      rw [PhysicalCurlCovariance.frame_periodic θ]
      have he := hper z.1 r (z.2 2) θ
      dsimp only at he
      rw [he]
    have hqr : (PolarCharts.chart a j (PolarCharts.polar (z.2 0, z.2 1))).1 = z.2 0 := by
      rw [PolarCharts.chart_eq_localChart ha j hj, PolarCharts.localChart_apply,
        PolarCharts.radius_polar, abs_of_pos hr]
    have hp := periodic_value_of_polar_eq f hf hr.ne' hqr (PolarCharts.polar_chart ha j hj)
    have hpack : AxisymmetricResidual.pack (z.2 0) (z.2 1) (z.2 2) = z.2 := by
      ext i
      fin_cases i <;> simp
    calc
      _ = f (PolarCharts.chart a j (PolarCharts.polar (z.2 0, z.2 1))) := by
        simp only [PhysicalCurlCovariance.cartesianPotential,
            PhysicalCurlCovariance.polarCoordinates,
          PhysicalCurlCovariance.polarInput, he, f]
        simp only [CylindricalResidual.chart, AxisymmetricResidual.pack_two]
      _ = f (z.2 0, z.2 1) := hp
      _ = _ := by dsimp only [f]; rw [hpack]
  · have hn : ‖PolarCharts.polar (z.2 0, z.2 1)‖ ≤ a / 4 := by
      obtain ⟨j, hj⟩ :=
          PolarCharts.exists_rotate_fst_ge (p := PolarCharts.polar (z.2 0, z.2 1)) le_rfl
      apply le_of_not_gt
      exact fun hh ↦ hc ⟨j, lt_of_lt_of_le hh hj⟩
    have hz : z.2 0 ≤ a := by
      have hb := PolarCharts.radius_le_two_norm (PolarCharts.polar (z.2 0, z.2 1))
      rw [PolarCharts.radius_polar, abs_of_pos hr] at hb
      linarith
    have hc' : ¬∃ j : PolarCharts.Index,
        PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2) ∈
            PolarCharts.chartDomain a j := by grind
    rw [PhysicalCurlCovariance.globalCartesianPotential, dite_eq_right hc', hzero z hz]
    have hp : AxisymmetricResidual.pack 0 0 0 = (0 : ℝ^3) := by
      ext i
      fin_cases i <;> simp
    simp [PhysicalCurlCovariance.realVector, hp]

/-! ## One Cartesian potential for every primary label -/

/-- Points with time below one and positive radius lie in the source of the common graph over the
lifted domain. -/
theorem physical_source (n : ℕ) {z : ProblemStatement.SpaceTime}
    (ht : z.1 < 1) (hr : 0 < z.2 0) :
    z ∈ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).source
      liftedDomain := by
  refine ⟨hr, ?_⟩
  change (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map z ∈
      liftedDomain
  rw [PhysicalResidualBridge.commonGraph_map (ChartScales.Q_pos n) h _ hr]
  change 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0 ∧ 0 < (1 - z.1) / ChartScales.Q n
  exact ⟨mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr,
    div_pos (sub_pos.mpr ht) (ChartScales.Q_pos n)⟩

/-- The lifted phase normal does not vanish on the lifted domain. -/
private theorem liftedNormal_ne (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hx : x ∈ liftedDomain) :
    phaseNormal PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
      PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
      (liftedPhase j L n) x ≠ 0 := by
  rw [← chart_normal_lifted standardRegion j L n x]
  exact piece_normal_ne standardRegion j L n hx

/-- The physical potential is smooth for time below one and positive radius. -/
private theorem physicalPotential_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (physicalPotential j L)
      {z : ProblemStatement.SpaceTime | z.1 < 1 ∧ 0 < z.2 0} := by
  have he := PhysicalCurlCovariance.referencePotential_eq_on (ChartScales.Q_pos 0) h
      (CommonWindow.index h 0)
    liftedDomain_open one_ne_zero (chartCoefficients_frequency_pos j L 0).ne'
    (liftedPhase_smooth j L 0) (liftedAmplitude j L 0) (physicalPhase j L) (physicalAmplitude j L)
    (fun z hz ↦ by simpa only [one_mul] using physicalPhase_eq j L 0 hz.1)
    (fun z hz ↦ physicalAmplitude_eq j L 0 hz.1)
  intro z hz
  have hs := physical_source 0 hz.1 hz.2
  have hm := (PhysicalResidualBridge.commonGraph (ChartScales.Q 0) h
      (CommonWindow.index h 0)).map_smoothAt
    (mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos 0) _) hz.2).ne'
  have hc := ((CurlClassBounds.vectorPotential_contDiffOn
    (PhysicalCurlCovariance.ScaledGraph.cylindricalGeometry _ liftedDomain_open
        (fun _ hx ↦ hx.1.ne'))
    ((chartCoefficients j L).frequency 0) (liftedPhase_smooth j L 0) (liftedAmplitude_smooth j L 0)
    (fun _ hx ↦ liftedNormal_ne j L 0 hx)).contDiffAt (liftedDomain_open.mem_nhds hs.2)).comp z hm
  apply ContDiffAt.contDiffWithinAt
  apply (hc.const_smul (ChartScales.Q 0 ^ (-h))).congr_of_eventuallyEq
  exact eventually_of_mem
    ((PhysicalResidualBridge.commonGraph (ChartScales.Q 0) h (CommonWindow.index h 0)).source_open
      (Real.rpow_pos_of_pos (ChartScales.Q_pos 0) _) liftedDomain_open |>.mem_nhds hs)
    (fun _ hy ↦ he hy)

/-- The Cartesian potential of a label, the same for every band. The cutoff is the
periodic Gaussian, and the polar chart is chosen from its full-turn-compatible values. -/
noncomputable def cartesianPotential (j : Fin 2)
    (L : Label B N0) : ProblemStatement.VelocityField :=
  PhysicalCurlCovariance.globalCartesianPotential (physicalAxisRadius L) (physicalPotential j L)

/-- The spatial curl of the Cartesian potential. -/
noncomputable def cartesianVelocity (j : Fin 2) (L : Label B N0) : ProblemStatement.VelocityField :=
  SpatialCurl.spatialCurl (cartesianPotential j L)

/-- The Cartesian potential is smooth for time below one. -/
theorem cartesianPotential_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (cartesianPotential j L) {z : ProblemStatement.SpaceTime | z.1 < 1} :=
  (PhysicalCurlCovariance.globalCartesianPotential_smoothOn (physicalAxisRadius_pos L) isOpen_Iio
    (physicalPotential_smooth j L) (physicalPotential_periodic j L)
        (physicalPotential_zero_axis j L)).mono
      (fun _ hz ↦ ⟨hz, trivial⟩)

/-- Every band velocity is the rotating-frame representation of
the curl of the same constructed Cartesian potential, at all positive radii and all
angles. -/
theorem piece_cartesian_velocity (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {z : ProblemStatement.SpaceTime}
    (ht : z.1 < 1) (hr : 0 < z.2 0) (i : Fin 3) :
    (piece U j L).velocity n (PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map z)) i =
      ChartScales.Q n ^ CoordinateAlgebra.A h * CylindricalResidual.frame (-(z.2 1))
        (cartesianVelocity j L (z.1, CylindricalResidual.chart z.2)) i := by
  have lifted_realized (U : LocalSignedRequest.SlowRegion (2 * h))
      (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
      (piece U j L).exactCoefficients.amplitude n (PhysicalResidualTZ.swapCylinder x) =
        CurlClassBounds.realizedCoefficient ((chartCoefficients j L).frequency n)
          PhysicalResidualBridge.ScaledGraph.radius
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
          PhysicalResidualBridge.ScaledGraph.angular
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
          (liftedPhase j L n) (liftedAmplitude j L n) x := by
    have he := realizedCoefficient_equiv PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv
      one_ne_zero one_ne_zero (chartCoefficients_frequency_pos j L n).ne' (mul_one _)
      (fun y : ChartPoint ↦ y.1.1) PhysicalResidualBridge.ScaledGraph.radius
      ((PrimaryResidualClass.directions (commonContext B)).radialField n)
      (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
      ((PrimaryResidualClass.directions (commonContext B)).axialField (piece U j L).strip n)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).radial
      PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).axial
      (fun _ ↦ (one_mul _).symm) (fun y ↦ by simpa using chart_radial_swap B n y)
      (fun _ ↦ rfl) (fun y ↦ by simp only [one_smul]; exact chart_axial_swap B n U y) 1
      (liftedPhase j L n) (liftedAmplitude j L n) (PhysicalResidualTZ.swapCylinder x)
    simp only [liftedPhase, liftedAmplitude, one_mul, one_smul] at he ⊢
    exact he
  have hA : DifferentiableAt ℝ (cartesianPotential j L) (z.1, CylindricalResidual.chart z.2) :=
    ((cartesianPotential_smooth j L).contDiffAt (x := (z.1, CylindricalResidual.chart z.2))
      ((isOpen_lt continuous_fst continuous_const).mem_nhds ht)).differentiableAt (by simp)
  have he : (fun y ↦ cartesianPotential j L (y.1, CylindricalResidual.chart y.2)) =ᶠ[𝓝 z]
      (fun y ↦ CylindricalResidual.frame (y.2 1)
        (PhysicalCurlCovariance.realVector (physicalPotential j L y))) :=
    eventually_of_mem ((isOpen_lt continuous_const
      (PhysicalGraphBounds.coordinateProjection 0).continuous).mem_nhds hr)
      fun _ hy ↦ globalPotential_forward (physicalAxisRadius_pos L)
          _ (physicalPotential_periodic j L)
        (physicalPotential_zero_axis j L) hy
  have hc := PhysicalCurlCovariance.reference_correctedWave (ChartScales.Q_pos n) h
      (CommonWindow.index h n)
    liftedDomain_open (fun _ hx ↦ hx.1.ne') one_ne_zero (chartCoefficients_frequency_pos j L n).ne'
    (liftedPhase_smooth j L n) (liftedAmplitude_smooth j L n)
    (fun _ hx ↦ liftedNormal_ne j L n hx)
    (fun x hx ↦ by
      rw [← chart_normal_lifted standardRegion j L n x]
      exact piece_tangent standardRegion j L n hx.2)
    (physicalPhase j L) (physicalAmplitude j L)
    (fun z hz ↦ by simpa only [one_mul] using physicalPhase_eq j L n hz.1)
    (fun z hz ↦ physicalAmplitude_eq j L n hz.1) (physical_source n ht hr) hA he i
  change ((piece U j L).exactCoefficients.amplitude n _ i *
    carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n) _).re = _
  rw [lifted_realized U j L n]
  exact hc

/-- The absolute pressure mode read at the physical lift. -/
noncomputable def physicalPressure (j : Fin 2) (L : Label B N0) : ProblemStatement.SpaceTime → ℝ :=
  fun z ↦ absolutePressureMode j L (physicalLift z)

/-- At positive radius the piece pressure at the graph image is `Q n ^ (2A)` times the physical
pressure. -/
theorem piece_physical_pressure (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {z : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) :
    (piece U j L).pressure n (PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map z)) =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) * physicalPressure j L z := by
  rw [piece_pressure_representation]
  change ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) *
    absolutePressureMode j L (absoluteChart n _) = _
  rw [absoluteChart_physical n hr]
  rfl

end NavierStokes.SelectedPrimaryCoherence
