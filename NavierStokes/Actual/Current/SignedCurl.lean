/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.PotentialCoherence
import NavierStokes.Actual.Signed.Native.CommonDynamics
import NavierStokes.Actual.Iteration.Physical.PrefixFields

/-!
# The curl of the current signed potential

The signed amplitude increments of Corollary 7.8 are realized as curls of vector potentials,
following Lemma 7.7 and the potential (7.38). The native curl equation follows from the
tangency of the signed amplitude and its cutoff construction. The weighted amplitude bound gives
the smooth extension of the potential across the radial edges. The potential and pressure are
then transported to the Cartesian polar charts of the current band, where they are
`2π`-periodic in the angle and agree on chart overlaps.

## Main definitions

* `AmplitudeBound`: the weighted class bound on the raw signed amplitude.
* `currentPotential`, `currentPressure`: the potential and pressure in a Cartesian polar chart.

## Main results

* `common_tangent`: tangency on the whole positive native domain.
* `native_curl`: the native curl is the stored exact signed block.
* `currentPotential_curl_forward`, `currentPotential_sum_curl_map`: the curl in the charts.
* `currentPotential_overlap`, `currentPressure_overlap`: agreement on chart overlaps.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary 7.8: Lemma 7.7 applied to the signed amplitudes, with the potential (7.38).
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedCoherence (FullPoint)
open NavierStokes.SelectedSignedStageControls (SignedLabel)

noncomputable section

namespace NavierStokes.CurrentSignedCurl

open Set Function Filter ProblemStatement HarmonicCalculus WeightedClasses
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding FullPoint
open SelectedSignedCoherence SelectedSignedPotentialCoherence
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

/-- The weighted class bound on the raw signed amplitude, without any curl equation. -/
abbrev AmplitudeBound (l : SignedLabel B N0) (u : CorrectionState.State Point) (α : ℝ) : Prop :=
  MemClass SelectedSignedStageControls.fullStrip
    (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
      SelectedSignedStageControls.envelope l n x) α (copies l u).common.amplitude

/-- Primitive state regularity and the mean residual bounds supply the
amplitude hypothesis used below, for the same current request and label. -/
theorem amplitudeBound_of_mean (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
        (commonContext B) u)
    (hfixed : VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u = u)
    (hθ : MeanClass SelectedInitialization.geometry.strip α (u.thetaResidual (commonContext B)))
    (hz : MeanClass SelectedInitialization.geometry.strip α (u.axialResidual (commonContext B))) :
    AmplitudeBound l u (α - 1 / 2) :=
  (SelectedSignedOutputBounds.common_bounds_of_state SelectedInitialization.geometry rfl
    (commonContext B) u α H hfixed hθ hz).amplitude.each l

/-- Tangency extends to the entire positive native domain: outside the
strict active annulus the common raw amplitude is exactly zero. -/
private theorem common_tangent (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) {x : FullPoint} (hx : x ∈ SelectedWaveRegularityData.positiveDomain) :
    normalDot ((SelectedSignedStageControls.parameters l).base.normal
      SelectedSignedStageControls.fullStrip (SelectedSignedStageControls.directions B) n x)
      ((copies l u).common.amplitude n x) = 0 := by
  classical
  by_cases hr : SelectedWaveRegularityData.radius x ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
  · have hs : x ∈ SelectedSignedStageControls.fullStrip.domain := by
      rw [SelectedWaveRegularityData.strip_domain_eq]
      exact ⟨hx.1, hr⟩
    by_cases hk : ∃ k, x ∈ (SelectedSignedStageControls.cells l).carrier n k
    · obtain ⟨k, hk⟩ := hk
      rw [((copies l u).common_amplitude_germ (SelectedSignedStageControls.cells l)
        (SelectedSignedStageControls.cutoff_support l) n hk).self_of_nhds]
      rcases SelectedSignedOutputBounds.phaseCell_or_localized_zero
          (request B u) l n k hs with hc | hz
      · change normalDot _ (SelectedSignedStageControls.cutoff l k n x •
          ((copies l u).raw k).amplitude n x) = 0
        rw [LocalizedCurlRealization.normalDot_real_smul]
        have ht : normalDot ((SelectedSignedStageControls.parameters l).base.normal
            SelectedSignedStageControls.fullStrip (SelectedSignedStageControls.directions B) n x)
            (((copies l u).raw k).amplitude n x) = 0 :=
          (SelectedSignedStageControls.raw_tangent_germ (request B u) hs hc).self_of_nhds
        rw [ht, mul_zero]
      · have ht : ((copies l u).localized k).amplitude n x = 0 := hz.1.self_of_nhds
        rw [ht]
        simp [normalDot]
    · rw [((copies l u).common_zero_germs (SelectedSignedStageControls.cells l)
        (SelectedSignedStageControls.cutoff_support l) (not_exists.mp hk)).1.self_of_nhds]
      simp [normalDot]
  · have ht : (copies l u).common.amplitude n x = 0 :=
      (SelectedWaveRegularityData.signed_common_raw_zero_outside l (request B u) n hx.1 hr).1
    rw [ht]
    simp [normalDot]

/-- Smoothness of the current potential on positive native radii. -/
theorem potential_smooth (l : SignedLabel B N0) (u : CorrectionState.State Point)
    {α : ℝ} (ha : AmplitudeBound l u α) (n : ℕ) :
    ContDiffOn ℝ ∞ (potential l u n) SelectedWaveRegularityData.positiveDomain :=
  CurlClassBounds.vectorPotential_contDiffOn
    (SelectedWaveRegularityData.positive_geometry l n)
    ((SelectedSignedStageControls.parameters l).base.frequency n)
    (SelectedWaveRegularityData.positive_phase l n)
    ((SelectedWaveRegularityData.signed_raw_full_regular l (request B u) ha n).1.mono
      inter_subset_left)
    (fun _ hx ↦ SelectedPrimaryCoherence.piece_normal_ne standardRegion l.2 l.1 n hx.2)

/-- The real current cylindrical curl is the stored exact signed block. -/
private theorem native_curl (l : SignedLabel B N0) (u : CorrectionState.State Point)
    {α : ℝ} (ha : AmplitudeBound l u α) (n : ℕ) {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularityData.positiveDomain) :
    CurlClassBounds.cylindricalCurl ((SelectedSignedStageControls.parameters l).base.radius n)
      ((SelectedSignedStageControls.directions B).radialField n)
      (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
      ((SelectedSignedStageControls.directions B).axialField SelectedSignedStageControls.fullStrip
        n)
      (potential l u n) x =
    vectorMode ((SelectedSignedStageControls.parameters l).base.frequency n)
      ((SelectedSignedStageControls.parameters l).base.phase n)
      (((copies l u).commonCorrected SelectedSignedStageControls.fullStrip
        (SelectedSignedStageControls.directions B)).amplitude n) x :=
  CurlClassBounds.cylindricalCurl_vectorPotential
    (SelectedWaveRegularityData.positive_geometry l n)
    (chartCoefficients_frequency_pos l.2 l.1 n).ne'
    (SelectedWaveRegularityData.positive_phase l n)
    ((SelectedWaveRegularityData.signed_raw_full_regular l (request B u) ha n).1.mono
      inter_subset_left)
    (fun _ hy ↦ SelectedPrimaryCoherence.piece_normal_ne standardRegion l.2 l.1 n hy.2)
    (fun _ hy ↦ common_tangent l u n hy) hx

/-- The current potential expressed in the selected Cartesian polar chart. -/
noncomputable def currentPotential (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (a : ℝ) (i : PolarCharts.Index) : VelocityField :=
  PhysicalCurlCovariance.cartesianPotential a i (cylindricalPotential l u n)

/-- Points of the prefix source domain map into the positive native domain. -/
theorem nativePoint_mem (n : ℕ) {z : SpaceTime}
    (hz : z ∈ SelectedPhysicalPrefixFields.source n) :
    nativePoint n z ∈ SelectedWaveRegularityData.positiveDomain :=
  ⟨⟨hz.2.1.1, mem_univ _⟩, hz.2.1.2, standardRegion.time_pos _ hz.2.1.1⟩

/-- The cylindrical current potential is smooth on the prefix source domain. -/
private theorem cylindricalPotential_smoothAt (l : SignedLabel B N0)
    (u : CorrectionState.State Point) {α : ℝ} (ha : AmplitudeBound l u α)
    (n : ℕ) {z : SpaceTime} (hz : z ∈ SelectedPhysicalPrefixFields.source n) :
    ContDiffAt ℝ ∞ (cylindricalPotential l u n) z :=
  (((potential_smooth l u ha n).contDiffAt
    (SelectedWaveRegularityData.positiveDomain_open.mem_nhds (nativePoint_mem n hz))).comp z
      (nativePoint_smoothAt n z hz.1)).const_smul (ChartScales.Q n ^ (-h))

/-- Swapping slow coordinates changes the input order, not the vector components. -/
private theorem reindexed_curl (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (y : FullPoint) :
    CurlClassBounds.cylindricalCurl PhysicalResidualBridge.ScaledGraph.radius
      (SelectedCandidateConstruction.graph n).radial
      PhysicalResidualBridge.ScaledGraph.angular
        (SelectedCandidateConstruction.graph n).axial
      (fun x ↦ potential l u n (PhysicalResidualTZ.swapCylinder x)) y =
    CurlClassBounds.cylindricalCurl ((SelectedSignedStageControls.parameters l).base.radius n)
      ((SelectedSignedStageControls.directions B).radialField n)
      (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
      ((SelectedSignedStageControls.directions B).axialField SelectedSignedStageControls.fullStrip
        n)
      (potential l u n) (PhysicalResidualTZ.swapCylinder y) := by
  have he := SelectedPrimaryCoherence.cylindricalCurl_equiv
    PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv one_ne_zero
    (fun x : FullPoint ↦ x.1.1) PhysicalResidualBridge.ScaledGraph.radius
    ((PrimaryResidualClass.directions (commonContext B)).radialField n)
    (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
    ((PrimaryResidualClass.directions (commonContext B)).axialField
      SelectedSignedStageControls.fullStrip n)
    (SelectedCandidateConstruction.graph n).radial
    PhysicalResidualBridge.ScaledGraph.angular (SelectedCandidateConstruction.graph n).axial
    (fun _ ↦ (one_mul _).symm)
    (fun x ↦ by
      simp only [one_smul]
      exact SelectedPrimaryCoherence.chart_radial_swap B n x)
    (fun _ ↦ rfl)
    (fun x ↦ by
      simp only [one_smul]
      exact SelectedPrimaryCoherence.chart_axial_swap B n standardRegion x)
    1 (fun x ↦ potential l u n (PhysicalResidualTZ.swapCylinder x))
    (PhysicalResidualTZ.swapCylinder y)
  simp only [one_mul, one_smul] at he
  exact he.symm

/-- Real part of the native curl identity, component by component. -/
private theorem native_curl_real (l : SignedLabel B N0) (u : CorrectionState.State Point)
    {α : ℝ} (ha : AmplitudeBound l u α) (n : ℕ) {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularityData.positiveDomain) (j : Fin 3) :
    (CurlClassBounds.cylindricalCurl ((SelectedSignedStageControls.parameters l).base.radius n)
      ((SelectedSignedStageControls.directions B).radialField n)
      (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
      ((SelectedSignedStageControls.directions B).axialField SelectedSignedStageControls.fullStrip
        n)
      (potential l u n) x j).re =
    ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
      (request B u)).oscillation n x j := by
  rw [native_curl l u ha n hx]
  have he := congrFun (congrFun (congrFun
    (SelectedWaveRegularityData.signedAngles l SelectedPrimaryBounds.strip
      SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord
          (commonContext B) u).block_eq_mode
        n) x) j
  exact he.symm

/-- At a valid current cylindrical chart, the constructed Cartesian potential
has exactly the physical signed velocity as its curl. -/
private theorem currentPotential_curl_forward (l : SignedLabel B N0)
    (u : CorrectionState.State Point) {α : ℝ} (hamp : AmplitudeBound l u α)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {z : SpaceTime}
    (hc : z ∈ PhysicalCurlCovariance.validCylindrical a i)
    (hz : z ∈ SelectedPhysicalPrefixFields.source n) :
    SpatialCurl.spatialCurl (currentPotential l u n a i)
        (z.1, CylindricalResidual.chart z.2) =
      CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
          (((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip
            (request B u)).oscillation n)) (z.1, CylindricalResidual.chart z.2) := by
  let G := SelectedCandidateConstruction.graph n
  have hx := nativePoint_mem n hz
  have hpot := (potential_smooth l u hamp n).contDiffAt
    (SelectedWaveRegularityData.positiveDomain_open.mem_nhds hx)
  have hl : 0 < G.radialScale := Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  have hB : ∀ j, DifferentiableAt ℝ
      (fun y : FullPoint ↦ potential l u n (PhysicalResidualTZ.swapCylinder y) j) (G.map z) := by
    intro j
    exact (differentiableAt_pi.mp ((hpot.comp (G.map z)
      PhysicalResidualTZ.swapCylinder.contDiff.contDiffAt).differentiableAt (by simp))) j
  have hA : DifferentiableAt ℝ (currentPotential l u n a i)
      (z.1, CylindricalResidual.chart z.2) := by
    apply (PhysicalCurlCovariance.cartesianPotential_smoothAt ha i ?_).differentiableAt (by simp)
    rw [PhysicalCurlCovariance.polarCoordinates_forward ha i hc]
    exact cylindricalPotential_smoothAt l u hamp n hz
  have hrep := PhysicalCurlCovariance.cartesianPotential_forward_germ ha i
    (cylindricalPotential l u n) hc
  have he : CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl (currentPotential l u n a i)
        (z.1, CylindricalResidual.chart z.2)) =
      CyclePhysicalPrefixes.velocityMap G
        (((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip
          (request B u)).oscillation n) z := by
    ext j
    have ht := PhysicalCurlCovariance.ScaledGraph.physical_curl G hl hc.1 hB
      (ChartScales.Q n ^ (-h)) hA (by
        simp only [currentPotential, cylindricalPotential, rescaledPotential, nativePoint,
          PhysicalCurlCovariance.ScaledGraph.realPotential,
          PhysicalCurlCovariance.ScaledGraph.complexPotential, G] at hrep ⊢
        exact hrep) j
    rw [reindexed_curl l u n] at ht
    have hr := native_curl_real l u hamp n hx j
    change (CurlClassBounds.cylindricalCurl _ _ _ _ (potential l u n)
      (PhysicalResidualTZ.swapCylinder (G.map (z.1, z.2))) j).re = _ at hr
    rw [hr] at ht
    rw [show ChartScales.Q n ^ (-h) * G.radialScale = G.velocityScale from
      PhysicalCurlCovariance.commonGraph_curlScale (ChartScales.Q_pos n) h (CommonWindow.index h n)]
          at ht
    simp only [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
      PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply] at ht ⊢
    exact ht
  change _ = CylindricalResidual.frame
    (PhysicalCurlCovariance.polarInput a i (z.1, CylindricalResidual.chart z.2)).2
    (CyclePhysicalPrefixes.velocityMap G
      (((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (request B u)).oscillation n)
      (PhysicalCurlCovariance.polarCoordinates a i (z.1, CylindricalResidual.chart z.2)))
  rw [PhysicalCurlCovariance.polarInput_forward ha i hc,
    PhysicalCurlCovariance.polarCoordinates_forward ha i hc]
  simpa only [CylindricalResidual.frame_inverse'] using
    congrArg (CylindricalResidual.frame (z.2 1)) he

/-- The curl of a finite label sum of current potentials is the polar velocity
map of the summed oscillations. -/
theorem currentPotential_sum_curl_map (s : Finset (SignedLabel B N0))
    (u : CorrectionState.State Point) {α : ℝ}
    (hamp : ∀ l ∈ s, AmplitudeBound l u α)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {qbig : ℝ} {z : SpaceTime}
    (hz : z ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SpatialCurl.spatialCurl (fun w ↦ ∑ l ∈ s, currentPotential l u n a i w) z =
      CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
          (∑ l ∈ s, ((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip (request B u)).oscillation n)) z := by
  rw [PhysicalParticularWave.spatialCurl_finset_sum s (fun l ↦ currentPotential l u n a i)
      (fun l hl ↦
    (PhysicalCurlCovariance.cartesianPotential_smoothAt ha i
      (cylindricalPotential_smoothAt l u (hamp l hl) n hz.2.2)).differentiableAt (by simp))]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simpa only [SelectedMeanPotentialRealization.polarCoordinates_back ha i hz.2.1] using
    currentPotential_curl_forward l u (hamp l hl) n ha i
      (SelectedMeanPotentialRealization.polarCoordinates_valid ha i hz.2.1) hz.2.2

/-! ## Integer angular periodicity and independence of the inverse chart -/

/-- The native point of a cylindrical point carries its angle unchanged. -/
private theorem nativePoint_angle (n : ℕ) (t r θ z : ℝ) :
    nativePoint n (t, AxisymmetricResidual.pack r θ z) =
      ((nativePoint n (t, AxisymmetricResidual.pack r 0 z)).1, θ) := by
  simp only [nativePoint, PhysicalResidualBridge.ScaledGraph.map,
    PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
    AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
    AxisymmetricResidual.pack_two]

/-- The cylindrical potential is `2π`-periodic in the angle. -/
private theorem cylindricalPotential_periodic (l : SignedLabel B N0)
    (u : CorrectionState.State Point) (n : ℕ) (t r z : ℝ) :
    Function.Periodic (fun θ ↦ cylindricalPotential l u n
      (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi) := by
  intro θ
  let H := SelectedWaveRegularityData.signedAngles l SelectedPrimaryBounds.strip
    SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord (commonContext B) u
  have ha := (copies l u).common_amplitude_invariant ((0 : Point), (1 : ℝ))
    (fun n k ↦ H.cutoff k n) H.raw_invariant n
  have he := PhysicalCurlCovariance.vectorPotential_fullTurn
    (Vθ := fun _ ↦ (SelectedSignedStageControls.directions B).angular)
    (Vz :=
      (SelectedSignedStageControls.directions B).axialField SelectedSignedStageControls.fullStrip n)
    ((SelectedSignedStageControls.parameters l).angularFrequency n)
    (H.radius n) (H.radial n) (by intro x t; rfl)
    (by intro x t; rfl) (H.phase n) ha (H.frequency_slope n)
    ((nativePoint n (t, AxisymmetricResidual.pack r 0 z)).1, θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one, add_zero] at he
  simp only [cylindricalPotential, rescaledPotential]
  rw [nativePoint_angle n t r (θ + 2 * Real.pi) z, nativePoint_angle n t r θ z]
  exact congrArg (fun v ↦ ChartScales.Q n ^ (-h) • v) he

/-- The current potential agrees on overlapping Cartesian polar charts. -/
theorem currentPotential_overlap (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : PolarCharts.Index)
    {z : SpaceTime} (hi : z ∈ SelectedMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ SelectedMeanPotentialRealization.cartesianDomain b j) :
    currentPotential l u n a i z = currentPotential l u n b j z := by
  let f : Plane → ℝ^3 := fun p ↦ CylindricalResidual.frame p.2
    (PhysicalCurlCovariance.realVector
      (cylindricalPotential l u n (z.1, AxisymmetricResidual.pack p.1 p.2 (z.2 2))))
  have hf (r : ℝ) : Function.Periodic (fun θ ↦ f (r, θ)) (2 * Real.pi) := by
    intro θ
    dsimp only [f]
    rw [PhysicalCurlCovariance.frame_periodic θ]
    exact congrArg _ (congrArg _ (cylindricalPotential_periodic l u n z.1 r (z.2 2) θ))
  change f (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection z)) =
    f (PolarCharts.chart b j (PhysicalGraphBounds.radialProjection z))
  rw [PolarCharts.chart_eq_localChart ha i hi, PolarCharts.chart_eq_localChart hb j hj]
  exact PolarCharts.localChart_periodic_agree f hf i j
    ((div_pos ha (by norm_num : (0 : ℝ) < 4)).trans hi)
    ((div_pos hb (by norm_num : (0 : ℝ) < 4)).trans hj)

/-! ## The pressure mode -/

/-- The real part of the pressure mode is the oscillatory pressure of the exact block. -/
private theorem pressureMode_eq_exact (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (x : FullPoint) :
    (pressureMode l u n x).re =
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (request B u)).oscillatoryPressure n x := by
  let H := SelectedWaveRegularityData.signedAngles l SelectedPrimaryBounds.strip
    SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord (commonContext B) u
  have he := (SelectedSignedCommonDynamics.exact_represents (request B u) H.request l).2
  exact (congrFun (congrFun he n) x).symm

/-- The current pressure expressed in the selected Cartesian polar chart. -/
noncomputable def currentPressure (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (a : ℝ) (i : PolarCharts.Index) : PressureField :=
  fun z ↦ (cylindricalPressureMode l u n (PhysicalCurlCovariance.polarCoordinates a i z)).re

/-- The current pressure is the polar pressure map of the exact oscillatory pressure. -/
theorem currentPressure_eq (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (a : ℝ) (i : PolarCharts.Index) :
    currentPressure l u n a i =
      CyclePhysicalPrefixes.polarPressureMap a i
        (CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n)
          (((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip
            (request B u)).oscillatoryPressure n)) := by
  funext z
  change ((ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h))) •
    pressureMode l u n (nativePoint n (PhysicalCurlCovariance.polarCoordinates a i z))).re =
    (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 * _
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, pressureMode_eq_exact]
  congr 1
  cas using ChartScales.Q_pos n

/-- The real cylindrical pressure mode is `2π`-periodic in the angle. -/
private theorem realCylindricalPressure_periodic (l : SignedLabel B N0)
    (u : CorrectionState.State Point) (n : ℕ) (t r z : ℝ) :
    Function.Periodic (fun θ ↦
      (cylindricalPressureMode l u n (t, AxisymmetricResidual.pack r θ z)).re)
      (2 * Real.pi) := by
  intro θ
  simp only [cylindricalPressureMode, rescaledPressureMode]
  rw [nativePoint_angle n t r (θ + 2 * Real.pi) z, nativePoint_angle n t r θ z]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [pressureMode_eq_exact, pressureMode_eq_exact]
  exact congrArg (ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) * ·)
    (congrArg Complex.re (HarmonicFields.field_angular_periodic _ _ _ _ _ θ))

/-- The current pressure agrees on overlapping Cartesian polar charts. -/
theorem currentPressure_overlap (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : PolarCharts.Index)
    {z : SpaceTime} (hi : z ∈ SelectedMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ SelectedMeanPotentialRealization.cartesianDomain b j) :
    currentPressure l u n a i z = currentPressure l u n b j z := by
  let f : Plane → ℝ := fun p ↦
    (cylindricalPressureMode l u n (z.1, AxisymmetricResidual.pack p.1 p.2 (z.2 2))).re
  change f (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection z)) =
    f (PolarCharts.chart b j (PhysicalGraphBounds.radialProjection z))
  rw [PolarCharts.chart_eq_localChart ha i hi, PolarCharts.chart_eq_localChart hb j hj]
  exact PolarCharts.localChart_periodic_agree f
    (fun r ↦ realCylindricalPressure_periodic l u n z.1 r (z.2 2)) i j
    ((div_pos ha (by norm_num : (0 : ℝ) < 4)).trans hi)
    ((div_pos hb (by norm_num : (0 : ℝ) < 4)).trans hj)

end NavierStokes.CurrentSignedCurl
