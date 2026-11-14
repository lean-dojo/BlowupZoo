/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Initialization

/-!
# Refined support of the initial state

Definition 9.4 asks the stage-zero state of Proposition 9.5 to carry the source supports of
Proposition 9.3. The broad label carrier of `SelectedInitialization` keeps the slow spatial
mask and the fast source rectangle. The primary fields have two further cutoffs: the moving
radial attachment, which confines the similarity radius to the target interval, and the
dyadic cutoff of the original label, which confines its native scale `Q` to `[1/2, 2]`. The
refined carrier is the closure of the positive-time points meeting all three conditions. At
positive time the closure adds nothing, so no continuity of the similarity coordinate at
time zero is needed.

## Main definitions

* `refinedCarrier`: the refined carrier of a label and band, the closure of `positiveCore`.

## Main results

* `mem_refinedCarrier_iff`: at positive time, membership is the three defining conditions.
* `initial_inputSupport`: the seed coefficients are supported in the refined carrier.
* `initial_invariant`: the analytic cycle invariant with the refined carrier as support.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: the source supports of Proposition 9.3 for the state at stage 0 of
  Proposition 9.5.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace NavierStokes.SelectedCoreSupport

open CorrectionInitialization

/-- The similarity radius `r / q(t)` of a point, with `q` the length scale of exponent `2h`. -/
noncomputable def radialRatio (x : Point) : ℝ :=
  x.1 / VariableGaugeMean.qLength (2 * SelectedPrimary.h) x.2.1

/-- The native similarity scale `Q` of the original label at a point, read in that label's own chart
rather than in the current chart. -/
noncomputable def nativeQ {B N0 : ℕ} (l : Index B N0) (n : ℕ) (x : Point) : ℝ :=
  SimilarityHomogeneity.chartQ SelectedPrimary.h
    (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x))

/-- Positive-time points of the broad label carrier whose similarity radius lies in the target
radial interval and whose native scale lies in `[1/2, 2]`. -/
noncomputable def positiveCore {B N0 : ℕ} (l : Index B N0) (n : ℕ) : Set Point :=
  {x | 0 < x.2.1.1 ∧ x ∈ SelectedInitialization.labelCarrier l n ∧
    radialRatio x ∈ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
    nativeQ l n x ∈ Icc (1 / 2 : ℝ) 2}

/-- The refined carrier of a label and band: the closure of `positiveCore`. -/
noncomputable def refinedCarrier {B N0 : ℕ} (l : Index B N0) (n : ℕ) : Set Point :=
  closure (positiveCore l n)

/-- The refined carrier is closed. -/
theorem refinedCarrier_closed {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    IsClosed (refinedCarrier l n) := isClosed_closure

/-- The refined carrier lies inside the broad label carrier. -/
theorem refinedCarrier_subset_broad {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    refinedCarrier l n ⊆ SelectedInitialization.labelCarrier l n :=
  closure_minimal (fun _ hx ↦ hx.2.1) (SelectedInitialization.labelCarrier_closed l n)

/-- At positive time, membership in the refined carrier is exactly the three defining conditions:
taking the closure adds no points there. -/
theorem mem_refinedCarrier_iff {B N0 : ℕ} (l : Index B N0) (n : ℕ)
    {x : Point} (hT : 0 < x.2.1.1) :
    x ∈ refinedCarrier l n ↔ x ∈ SelectedInitialization.labelCarrier l n ∧
      radialRatio x ∈ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
      nativeQ l n x ∈ Icc (1 / 2 : ℝ) 2 := by
  have radialRatio_continuousAt {x : Point} (hT : 0 < x.2.1.1) :
      ContinuousAt radialRatio x := by
    have hh : 0 < 2 * SelectedPrimary.h := by linarith [SelectedPrimary.outgoing.data.h_pos]
    have hh1 : 2 * SelectedPrimary.h < 1 := by linarith [SelectedPrimary.outgoing.data.h_lt_half]
    have hc : ContDiffAt ℝ ∞ (VariableGaugeMean.qLength (2 * SelectedPrimary.h)) x.2.1 :=
      (VariableGaugeMean.qLength_contDiffOn hh hh1).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hT)
    have hd : ContinuousAt (fun y : Point ↦
        VariableGaugeMean.qLength (2 * SelectedPrimary.h) y.2.1) x := by fun_prop
    exact (show ContinuousAt (fun y : Point ↦ y.1) x from continuousAt_fst).div hd
      (VariableGaugeMean.qLength_pos hh hh1 hT).ne'
  have nativeQ_continuousAt {B N0 : ℕ} (l : Index B N0) (n : ℕ)
      {x : Point} (hT : 0 < x.2.1.1) : ContinuousAt (nativeQ l n) x := by
    have hh : 0 < 2 * SelectedPrimary.h := by linarith [SelectedPrimary.outgoing.data.h_pos]
    have hh1 : 2 * SelectedPrimary.h < 1 := by linarith [SelectedPrimary.outgoing.data.h_lt_half]
    have ht : 0 < (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x)).2.2 :=
      div_pos (mul_pos (ChartScales.Q_pos n) hT) (ChartScales.Q_pos _)
    have hs := ((SelectedPrimary.nativeSlow_smooth l.1).comp
      (SelectedPrimary.toAbsolute_smooth n)).continuous.continuousAt (x := x)
    exact (SimilarityCoordinates.coordinateQ_smooth hh hh1 ht).continuousAt.comp
      (hs.snd.snd.prodMk hs.snd.fst)
  constructor
  · intro hx
    refine ⟨refinedCarrier_subset_broad l n hx, ?_, ?_⟩
    · have hc := (radialRatio_continuousAt hT).continuousWithinAt.mem_closure hx
        (show MapsTo radialRatio (positiveCore l n)
          (Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) from fun _ hp ↦ hp.2.2.1)
      simpa only [isClosed_Icc.closure_eq] using hc
    · have hc := (nativeQ_continuousAt l n hT).continuousWithinAt.mem_closure hx
        (show MapsTo (nativeQ l n) (positiveCore l n) (Icc (1 / 2 : ℝ) 2)
          from fun _ hp ↦ hp.2.2.2)
      simpa only [isClosed_Icc.closure_eq] using hc
  · exact fun hx ↦ subset_closure ⟨hT, hx⟩

/-- A positive-time point meeting the three defining conditions lies in the refined carrier. -/
theorem mem_refinedCarrier_of_mem {B N0 : ℕ} (l : Index B N0) (n : ℕ)
    {x : Point} (hT : 0 < x.2.1.1) (hb : x ∈ SelectedInitialization.labelCarrier l n)
    (hr : radialRatio x ∈ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal))
    (hq : nativeQ l n x ∈ Icc (1 / 2 : ℝ) 2) : x ∈ refinedCarrier l n :=
  (mem_refinedCarrier_iff l n hT).2 ⟨hb, hr, hq⟩

section Cutoffs

variable {B N0 : ℕ}

/-- At positive time, every point in the support of the cut primary amplitude lies in the refined
carrier. -/
private theorem cut_amplitude_mem_refined (l : Index B N0) (n : ℕ)
    {x : SelectedPrimary.FullPoint} (hT : 0 < x.1.2.1.1)
    (hx : x ∈ support (((SelectedInitialization.primaryPiece l).coefficients.withCutoff
      (SelectedInitialization.primaryPiece l).cutoff).amplitude n)) :
    x.1 ∈ refinedCarrier l n := by
  have copy_radial_core (j : Fin 2) (L : SelectedPrimary.Label B N0)
      (n : ℕ) (k : TorusInverse.Frequency) {x : SelectedPrimary.FullPoint}
      (hT : 0 < x.1.2.1.1)
      (hx : WaveEdgeExtension.nativeRadius SelectedPrimary.h
        (SelectedPrimaryDynamics.copyPoint j L n k x) ∈
          Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
      radialRatio x.1 ∈ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
    have hr : 0 < x.1.1 := by
      by_contra hn
      have hnR : (SelectedPrimaryDynamics.copyPoint j L n k x).1.1 ≤ 0 := by
        change Real.sqrt (ChartScales.Q n) * x.1.1 /
          Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) ≤ 0
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_gt hn))
          (Real.sqrt_nonneg _)
      have hp := (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal).trans hx.1
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hnR (Real.sqrt_nonneg _))) hp
    have he : WaveEdgeExtension.nativeRadius SelectedPrimary.h
        (SelectedPrimaryDynamics.copyPoint j L n k x) = radialRatio x.1 :=
      SelectedPrimaryCoherence.amplitudeRadius_chart L n hT hr
    rwa [he] at hx
  have attached_velocity_core (j : Fin 2) (L : SelectedPrimary.Label B N0)
      {x : SelectedSignedGeometry.Native} (hx : SelectedPrimary.attachedRawVelocity j L x ≠ 0) :
      WaveEdgeExtension.nativeRadius SelectedPrimary.h x ∈
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
      SimilarityHomogeneity.chartQ SelectedPrimary.h x.1 ∈ Ioo (1 / 2 : ℝ) 2 := by
    have rawVelocity_nativeQ (j : Fin 2) (L : SelectedPrimary.Label B N0)
        {x : SelectedSignedGeometry.Native} (hx : SelectedPrimary.rawVelocity j L x ≠ 0) :
        SimilarityHomogeneity.chartQ SelectedPrimary.h x.1 ∈ Ioo (1 / 2 : ℝ) 2 := by
      have hm : SelectedPrimary.spatialMask L x.1 ≠ 0 := by
        intro hz
        exact hx (by simp [SelectedPrimary.rawVelocity, PartitionedCovariance.amplitude, hz])
      exact SelectedPrimary.spatialMask_q_range L x.1 hm
    have hr : SelectedPrimary.rawVelocity j L x ≠ 0 := by
      intro hz
      exact hx (by simp [SelectedPrimary.attachedRawVelocity, WaveEdgeExtension.nativeExtension,
        WaveEdgeExtension.extension, SelectedPrimary.outerRawVelocity, hz])
    refine ⟨?_, rawVelocity_nativeQ j L hr⟩
    by_contra hn
    exact hx (WaveEdgeExtension.nativeExtension_outside SelectedPrimary.nominal _ hn)
  have hb := SelectedInitialization.cut_amplitude_source_support l n hx
  by_cases hc : ∃ k : TorusInverse.Frequency,
      (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x).2 ∈ (SelectedPrimary.clockWindow l.1).core
  · obtain ⟨k, hk⟩ := hc
    have ha := (SelectedPrimaryDynamics.amplitude_germ l.2 l.1 n k hk).eq_of_nhds
    have hv : SelectedPrimary.attachedRawVelocity l.2 l.1
        (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x) ≠ 0 := by
      intro hz
      apply hx
      change SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x = 0
      rw [ha]
      simp only [SelectedPrimaryDynamics.copyAmplitude, hz, map_zero, smul_zero]
    obtain ⟨hr, hq⟩ := attached_velocity_core l.2 l.1 hv
    have hrad := copy_radial_core l.2 l.1 n k hT hr
    exact mem_refinedCarrier_of_mem l n hT hb ⟨hrad.1.le, hrad.2.le⟩ ⟨hq.1.le, hq.2.le⟩
  · have hz :=
      (SelectedPrimaryDynamics.coefficient_zero_germs l.2 l.1 n (not_exists.mp hc)).1.eq_of_nhds
    exact (hx (by
      change SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x = 0
      rw [hz, smul_zero])).elim

/-- The primary pressure oscillation vanishes at positive-time points outside the refined carrier,
since the cut pressure is supported inside the amplitude support. -/
private theorem primary_pressure_zero (l : Index B N0) (n : ℕ) {x : Point}
    (hT : 0 < x.2.1.1) (hx : x ∉ refinedCarrier l n) (θ : ℝ) :
    (SelectedInitialization.primaryBlock l).oscillatoryPressure n (x, θ) = 0 := by
  rw [(SelectedInitialization.primaryBlock_represents l).2]
  have hp : (SelectedInitialization.primaryPiece l).exactCoefficients.pressure n (x, θ) = 0 := by
    by_contra hn
    exact hx (cut_amplitude_mem_refined l n hT
      (SelectedPrimaryDynamics.cut_pressure_support_subset_amplitude l.2 l.1
        (SelectedPrimary.chartCutoff l.2 l.1) n hn))
  simp only [PrimaryPiece.pressure, HarmonicCalculus.mode, hp, zero_mul, Complex.zero_re]

/-- The seed velocity, pressure, Gaussian and alias coefficients are supported in the refined
carrier. The support is proved for the constructed seed, not assumed at initialization. -/
private theorem initial_inputSupport (l : Index B N0) :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain (refinedCarrier l)
      (SelectedInitialization.primaryBlock l)
        (SelectedInitialization.gaussianBlock l).velocity 0 := by
  have chartGaussian_mem_refined (l : Index B N0) (n : ℕ)
      {x : SelectedPrimary.FullPoint} (hT : 0 < x.1.2.1.1)
      (hx : SelectedInitialExcluded.chartGaussian (l.2, l.1) n x ≠ 0) :
      x.1 ∈ refinedCarrier l n :=
    cut_amplitude_mem_refined l n hT
      (SelectedInitialExcluded.chartGaussian_cut_support (l.2, l.1) n hx)
  have cut_amplitude_zero_germ (l : Index B N0) (n : ℕ)
      {x : SelectedPrimary.FullPoint} (hT : 0 < x.1.2.1.1)
      (hx : x.1 ∉ refinedCarrier l n) :
      ((SelectedInitialization.primaryPiece l).coefficients.withCutoff
        (SelectedInitialization.primaryPiece l).cutoff).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have ht : ∀ᶠ y : SelectedPrimary.FullPoint in 𝓝 x, 0 < y.1.2.1.1 :=
      (isOpen_lt continuous_const continuous_fst.snd.fst.fst).mem_nhds hT
    have hs : ∀ᶠ y : SelectedPrimary.FullPoint in 𝓝 x, y.1 ∉ refinedCarrier l n :=
      ((refinedCarrier_closed l n).preimage continuous_fst).isOpen_compl.mem_nhds hx
    filter_upwards [ht, hs] with y hyT hys
    by_contra hn
    exact hys (cut_amplitude_mem_refined l n hyT hn)
  have gaussian_velocity_zero (l : Index B N0) (n : ℕ) {x : Point}
      (hT : 0 < x.2.1.1) (hx : x ∉ refinedCarrier l n) (θ : ℝ) :
      (SelectedInitialization.gaussianBlock l).oscillation n (x, θ) = 0 := by
    rw [SelectedInitialization.gaussianBlock_represents]
    have hg : SelectedInitialExcluded.chartGaussian (l.2, l.1) n (x, θ) = 0 := by grind
    funext i
    change (SelectedInitialExcluded.chartGaussian (l.2, l.1) n (x, θ) i * _).re = _
    simp only [hg, Pi.zero_apply, zero_mul, Complex.zero_re]
  have primary_velocity_zero (l : Index B N0) (n : ℕ) {x : Point}
      (hT : 0 < x.2.1.1) (hx : x ∉ refinedCarrier l n) (θ : ℝ) :
      (SelectedInitialization.primaryBlock l).oscillation n (x, θ) = 0 := by
    rw [(SelectedInitialization.primaryBlock_represents l).1]
    have ht := (SelectedInitialization.primaryPiece l).velocity_tsupport_subset_tangent n
    have ha := cut_amplitude_zero_germ l n (x := (x, θ)) hT hx
    exact (notMem_tsupport_iff_eventuallyEq.mp
      (fun hz ↦ (notMem_tsupport_iff_eventuallyEq.mpr ha) (ht hz))).eq_of_nhds
  apply HarmonicSourceSupport.InputSupportOn.of_fields _ _ _
    (SelectedInitialMean.angularMode_ne_zero l)
  · intro n x hx hn θ i
    exact congrFun (primary_velocity_zero l n
      (SelectedInitialization.geometry.region.time_pos _ hx) hn θ) i
  · intro n x hx hn θ
    exact primary_pressure_zero l n (SelectedInitialization.geometry.region.time_pos _ hx) hn θ
  · intro n x hx hn θ i
    exact congrFun (gaussian_velocity_zero l n
      (SelectedInitialization.geometry.region.time_pos _ hx) hn θ) i
  · intro n x _ _ θ i
    simp [HarmonicResidual.vectorField, HarmonicResidual.field_zero]

end Cutoffs

/-- The initialized cycle state satisfies the analytic cycle invariant with the refined carrier as
support. -/
theorem initial_invariant (B N0 : ℕ) :
    CorrectionStep.CycleAnalyticInvariant SelectedInitialization.geometry
      (SelectedPrimary.commonContext B)
      (SelectedInitialization.tangentBlock (B := B) (N0 := N0))
      SelectedInitialization.envelope refinedCarrier (1 / 5)
      (SelectedInitialization.initialCycleState B N0) :=
  SelectedInitialization.initial_invariant B N0 initial_inputSupport

end NavierStokes.SelectedCoreSupport
