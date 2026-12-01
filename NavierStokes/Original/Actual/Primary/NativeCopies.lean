/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Iteration.Localization.Bounds
import NavierStokes.Iteration.Uniform.BlockBounds
import NavierStokes.Original.Actual.Primary.PhaseDefect

/-!
# Native copies of the chosen primary waves

The native attachments of Lemma 7.1 of the paper, for the primary waves chosen by
`SelectedPrimary.choice`, are transported to the lattice copies of the common torus of
Section 6.3. Each copy is an affine map whose linear part is bounded by `copyCost` times the
slow scale, so the finite-jet constants of the attachments pass to every copy while the moving
edge weight and the pulse envelope are kept. The periodized velocity and pressure are identified
with the chart coefficients, the Gaussian cutoff of Section 7.4 is handled copy by copy, and
the tangent blocks are shown to be uniform wave classes. Every constant is fixed before the
orientation, the spatial label, the band and the lattice copy are chosen.

## Main definitions

* `copyPoint`, `copyLinear`: the affine copy map of a lattice copy and its linear part.
* `copied`, `periodized`: a native field moved to one copy, and its sum over all copies.
* `envelope`, `fullEnvelope`: the pulse envelope of a label, on native and full points.

## Main results

* `copied_uniformLocalJets`: copies keep uniform finite-jet bounds.
* `periodized_velocity_eq`, `periodized_pressure_eq`: the copy sums are the chart coefficients.
* `chart_cut_amplitude_uniform`, `chart_cut_pressure_uniform`: the Gaussian-cut coefficients
  are uniform, since the copy sums keep uniform finite-jet bounds as well.
* `tangent_block_uniform`: the tangent blocks are uniform wave classes.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the phases and frames with polynomial bounds in `S∗` on every rectangle; Section 6.3:
  the common torus; Section 7.2: the envelope (7.12).
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedGeometry (Native)

noncomputable section

namespace NavierStokes.SelectedPrimaryBounds

open Set Function Filter WeightedClasses PhaseJetBounds PrimaryCopyBounds
open CorrectionInitialization
open scoped ContDiff Topology BigOperators

/-- The standard slow region at scale `2 h` of the chosen outgoing data. -/
noncomputable def region : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h) :=
  SelectedSignedGeometry.standardSlowRegion SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half

/-- The native strip of the nominal data on `region`, read in request points. -/
noncomputable def strip : StripData Point :=
  BaseContextAssembly.nativeStrip SelectedPrimary.nominal region

/-- The same strip read in native coordinates. -/
noncomputable def nativeStrip : StripData Native :=
  SelectedSignedGeometry.viewStrip SelectedPrimary.nominal region id

/-- A primary label together with its orientation sign. -/
abbrev SignedLabel (B N0 : ℕ) := Fin 2 × SelectedPrimary.Label B N0

section NativeBounds

variable (B N0 : ℕ)

/-- The outer slot localization is differentiated before periodization. -/
private theorem outer_velocity_jets (j : Fin 2) :
    NativeJets (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)
      (NativeBandExtension.velocityWeight SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos j)
      (fun L ↦ SelectedPrimary.outerRawVelocity j L) := by
  have hb := NativeBandExtension.bandVelocity_radial_jets SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
    SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector SelectedPrimary.temporalVector
    (SelectedPrimary.closedMargins B N0) j
    (((SelectedPrimary.preOuterVelocity_jets B N0 j).polynomial_smul
      (NativeBandExtension.pulseCutoff_native_polynomial SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).congr
      (fun L x _ ↦ (NativeBandExtension.bandVelocity_eq_outer SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
        SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector SelectedPrimary.temporalVector
        j L x).symm))
  exact hb.congr (fun L x _ ↦ congrFun (SelectedPrimary.bandVelocity_eq j L) x)

/-- The outer slot localization of the pressure is differentiated before periodization. -/
private theorem outer_pressure_jets (j : Fin 2) :
    NativeJets (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)
      (NativeBandExtension.pressureWeight SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos j)
      (fun L ↦ SelectedPrimary.outerRawPressure j L) := by
  have hb := NativeBandExtension.bandPressure_radial_jets SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
    SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector SelectedPrimary.temporalVector
    (SelectedPrimary.closedMargins B N0) j
    (((SelectedPrimary.preOuterPressure_jets B N0 j).polynomial_smul
      (NativeBandExtension.pulseCutoff_native_polynomial SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).congr
      (fun L x _ ↦ (NativeBandExtension.bandPressure_eq_outer SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
        SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector SelectedPrimary.temporalVector
        j L x).symm))
  exact hb.congr (fun L x _ ↦ congrFun (SelectedPrimary.bandPressure_eq j L) x)

end NativeBounds

section CopyGeometry

variable {B N0 : ℕ}

/-- The slot label of a signed primary label. -/
noncomputable def spatialLabel (l : SignedLabel B N0) : SlotColoring.Label :=
  PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label SelectedPrimary.nominal l.2) l.1

/-- Every spatial label lies at level at least four. -/
theorem label_large (l : SignedLabel B N0) : 4 ≤ (spatialLabel l).1 :=
  ((SelectedPrimary.choice B N0).prepared.large _ l.2.property).four_le

/-- The band `n` is active for `l`: it is positive and the cell band of `l` lies in the common
window of `n`. -/
noncomputable def Near (l : SignedLabel B N0) (n : ℕ) : Prop :=
  1 ≤ n ∧ BaseChartJets.cellBand l.2 ∈ CommonWindow.levels n

/-- An active band lies within four levels of the spatial label. -/
theorem near_distance {l : SignedLabel B N0} {n : ℕ} (hn : Near l n) :
    n ≤ (spatialLabel l).1 + 4 ∧ (spatialLabel l).1 ≤ n + 4 :=
  CommonWindow.distance hn.2

/-- The chart geometry of a signed label is the slot geometry at the native index shift. -/
private theorem geometry_eq (l : SignedLabel B N0) (n : ℕ) :
    SelectedPrimary.chartGeometry n l.1 l.2 =
      SelectedSignedGeometry.slotGeometry SelectedPrimary.slots SelectedPrimary.vectors_det
        (spatialLabel l)
        (ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2) -
          CommonWindow.index SelectedPrimary.h n) := by rfl

/-- The clock window of a label is the slot clock window of its cell band. -/
theorem clock_eq (l : SignedLabel B N0) :
    SelectedPrimary.clockWindow l.2 = SelectedSignedGeometry.clockWindow SelectedPrimary.slots
      (BaseChartJets.cellBand l.2) := rfl

/-- The affine copy map of lattice copy `k` for label `l` in band `n`. -/
noncomputable def copyPoint (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency) :
    Native → Native :=
  SelectedSignedGeometry.copyPoint SelectedPrimary.slots SelectedPrimary.vectors_det
    (spatialLabel l) n (CommonWindow.index SelectedPrimary.h n) k

/-- The linear part of `copyPoint`, independent of the lattice copy. -/
noncomputable def copyLinear (l : SignedLabel B N0) (n : ℕ) : Native →L[ℝ] Native :=
  SelectedSignedGeometry.copyLinear SelectedPrimary.slots SelectedPrimary.vectors_det
    (spatialLabel l) n (CommonWindow.index SelectedPrimary.h n)

/-- The copy map is its linear part plus its value at the origin. -/
theorem copyPoint_affine (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency) (x : Native) :
    copyPoint l n k x = copyLinear l n x + copyPoint l n k 0 :=
  SelectedSignedGeometry.copyPoint_affine _ _ _ _ _ _ _

/-- Each copy map is smooth. -/
theorem copyPoint_smooth (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency) :
    ContDiff ℝ ∞ (copyPoint l n k) := by
  have he : copyPoint l n k = fun x ↦ copyLinear l n x + copyPoint l n k 0 :=
    funext (copyPoint_affine l n k)
  rw [he]
  exact (copyLinear l n).contDiff.add contDiff_const

/-- The cost of one copy: the slow change cost plus 25 band-argument costs of the slot chart. -/
noncomputable def copyCost : ℝ :=
  SelectedSignedGeometry.slowChangeCost SelectedPrimary.h +
    25 * CommonCoverClass.bandArgumentCost
      (TorusAverages.slotChart SelectedPrimary.radialVector SelectedPrimary.temporalVector
          SelectedPrimary.vectors_det)
      (CommonWindow.gap SelectedPrimary.h + SlotColoring.nativeGap SelectedPrimary.h)

/-- The copy cost is at least one. -/
theorem copyCost_one : 1 ≤ copyCost := by
  have ha := SelectedSignedGeometry.slowChangeCost_one SelectedPrimary.h
  have hb := CommonCoverClass.bandArgumentCost_one_le
    (TorusAverages.slotChart SelectedPrimary.radialVector SelectedPrimary.temporalVector
        SelectedPrimary.vectors_det)
    (CommonWindow.gap SelectedPrimary.h + SlotColoring.nativeGap SelectedPrimary.h)
  unfold copyCost
  linarith

/-- On an active band the linear copy map has norm at most `copyCost` times the slow scale. -/
theorem copyLinear_bound {l : SignedLabel B N0} {n : ℕ} (hn : Near l n) :
    ‖copyLinear l n‖ ≤ copyCost * nativeStrip.slow n :=
  SelectedSignedGeometry.norm_copyLinear_le SelectedPrimary.slots SelectedPrimary.vectors_det
    SelectedPrimary.outgoing.data.h_pos.le
    (CommonWindow.indexBounds SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    hn.1 (label_large l) (near_distance hn).1 (near_distance hn).2

/-- The periodized cells of the copies of `l`, built from the clock core of its label. -/
noncomputable def copyCells (l : SignedLabel B N0) :
    PeriodizedWaveBounds.Cells Native TorusInverse.Frequency :=
  PeriodizedWaveBounds.nativeCells (fun n ↦ SelectedPrimary.chartGeometry n l.1 l.2)
    (fun _ ↦ (SelectedPrimary.clockWindow l.2).core)
    (fun _ ↦ (SelectedPrimary.clockWindow l.2).core_compact)
    (fun n ↦ by
      rw [geometry_eq, clock_eq]
      exact (SelectedSignedGeometry.clockWindow_injective SelectedPrimary.slots
          SelectedPrimary.vectors_det
        SelectedPrimary.outgoing.data.h_pos.le (label_large l) _).mono
          (Set.image_mono
              (SelectedSignedGeometry.clockWindow SelectedPrimary.slots _).core_subset_outer))

/-- The reference pulse envelope of Section 7.2 for the phase data of `l`. -/
noncomputable def pulseEnvelope (l : SignedLabel B N0) : ℝ → ℝ :=
  PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 l.1).lam l.2)
    ((SelectedPrimary.phases B N0 l.1).u l.2) ((SelectedPrimary.phases B N0 l.1).L l.2)

/-- The pulse envelope transported to band `n` along the chart geometry. -/
noncomputable def envelope (l : SignedLabel B N0) (n : ℕ) (x : Native) : ℝ :=
  WaveEnvelopeTransport.copyEnvelope (SelectedPrimary.chartGeometry n l.1 l.2)
      SelectedPrimary.slots.radius
    ((SelectedPrimary.phases B N0 l.1).L l.2) (pulseEnvelope l) x.2

/-- The transported envelope is nonnegative. -/
theorem envelope_nonneg (l : SignedLabel B N0) (n : ℕ) (x : Native) : 0 ≤ envelope l n x :=
  WaveEnvelopeTransport.copyEnvelope_nonneg _ _ _
    (fun t ↦ (PrimaryPulseBounds.referenceP_pos _ _ _ t).le) _

/-- On a copy cell the transported envelope is the pulse envelope at the copied time. -/
theorem envelope_copy (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {x : Native} (hx : x ∈ (copyCells l).carrier n k) :
    envelope l n x = pulseEnvelope l (copyPoint l n k x).2.2 := by
  have hs : WaveEnvelopeTransport.Separated (SelectedPrimary.chartGeometry n l.1 l.2)
      SelectedPrimary.slots.radius ((SelectedPrimary.phases B N0 l.1).L l.2) := by
    rw [SelectedPrimary.length_sign l.1 l.2, geometry_eq]
    exact SelectedSignedGeometry.slotGeometry_separated SelectedPrimary.slots
        SelectedPrimary.vectors_det
      SelectedPrimary.outgoing.data.h_pos.le (label_large l) _
  have hc : (SelectedPrimary.chartGeometry n l.1 l.2).coordinates k x.2 ∈
      WaveEnvelopeTransport.rectangle SelectedPrimary.slots.radius
          ((SelectedPrimary.phases B N0 l.1).L l.2) := by
    rw [SelectedPrimary.length_sign l.1 l.2]
    exact hx
  have he := WaveEnvelopeTransport.copyEnvelope_eq_copy hs (pulseEnvelope l) hc
  simp only [envelope, copyPoint, SelectedSignedGeometry.copyPoint] at he ⊢
  exact he

end CopyGeometry

section NativeCopyEstimates

variable {B N0 : ℕ}

/-- Copies of strip points lie in the open radial interior of the nominal data. -/
theorem copyPoint_radial (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {x : Native} (hx : x ∈ nativeStrip.domain) :
    copyPoint l n k x ∈ NativeBandExtension.radialInterior SelectedPrimary.nominal := by
  have hm := (SelectedSignedGeometry.viewStrip_mem SelectedPrimary.nominal region id x).mp hx
  have ht := BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal region hm
  have hr := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal region hm
  refine ⟨SelectedSignedGeometry.slowChange_time (ChartScales.Q_pos _) (ChartScales.Q_pos _) ht, ?_⟩
  change PrimaryTargetBounds.profileRadius SelectedPrimary.h
    (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2)) x.1) ∈
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
  rw [SelectedSignedGeometry.profileRadius_slowChange (ChartScales.Q_pos _) (ChartScales.Q_pos _)
      ht hr]
  exact ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal region _).mp hm).2

/-- The moving weight at a copied point equals the strip weight at the original point. -/
theorem copyPoint_weight (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {x : Native} (hx : x ∈ nativeStrip.domain) :
    PrimaryTargetBounds.movingWeight SelectedPrimary.nominal (copyPoint l n k x).1 =
      nativeStrip.zeta x := by
  have hm := (SelectedSignedGeometry.viewStrip_mem SelectedPrimary.nominal region id x).mp hx
  have ht := BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal region hm
  have hr := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal region hm
  change PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
    (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2)) x.1) = _
  rw [SelectedSignedGeometry.movingWeight_slowChange SelectedPrimary.nominal
    (ChartScales.Q_pos _) (ChartScales.Q_pos _) ht hr]
  exact (SelectedSignedGeometry.viewStrip_zeta SelectedPrimary.nominal region id x).symm

/-- On an active band the edge growth at a copied point is at most 25 times the strip growth. -/
theorem copyPoint_growth {l : SignedLabel B N0} {n : ℕ} (hn : Near l n)
    (k : TorusInverse.Frequency) {x : Native} (hx : x ∈ nativeStrip.domain) :
    (NativeBandExtension.radialDomain SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared).growth l.2 (copyPoint l n k x) ≤
        25 * nativeStrip.growth n x := by
  have hm := (SelectedSignedGeometry.viewStrip_mem SelectedPrimary.nominal region id x).mp hx
  have ht := BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal region hm
  have hr := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal region hm
  have hρ : WaveEdgeExtension.nativeRadius SelectedPrimary.h (copyPoint l n k x) =
      PrimaryTargetBounds.profileRadius SelectedPrimary.h x.1 :=
    SelectedSignedGeometry.profileRadius_slowChange (ChartScales.Q_pos _) (ChartScales.Q_pos _)
        ht hr
  rw [NativeBandExtension.radialDomain_growth]
  have hg : WaveEdgeExtension.edgeGrowth (WaveEdgeExtension.nativeRadius SelectedPrimary.h)
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (copyPoint l n k x) = max 1 (nativeStrip.delta x)⁻¹ := by
    unfold WaveEdgeExtension.edgeGrowth WaveEdgeExtension.logCoordinate
    rw [hρ]
    exact congrArg (fun d : ℝ ↦ max 1 d⁻¹)
      (SelectedSignedGeometry.viewStrip_delta SelectedPrimary.nominal region id x).symm
  rw [hg]
  have hS := PhysicalGraphBounds.S_ge_one hn.1
  have hs : BaseContextAssembly.slowScale (BaseChartJets.cellBand l.2) ≤
      25 * BaseContextAssembly.slowScale n := by
    unfold BaseContextAssembly.slowScale
    rw [max_eq_right hS]
    exact max_le (by linarith) (SelectedSignedGeometry.S_window_le hn.1 (near_distance hn).2)
  exact (mul_le_mul_of_nonneg_right hs (zero_le_one.trans (le_max_left 1 _))).trans_eq (by
    change (25 * BaseContextAssembly.slowScale n) * max 1 (nativeStrip.delta x)⁻¹ =
      25 * (BaseContextAssembly.slowScale n * max 1 (nativeStrip.delta x)⁻¹)
    ring)

/-- Powers of the band scale change by at most `powerBound (-(h α))` across a window of four
levels. -/
theorem epsilon_power_window {n m : ℕ} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) (α : ℝ) :
    ChartScales.epsilon SelectedPrimary.h m ^ α ≤
      SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * α)) *
        ChartScales.epsilon SelectedPrimary.h n ^ α := by
  have he : ChartScales.epsilon SelectedPrimary.h m ^ α /
      ChartScales.epsilon SelectedPrimary.h n ^ α =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m)
          (-(SelectedPrimary.h * α)) := by
    rw [ChartScales.epsilon, ChartScales.epsilon,
      ← Real.rpow_mul (ChartScales.Q_pos m).le, ← Real.rpow_mul (ChartScales.Q_pos n).le]
    simpa only [neg_neg] using (PhysicalParticularWave.ratioPower_neg_div
      (ChartScales.Q_pos n) (ChartScales.Q_pos m) (-(SelectedPrimary.h * α)))
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (ChartScales.epsilon_pos _ _) α), he]
  exact SelectedSignedGeometry.dyadic_ratioPower_le hnm hmn _

/-- The native weight: a band-scale power times the square root of the moving weight times the pulse
envelope. -/
noncomputable def nativeWeight (α : ℝ) (l : SignedLabel B N0) (x : Native) : ℝ :=
  ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) ^ α *
    Real.sqrt (PrimaryTargetBounds.movingWeight SelectedPrimary.nominal x.1) * pulseEnvelope l x.2.2

/-- The coefficient rescaling from the cell band of `l` to band `n`. -/
noncomputable def coefficientScale (a : ℝ) (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) a

/-- The coefficient rescaling is positive. -/
theorem coefficientScale_pos (a : ℝ) (l : SignedLabel B N0) (n : ℕ) :
    0 < coefficientScale a l n :=
      PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos _) (ChartScales.Q_pos _) _

/-- The field `f` at the copy map, rescaled by `coefficientScale`, and zero off the active bands. -/
noncomputable def copied {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → Native → E) (l : SignedLabel B N0) (n : ℕ)
    (k : TorusInverse.Frequency) (x : Native) : E := by
  classical
  exact if Near l n then coefficientScale a l n • f l (copyPoint l n k x) else 0

/-- Native jets of `f` give uniform local jets of the copied fields `copied a f`, with the
edge weight times the envelope as weight. Active-window comparisons are only needed where the
copy is present. -/
theorem copied_uniformLocalJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a α : ℝ} {f : SignedLabel B N0 → Native → E}
    (hf : NativeJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)) (nativeWeight α) f) :
    PeriodizedWaveBounds.UniformLocalJets nativeStrip
      (fun l n x ↦ Real.sqrt (nativeStrip.zeta x) * envelope l n x) α
      (fun l ↦ (copyCells l).carrier) (copied a f) := by
  let V := signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)
  have hs (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency) (x : Native)
      (hx : x ∈ nativeStrip.domain) : ContDiffAt ℝ ∞ (fun y ↦ f l (copyPoint l n k y)) x :=
    ((hf.smooth l).contDiffAt ((V.isOpen l).mem_nhds (copyPoint_radial l n k hx))).comp x
      (copyPoint_smooth l n k).contDiffAt
  refine ⟨?_, ?_⟩
  · intro l n k x hx _
    by_cases hn : Near l n
    · rw [show copied a f l n k = fun y ↦ coefficientScale a l n • f l (copyPoint l n k y) from
        funext (fun y ↦ ite_eq_left hn)]
      exact (hs l n k x hx).const_smul (coefficientScale a l n)
    · rw [show copied a f l n k = fun _ ↦ 0 from funext (fun _ ↦ ite_eq_right hn)]
      exact contDiffAt_const
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bound m
    let A := SelectedSignedGeometry.powerBound a *
        SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * α))
    have hcost := copyCost_one
    have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
      (SelectedSignedGeometry.powerBound_one _) (SelectedSignedGeometry.powerBound_one _)
    refine ⟨C * 25 ^ p * copyCost ^ m * A, by positivity, p + m, ?_⟩
    intro l n k x hx hk j hj
    by_cases hn : Near l n
    · have ht := copyPoint_radial l n k hx
      have hG := nativeStrip.one_le_growth n x
      have hW : 0 ≤ Real.sqrt (nativeStrip.zeta x) * envelope l n x :=
        mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg l n x)
      have hcost := copyCost_one
      have hS := nativeStrip.one_le_slow n
      have hB : 1 ≤ copyCost * nativeStrip.slow n := one_le_mul_of_one_le_of_one_le hcost hS
      have hlin : ‖copyLinear l n‖ ^ j ≤ copyCost ^ m * nativeStrip.growth n x ^ m := by
        calc
          _ ≤ (copyCost * nativeStrip.slow n) ^ m :=
            (pow_le_pow_left₀ (norm_nonneg _) (copyLinear_bound hn) j).trans
                (pow_le_pow_right₀ hB hj)
          _ ≤ (copyCost * nativeStrip.growth n x) ^ m := by
            gcongr
            exact nativeStrip.slow_le_growth n x
          _ = _ := mul_pow _ _ _
      have hu : ‖iteratedFDeriv ℝ j (fun y ↦ f l (copyPoint l n k y)) x‖ ≤
          ‖iteratedFDeriv ℝ j (f l) (copyPoint l n k x)‖ * ‖copyLinear l n‖ ^ j := by
        simpa only [← copyPoint_affine] using
          norm_jet_comp_affine (V.isOpen l) (hf.smooth l) (copyLinear l n) (copyPoint l n k 0)
            (by simp only [← copyPoint_affine]; exact ht) j
      have hscale : coefficientScale a l n *
          ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) ^ α ≤
          A * nativeStrip.epsilon n ^ α := by
        calc
          _ ≤ SelectedSignedGeometry.powerBound a *
              (SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * α)) *
                ChartScales.epsilon SelectedPrimary.h n ^ α) :=
            mul_le_mul (SelectedSignedGeometry.dyadic_ratioPower_le (near_distance hn).1
                (near_distance hn).2 a)
              (epsilon_power_window (near_distance hn).1 (near_distance hn).2 α)
              (Real.rpow_pos_of_pos (ChartScales.epsilon_pos _ _) _).le
              (zero_le_one.trans (SelectedSignedGeometry.powerBound_one _))
          _ = _ := by
            change SelectedSignedGeometry.powerBound a *
              (SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * α)) *
                  ChartScales.epsilon SelectedPrimary.h n ^ α) =
                A * ChartScales.epsilon SelectedPrimary.h n ^ α
            dsimp [A]
            ring
      rw [show copied a f l n k = fun y ↦ coefficientScale a l n • f l (copyPoint l n k y) from
        funext (fun y ↦ ite_eq_left hn)]
      rw [iteratedFDeriv_const_smul_apply' ((hs l n k x hx).of_le (by simp)),
        norm_smul (coefficientScale a l n)
            (iteratedFDeriv ℝ j (fun y ↦ f l (copyPoint l n k y)) x),
        Real.norm_of_nonneg (coefficientScale_pos a l n).le]
      have hnative : nativeWeight α l (copyPoint l n k x) =
          ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) ^ α *
            (Real.sqrt (nativeStrip.zeta x) * envelope l n x) := by
        rw [nativeWeight, copyPoint_weight l n k hx, envelope_copy l n k hk]
        ring
      calc
        _ ≤ coefficientScale a l n *
            ((C * (25 * nativeStrip.growth n x) ^ p * nativeWeight α l (copyPoint l n k x)) *
              (copyCost ^ m * nativeStrip.growth n x ^ m)) := by
          apply mul_le_mul_of_nonneg_left _ (coefficientScale_pos a l n).le
          apply hu.trans
          have hfb := (hb l _ ht j hj).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (zero_le_one.trans (V.one_le_growth l ht)) (copyPoint_growth hn k hx) p)
              (zero_le_one.trans hC)) (hf.nonneg l _ ht))
          exact mul_le_mul hfb hlin (pow_nonneg (norm_nonneg _) _)
            ((norm_nonneg _).trans hfb)
        _ = (C * 25 ^ p * copyCost ^ m) * nativeStrip.growth n x ^ (p + m) *
            (coefficientScale a l n *
                ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) ^ α) *
            (Real.sqrt (nativeStrip.zeta x) * envelope l n x) := by
          rw [hnative, mul_pow, pow_add]
          ring
        _ ≤ (C * 25 ^ p * copyCost ^ m) * nativeStrip.growth n x ^ (p + m) *
            (A * nativeStrip.epsilon n ^ α) *
            (Real.sqrt (nativeStrip.zeta x) * envelope l n x) := by gcongr
        _ = majorant nativeStrip (fun n x ↦ Real.sqrt (nativeStrip.zeta x) * envelope l n x) α
            (C * 25 ^ p * copyCost ^ m * A) (p + m) n x := by unfold majorant; ring
    · rw [show copied a f l n k = fun _ ↦ 0 from funext (fun _ ↦ ite_eq_right hn),
        iteratedFDeriv_fun_zero]
      have hc : 0 ≤ C * 25 ^ p * copyCost ^ m * A := by positivity
      simpa only [Pi.zero_apply, norm_zero] using majorant_nonneg nativeStrip
        (fun n x ↦ Real.sqrt (nativeStrip.zeta x) * envelope l n x) α hc
        (p + m) n x (mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg l n x))

end NativeCopyEstimates

section CopySums

variable {B N0 : ℕ}

/-- The native velocity weight is the square root of the moving weight times the reference pulse. -/
theorem velocityWeight_eq (l : SignedLabel B N0) (x : Native) :
    NativeBandExtension.velocityWeight SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos l.1 l.2 x =
        nativeWeight (1 / 2) l x := by
  change Real.sqrt (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2)) *
    Real.sqrt (PrimaryTargetBounds.movingWeight SelectedPrimary.nominal x.1) *
      PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 l.1).lam l.2)
        ((SelectedPrimary.phases B N0 l.1).u l.2) ((SelectedPrimary.phases B N0 l.1).L l.2)
        (((SelectedPrimary.phases B N0 l.1).L l.2) *
            (x.2.2 / ((SelectedPrimary.phases B N0 0).L l.2))) = _
  rw [SelectedPrimary.length_sign l.1 l.2,
    mul_div_cancel₀ _ ((SelectedPrimary.phases B N0 0).L_pos l.2).ne']
  simp only [nativeWeight, pulseEnvelope, ← Real.sqrt_eq_rpow, SelectedPrimary.length_sign l.1 l.2]

/-- The native pressure weight is the square root of the moving weight times the reference pulse. -/
private theorem pressureWeight_eq (l : SignedLabel B N0) (x : Native) :
    NativeBandExtension.pressureWeight SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos l.1 l.2 x =
        nativeWeight 1 l x := by
  change ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) *
    Real.sqrt (PrimaryTargetBounds.movingWeight SelectedPrimary.nominal x.1) *
      PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 l.1).lam l.2)
        ((SelectedPrimary.phases B N0 l.1).u l.2) ((SelectedPrimary.phases B N0 l.1).L l.2)
        (((SelectedPrimary.phases B N0 l.1).L l.2) *
            (x.2.2 / ((SelectedPrimary.phases B N0 0).L l.2))) = _
  rw [SelectedPrimary.length_sign l.1 l.2,
    mul_div_cancel₀ _ ((SelectedPrimary.phases B N0 0).L_pos l.2).ne']
  simp only [nativeWeight, pulseEnvelope, Real.rpow_one, SelectedPrimary.length_sign l.1 l.2]

/-- The complexified attached velocity has native jets with weight `nativeWeight (1/2)`. -/
theorem complex_velocity_native_jets :
    NativeJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)) (nativeWeight (1 / 2))
      (fun l x ↦ CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 x)) := by
  have hw : (fun l : SignedLabel B N0 ↦ NativeBandExtension.velocityWeight
      SelectedPrimary.certificate SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
      SelectedPrimary.slots.radius_pos l.1 l.2) =
      nativeWeight (1 / 2) := funext (fun l ↦ funext (velocityWeight_eq l))
  have hh := (NativeJets.both_signs fun j ↦ (outer_velocity_jets B N0 j).congr fun L x hx ↦
    (WaveEdgeExtension.nativeExtension_inside SelectedPrimary.nominal
      (SelectedPrimary.outerRawVelocity j L) hx.2).symm).map CurlClassBounds.complexify
  rw [hw] at hh
  exact hh

/-- The attached pressure has native jets with weight `nativeWeight 1`. -/
private theorem pressure_native_jets :
    NativeJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)) (nativeWeight 1)
      (fun l ↦ SelectedPrimary.attachedRawPressure l.1 l.2) := by
  have hw : (fun l : SignedLabel B N0 ↦ NativeBandExtension.pressureWeight
      SelectedPrimary.certificate SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
      SelectedPrimary.slots.radius_pos l.1 l.2) =
      nativeWeight 1 := funext (fun l ↦ funext (pressureWeight_eq l))
  rw [← hw]
  exact NativeJets.both_signs fun j ↦ (outer_pressure_jets B N0 j).congr fun L x hx ↦
    (WaveEdgeExtension.nativeExtension_inside SelectedPrimary.nominal
      (SelectedPrimary.outerRawPressure j L) hx.2).symm

/-- The lattice sum of the copies of `f` for label `l` in band `n`. -/
noncomputable def periodized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → Native → E) (l : SignedLabel B N0) (n : ℕ) : Native → E :=
  PeriodizedWaveBounds.copySum (copied a f l n)

/-- A field with native jets supported in the clock core periodizes to a uniform wave class with the
transported envelope. -/
private theorem periodized_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a α : ℝ} {f : SignedLabel B N0 → Native → E}
    (hf : NativeJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)) (nativeWeight α) f)
    (hs : ∀ l x, f l x ≠ 0 → x.2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    LabelSumBounds.UniformWaveClass nativeStrip envelope α (periodized a f) := by
  apply PeriodizedWaveBounds.copySum_uniformClass copyCells
    (fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg l n x))
  · intro l n k x hx
    by_cases hn : Near l n
    · have hfn : f l (copyPoint l n k x) ≠ 0 := by
        exact fun hz ↦ hx (by simp only [copied, ite_eq_left hn, hz, smul_zero])
      have hk := hs l (copyPoint l n k x) hfn
      simp only [copyPoint, SelectedSignedGeometry.copyPoint] at hk ⊢
      exact hk
    · exact (hx (by simp only [copied, ite_eq_right hn])).elim
  · exact copied_uniformLocalJets hf

end CopySums

section InactiveBands

variable {B N0 : ℕ}

/-- If a slow point has positive time and chart coordinate in `(1/2, 2)`, and its image under the
change to the label's cell band has chart coordinate in `[1/2, 2]`, then band `n` is near the
label. -/
theorem near_of_closed_band (l : SignedLabel B N0) (n : ℕ) {p : PhaseCalculus.Slow}
    (ht : 0 < p.2.2)
    (hq0 : SimilarityHomogeneity.chartQ SelectedPrimary.h p ∈ Ioo (1 / 2 : ℝ) 2)
    (hq : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) p) ∈ Icc (1 / 2 : ℝ) 2) : Near l n := by
  let q := ChartScales.Q n * SimilarityHomogeneity.chartQ SelectedPrimary.h p
  have hqpos : 0 < q := mul_pos (ChartScales.Q_pos _) (by linarith [hq0.1])
  have he : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) p) = q /
            ChartScales.Q (BaseChartJets.cellBand l.2) := by
    rw [SelectedSignedGeometry.slowChange_eq_transition (ChartScales.Q_pos _) (ChartScales.Q_pos _),
      SimilarityHomogeneity.chartQ_transition SelectedPrimary.outgoing.data.h_pos
        SelectedPrimary.outgoing.data.h_lt_half (ChartScales.Q_pos _) (ChartScales.Q_pos _) ht]
    dsimp [q]
    ring
  rw [he] at hq
  have hn := PhysicalWaveSum.logCoordinate_in_band hqpos
    (show ChartScales.Q n / 2 ≤ q by dsimp [q]; nlinarith [ChartScales.Q_pos n, hq0.1])
    (show q ≤ 2 * ChartScales.Q n by dsimp [q]; nlinarith [ChartScales.Q_pos n, hq0.2])
  have hL := PhysicalWaveSum.logCoordinate_in_band hqpos
    (show ChartScales.Q (BaseChartJets.cellBand l.2) / 2 ≤ q by
      have hh := (le_div_iff₀ (ChartScales.Q_pos _)).mp hq.1
      linarith)
    ((div_le_iff₀ (ChartScales.Q_pos _)).mp hq.2)
  have hnm : n ≤ BaseChartJets.cellBand l.2 + 2 := by
    have hh : (n : ℝ) ≤ (BaseChartJets.cellBand l.2 : ℝ) + 2 := by linarith [hn.1, hL.2]
    exact_mod_cast hh
  have hmn : BaseChartJets.cellBand l.2 ≤ n + 2 := by
    have hh : (BaseChartJets.cellBand l.2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [hL.1, hn.2]
    exact_mod_cast hh
  have hm4 : 4 ≤ BaseChartJets.cellBand l.2 := label_large l
  refine ⟨by omega, Finset.mem_insert_of_mem ?_⟩
  exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), hmn⟩

/-- On an inactive band both attached raw fields vanish at every slowly changed carrier point. -/
private theorem attached_zero_inactive (l : SignedLabel B N0) (n : ℕ) {p : PhaseCalculus.Slow}
    (hp : p ∈ BaseContextAssembly.slowCarrier SelectedPrimary.nominal region)
    (hn : ¬Near l n) (Y : Plane) :
    SelectedPrimary.attachedRawVelocity l.1 l.2
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) p, Y) = 0 ∧
    SelectedPrimary.attachedRawPressure l.1 l.2
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) p, Y) = 0 := by
  let y : Native := (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
    (ChartScales.Q (BaseChartJets.cellBand l.2)) p, Y)
  have ht : 0 < y.1.2.2 := SelectedSignedGeometry.slowChange_time (ChartScales.Q_pos _)
    (ChartScales.Q_pos _) (BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal region hp)
  have hm := (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal region _).mp hp
  have hq : NativeBandExtension.nativeQ SelectedPrimary.h y ∉ Icc (1 / 2 : ℝ) 2 :=
    fun hq ↦ hn (near_of_closed_band l n (p := p) hm.1.1 hm.1.2 hq)
  have hz := NativeBandExtension.band_pair_zero_germ_factor SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
    SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector SelectedPrimary.temporalVector
    l.1 l.2
    (NativeBandExtension.factor_zero_germ_band SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.2 ht hq)
  have hv : SelectedPrimary.outerRawVelocity l.1 l.2 y = 0 := by
    have hv := hz.1.eq_of_nhds
    simpa only [SelectedPrimary.bandVelocity_eq] using hv
  have hp' : SelectedPrimary.outerRawPressure l.1 l.2 y = 0 := by
    have hp' := hz.2.eq_of_nhds
    simpa only [SelectedPrimary.bandPressure_eq] using hp'
  constructor
  · change SelectedPrimary.attachedRawVelocity l.1 l.2 y = 0
    simp only [SelectedPrimary.attachedRawVelocity, WaveEdgeExtension.nativeExtension,
      WaveEdgeExtension.extension, hv, ite_self]
  · change SelectedPrimary.attachedRawPressure l.1 l.2 y = 0
    simp only [SelectedPrimary.attachedRawPressure, WaveEdgeExtension.nativeExtension,
      WaveEdgeExtension.extension, hp', ite_self]

end InactiveBands

section ChartCoefficients

variable {B N0 : ℕ}

/-- The coefficient rescaling is `Q n ^ a * Q (cellBand l) ^ (-a)`. -/
theorem coefficientScale_eq (a : ℝ) (l : SignedLabel B N0) (n : ℕ) :
    coefficientScale a l n = ChartScales.Q n ^ a *
      ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-a) := by
  rw [coefficientScale, PhysicalParticularWave.ratioPower, Real.rpow_neg (ChartScales.Q_pos _).le]
  rfl

/-- On the strip the periodized complex velocity is the chart amplitude of Lemma 7.1. -/
theorem periodized_velocity_eq (l : SignedLabel B N0) (n : ℕ) {x : Native}
    (hx : x ∈ nativeStrip.domain) (θ : ℝ) :
    periodized (CoordinateAlgebra.A SelectedPrimary.h)
      (fun l : SignedLabel B N0 ↦ fun y ↦ CurlClassBounds.complexify
        (SelectedPrimary.attachedRawVelocity l.1 l.2 y)) l n x =
      (SelectedPrimary.chartCoefficients l.1 l.2).amplitude n
        (SelectedSignedGeometry.meanEquiv x, θ) := by
  classical
  by_cases hn : Near l n
  · rw [SelectedPrimary.chartCoefficients_amplitude_copies l.1 l.2 n (CommonWindow.index_le hn.2)]
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_left hn,
      SelectedSignedGeometry.meanEquiv.symm_apply_apply, ← tsum_const_smul'']
    rw [coefficientScale_eq]
    rfl
  · have hm := (SelectedSignedGeometry.viewStrip_mem SelectedPrimary.nominal region id x).mp hx
    have hz (k : TorusInverse.Frequency) : SelectedPrimary.attachedRawVelocity l.1 l.2
        (SelectedPrimary.nativeSlow l.2
            (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)),
          (SelectedPrimary.geometry l.1 l.2).coordinates k
            (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)).2) = 0 := by
      rw [SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange]
      exact (attached_zero_inactive l n hm hn _).1
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
    simp only [SelectedPrimary.chartCoefficients, SelectedPrimary.absoluteAmplitude,
        SelectedPrimary.uncutAmplitude,
      hz, map_zero, tsum_zero, smul_zero]

/-- On the strip the periodized pressure is the chart pressure coefficient. -/
theorem periodized_pressure_eq (l : SignedLabel B N0) (n : ℕ) {x : Native}
    (hx : x ∈ nativeStrip.domain) (θ : ℝ) :
    periodized (2 * CoordinateAlgebra.A SelectedPrimary.h)
      (fun l : SignedLabel B N0 ↦ SelectedPrimary.attachedRawPressure l.1 l.2) l n x =
      (SelectedPrimary.chartCoefficients l.1 l.2).pressure n
        (SelectedSignedGeometry.meanEquiv x, θ) := by
  classical
  by_cases hn : Near l n
  · rw [SelectedPrimary.chartCoefficients_pressure_copies l.1 l.2 n (CommonWindow.index_le hn.2)]
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_left hn,
      SelectedSignedGeometry.meanEquiv.symm_apply_apply, ← tsum_const_smul'']
    rw [coefficientScale_eq]
    rfl
  · have hm := (SelectedSignedGeometry.viewStrip_mem SelectedPrimary.nominal region id x).mp hx
    have hz (k : TorusInverse.Frequency) : SelectedPrimary.attachedRawPressure l.1 l.2
        (SelectedPrimary.nativeSlow l.2
            (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)),
          (SelectedPrimary.geometry l.1 l.2).coordinates k
            (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)).2) = 0 := by
      rw [SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange]
      exact (attached_zero_inactive l n hm hn _).2
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
    simp only [SelectedPrimary.chartCoefficients, SelectedPrimary.absolutePressure,
        SelectedPrimary.uncutPressure,
      hz, tsum_zero, smul_zero]

/-- A uniform class on a strip lifts to the product strip through the first projection. -/
theorem uniform_lift {D E ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : StripData D}
    {w : ι → ℕ → D → ℝ} {α : ℝ} {f : ι → ℕ → D → E}
    (hf : LabelSumBounds.UniformClass s w α f) :
    LabelSumBounds.UniformClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ w l n x.1) α (fun l n x ↦ f l n x.1) := by
  refine ⟨fun l n x hx ↦ hf.weight_nonneg l n x.1 hx,
    fun l n ↦ (hf.each l |> HarmonicWaveInteraction.class_lift).smooth n, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, fun l n x hx j hj ↦ ?_⟩
  have hd := JetBounds.norm_jet_comp_linear s.isOpen_domain (hf.smooth l n)
    HarmonicWaveInteraction.projection hx j
  exact (hd.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) HarmonicWaveInteraction.projection_norm))).trans
        (hb l n x.1 hx j hj)

/-- The transported envelope read at a full point through the mean equivalence. -/
noncomputable def fullEnvelope (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint) : ℝ :=
  envelope l n (SelectedSignedGeometry.meanEquiv.symm x.1)

end ChartCoefficients

section GaussianCutoff

variable {B N0 : ℕ}

/-- The time coordinate of a native point, divided by the pulse length of `L`. -/
noncomputable def timeProjection (L : SelectedPrimary.Label B N0) : Native →L[ℝ] ℝ :=
  (((SelectedPrimary.phases B N0 0).L L)⁻¹) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow Plane))

/-- The time projection has norm at most the prepared bound `M`. -/
theorem timeProjection_norm (L : SelectedPrimary.Label B N0) :
    ‖timeProjection L‖ ≤ (SelectedPrimary.choice B N0).prepared.M := by
  have hL := (SelectedPrimary.phases B N0 0).L_pos L
  have hr := SelectedPrimary.slots.radius_pos
  have hn : 4 ≤ BaseChartJets.cellBand L :=
      ((SelectedPrimary.choice B N0).prepared.large _ L.property).four_le
  have hlen := (ChartScales.slotLength_bounds SelectedPrimary.slots.radius SelectedPrimary.h
    SelectedPrimary.slots.radius_pos.le SelectedPrimary.outgoing.data.h_pos.le hn).1
  have hS := PhysicalGraphBounds.S_ge_one (show 1 ≤ BaseChartJets.cellBand L by omega)
  have hlow : 2 * SelectedPrimary.slots.radius ≤ (SelectedPrimary.phases B N0 0).L L := by
    exact (le_mul_of_one_le_right (by positivity) hS).trans hlen
  have hi : ((SelectedPrimary.phases B N0 0).L L)⁻¹ ≤ (SelectedPrimary.choice B N0).prepared.M := by
    simpa only [one_div] using ((one_div_le_one_div_of_le (by positivity) hlow).trans
      (SelectedPrimary.choice B N0).prepared.length_bound)
  refine (ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hL).le fun x ↦ ?_).trans hi
  simpa [timeProjection, abs_of_pos hL] using
    mul_le_mul_of_nonneg_left ((norm_snd_le x.2).trans (norm_snd_le x)) (inv_pos.mpr hL).le

/-- The fixed compact Gaussian profile has uniform jets after the
slot rescaling, on the full radial domain. -/
theorem gaussian_polynomial :
    PolynomialJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).toDomain
      (fun l : SignedLabel B N0 ↦ SelectedPrimary.gaussian l.2) := by
  have hh := gaussianCutoff_affine_jets
    (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).toDomain
    (fun l : SignedLabel B N0 ↦ timeProjection l.2) (fun _ ↦ 0)
    (SelectedPrimary.choice B N0).prepared.one_le_M 0
    (fun l ↦ by simpa only [pow_zero, mul_one] using timeProjection_norm l.2)
  simp only [timeProjection,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, add_zero, mul_comm] at hh ⊢
  exact hh

/-- The complexified attached velocity multiplied by the Gaussian cutoff. -/
noncomputable def cutNativeVelocity (l : SignedLabel B N0)
    (x : Native) : HarmonicCalculus.ComplexVector :=
  SelectedPrimary.gaussian l.2 x •
      CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 x)

/-- The attached pressure multiplied by the Gaussian cutoff. -/
noncomputable def cutNativePressure (l : SignedLabel B N0) (x : Native) : ℂ :=
  SelectedPrimary.gaussian l.2 x • SelectedPrimary.attachedRawPressure l.1 l.2 x

/-- The periodized cut velocity is a uniform wave class of order `1/2`. -/
private theorem periodized_cut_velocity_uniform :
    LabelSumBounds.UniformWaveClass nativeStrip envelope (1 / 2)
      (periodized (CoordinateAlgebra.A SelectedPrimary.h)
        (cutNativeVelocity (B := B) (N0 := N0))) := by
  apply periodized_uniform (complex_velocity_native_jets.polynomial_smul gaussian_polynomial)
  intro l x hx
  apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 x
  exact fun hz ↦ hx (by simp only [hz, map_zero, smul_zero])

/-- The periodized cut pressure is a uniform wave class of order `1`. -/
private theorem periodized_cut_pressure_uniform :
    LabelSumBounds.UniformWaveClass nativeStrip envelope 1
      (periodized (2 * CoordinateAlgebra.A SelectedPrimary.h)
        (cutNativePressure (B := B) (N0 := N0))) := by
  apply periodized_uniform (pressure_native_jets.polynomial_smul gaussian_polynomial)
  intro l x hx
  apply SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 x
  exact fun hz ↦ hx (by simp only [hz, smul_zero])

/-- Periodizing a Gaussian-cut field multiplies the periodized field by the chart cutoff. -/
theorem periodized_cut_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → Native → E)
    (hs : ∀ l x, f l x ≠ 0 → x.2 ∈ (SelectedPrimary.clockWindow l.2).core)
    (l : SignedLabel B N0) (n : ℕ) (x : Native) (θ : ℝ) :
    periodized a (fun l y ↦ SelectedPrimary.gaussian l.2 y • f l y) l n x =
      SelectedPrimary.chartCutoff l.1 l.2 n (SelectedSignedGeometry.meanEquiv x, θ) •
        periodized a f l n x := by
  have gaussian_on_copy (l : SignedLabel B N0) (n : ℕ) (hn : Near l n)
      (k : TorusInverse.Frequency) (x : Native) (θ : ℝ)
      (hc : (copyPoint l n k x).2 ∈ (SelectedPrimary.clockWindow l.2).core) :
      SelectedPrimary.chartCutoff l.1 l.2 n (SelectedSignedGeometry.meanEquiv x, θ) =
        SelectedPrimary.gaussian l.2 (copyPoint l n k x) := by
    have he := SelectedPrimary.chart_nativePoint l.1 l.2 n (CommonWindow.index_le hn.2) k
      (SelectedSignedGeometry.meanEquiv x)
    simp only [SelectedSignedGeometry.meanEquiv.symm_apply_apply] at he
    change _ = copyPoint l n k x at he
    have hs : (SelectedPrimary.geometry l.1 l.2).coordinates k
        (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)).2 ∈
          (SelectedPrimary.clockWindow l.2).core := by grind
    have hg := SelectedPrimary.periodicGaussian_eq_on_core l.1 l.2
      (SelectedPrimary.nativeSlow l.2
          (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)))
      (SelectedPrimary.toAbsolute n (SelectedSignedGeometry.meanEquiv x)).2 k hs
    rw [he] at hg
    exact hg
  classical
  by_cases hn : Near l n
  · simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_left hn]
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro k
    by_cases hz : f l (copyPoint l n k x) = 0
    · simp only [hz, smul_zero]
    · rw [gaussian_on_copy l n hn k x θ (hs l _ hz)]
      exact smul_comm _ _ _
  · simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero,
      smul_zero]

/-- The cut chart amplitudes form a uniform wave class of order `1/2` on the product strip. -/
theorem chart_cut_amplitude_uniform :
    LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip strip) fullEnvelope
      (1 / 2)
      (fun l : SignedLabel B N0 ↦
        ((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
          (SelectedPrimary.chartCutoff l.1 l.2)).amplitude) := by
  have hh := UniformBlockBounds.uniform_reindex SelectedSignedGeometry.meanEquiv.symm
    (periodized_cut_velocity_uniform (B := B) (N0 := N0))
  change LabelSumBounds.UniformWaveClass strip
    (fun l n x ↦ envelope l n (SelectedSignedGeometry.meanEquiv.symm x)) (1 / 2)
    (fun l n x ↦ periodized (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity
      l n (SelectedSignedGeometry.meanEquiv.symm x)) at hh
  apply (uniform_lift hh).congr
  intro l n x hx
  have hs (l : SignedLabel B N0) (y : Native)
      (hy : CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 y) ≠ 0) :
      y.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
    apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 y
    exact fun hz ↦ hy (by rw [hz, map_zero])
  have he := periodized_cut_eq (CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ fun y ↦ CurlClassBounds.complexify
        (SelectedPrimary.attachedRawVelocity l.1 l.2 y))
    hs l n (SelectedSignedGeometry.meanEquiv.symm x.1) x.2
  rw [periodized_velocity_eq l n hx x.2] at he
  simp only [SelectedSignedGeometry.meanEquiv.apply_symm_apply,
    LinearWaveBounds.WaveCoefficients.withCutoff] at he ⊢
  exact he

/-- The cut chart pressures form a uniform wave class of order `1` on the product strip. -/
theorem chart_cut_pressure_uniform :
    LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip strip) fullEnvelope 1
      (fun l : SignedLabel B N0 ↦
        ((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
          (SelectedPrimary.chartCutoff l.1 l.2)).pressure) := by
  have hh := UniformBlockBounds.uniform_reindex SelectedSignedGeometry.meanEquiv.symm
    (periodized_cut_pressure_uniform (B := B) (N0 := N0))
  change LabelSumBounds.UniformWaveClass strip
    (fun l n x ↦ envelope l n (SelectedSignedGeometry.meanEquiv.symm x)) 1
    (fun l n x ↦ periodized (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure
      l n (SelectedSignedGeometry.meanEquiv.symm x)) at hh
  apply (uniform_lift hh).congr
  intro l n x hx
  have he := periodized_cut_eq (2 * CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ SelectedPrimary.attachedRawPressure l.1 l.2)
    (fun l y ↦ SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 y)
    l n (SelectedSignedGeometry.meanEquiv.symm x.1) x.2
  rw [periodized_pressure_eq l n hx x.2] at he
  simp only [SelectedSignedGeometry.meanEquiv.apply_symm_apply,
    LinearWaveBounds.WaveCoefficients.withCutoff] at he ⊢
  exact he

end GaussianCutoff

section EnvelopeRange

variable {B N0 : ℕ}

/-- The transported envelope is at most one. -/
theorem envelope_le_one (l : SignedLabel B N0) (n : ℕ) (x : Native) : envelope l n x ≤ 1 := by
  classical
  by_cases hc : ∃ k, x ∈ (copyCells l).carrier n k
  · obtain ⟨k, hk⟩ := hc
    rw [envelope_copy l n k hk]
    apply PrimaryPulseBounds.referenceP_le_one
      ((SelectedPrimary.phases B N0 l.1).lam_pos l.2)
      ((SelectedPrimary.phases B N0 l.1).L_pos l.2)
    have ht : (copyPoint l n k x).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.2) := by
      have hh : (copyPoint l n k x).2 ∈ (SelectedPrimary.clockWindow l.2).core := by
        simp only [copyPoint, SelectedSignedGeometry.copyPoint] at hk ⊢
        exact hk
      exact hh.2
    simpa only [SelectedPrimary.length_sign l.1 l.2] using ht
  · have hz : ∀ k : TorusInverse.Frequency,
        (SelectedPrimary.chartGeometry n l.1 l.2).coordinates k x.2 ∉
          WaveEnvelopeTransport.rectangle SelectedPrimary.slots.radius
              ((SelectedPrimary.phases B N0 l.1).L l.2) := by
      intro k hk
      apply hc
      refine ⟨k, ?_⟩
      simp only [SelectedPrimary.length_sign l.1 l.2] at hk
      exact hk
    simp only [envelope, WaveEnvelopeTransport.copyEnvelope, ite_eq_right (hz _), tsum_zero,
        zero_le_one]

/-- The full envelope is nonnegative. -/
theorem fullEnvelope_nonneg (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint) :
    0 ≤ fullEnvelope l n x := envelope_nonneg l n _

/-- The full envelope is at most one. -/
theorem fullEnvelope_le_one (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint) :
    fullEnvelope l n x ≤ 1 := envelope_le_one l n _

/-- The full envelope at angle zero. -/
noncomputable def meanEnvelope (l : SignedLabel B N0) (n : ℕ) (x : Point) : ℝ :=
  fullEnvelope l n (x, 0)

/-- The angular mode of the signed label, the same in every band. -/
noncomputable def angularFrequency (l : SignedLabel B N0) (_n : ℕ) : ℤ :=
  PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate SelectedPrimary.modulation
    (SelectedPrimary.choice B N0).prepared l.1 l.2

/-- The chart phase of the signed label at angle zero. -/
noncomputable def phase (l : SignedLabel B N0) (n : ℕ) (x : Point) : ℝ :=
  (SelectedPrimary.chartCoefficients l.1 l.2).phase n (x, 0)

/-- The velocity and pressure of the tangent blocks of the primary pieces are uniform wave classes
of orders `1/2` and `1`. -/
theorem tangent_block_uniform :
    (∀ i m, LabelSumBounds.UniformWaveClass strip meanEnvelope (1 / 2)
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((SelectedPrimary.piece region l.1 l.2).tangentBlock (phase l)
          (angularFrequency l)).velocity n i m x)) ∧
    (∀ m, LabelSumBounds.UniformWaveClass strip meanEnvelope 1
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((SelectedPrimary.piece region l.1 l.2).tangentBlock (phase l)
          (angularFrequency l)).pressure n m x)) :=
  UniformBlockBounds.blockOfCoefficients_product_uniform
    (fun l : SignedLabel B N0 ↦ (SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
      (SelectedPrimary.chartCutoff l.1 l.2)) angularFrequency
    chart_cut_amplitude_uniform chart_cut_pressure_uniform

end EnvelopeRange

end NavierStokes.SelectedPrimaryBounds
