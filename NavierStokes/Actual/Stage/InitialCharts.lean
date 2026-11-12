/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.InitialSupport

/-!
# Physical wave data of the initial stage

Part of the proof of Proposition 9.5: the primary potentials and the pressure copied from the
native signed data are packaged as physical copy families, so that the wave estimates of
Proposition 9.1 apply to the stage-0 state. A family `cutFamily amp` whose nonzero amplitudes
come from a nonzero cut velocity or pressure has the annulus, slot and mask support bounds and is
locally smooth. The amplitudes are the source coefficients on the source strip, which gives the
common charts.

## Main definitions

* `cutFamily`: the copy family of a cut amplitude.
* `potential`, `pressure`: the initial potential and pressure.
* `sourceStrip`, `potentialSource`, `pressureSource`: the native sources of the initial stage.
* `potentialChart`, `pressureChart`: their common charts.
* `potentialWaveData`, `pressureWaveData`: the wave data of the initial stage.

## Main results

* `potential_support`, `pressure_support`: support data of the potential and pressure families.
* `potential_amplitude_smooth`, `pressure_amplitude_smooth`: the amplitudes are smooth on the
  padded past.
* `potential_amplitude_source`, `pressure_amplitude_source`: the amplitudes are the source
  coefficients on the source strip.
* `potential_smooth`: the initial potential is smooth on the preterminal domain.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the primary waves of the initial state, packaged for the estimates
  of Proposition 9.1.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

variable {B N0 : ℕ}

/-- When the fast coordinates lie in the core of the clock window, the native graph stays
within the slot radius of the carrier center in the `η` coordinate. -/
private theorem width_physical (L : PhysicalWaveSum.BandLabel) (k : Frequency)
    (w : ProblemStatement.SpaceTime)
    (hc : (geometry L).coordinates k
      (PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w).2 ∈
        (SelectedSignedGeometry.clockWindow SelectedPrimary.slots L.val.1).core) :
    |PhysicalGraphBounds.etaCoordinate
      (PhysicalGraphBounds.nativeGraph SelectedPrimary.h L.val.1 w -
      (carrier (B := B) (N0 := N0) L k).center)| ≤ SelectedPrimary.slots.radius := by
  rw [carrier_center (B := B) (N0 := N0)]
  have hh := SelectedSignedPhysicalData.width_on_core SelectedPrimary.slots L.val (gap L) k
    (PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w).2 hc
  rw [← PhysicalCopyBounds.nativeGraph_eq_cover_commonLift] at hh
  exact hh

/-- The copy family on the common gaps and carriers with amplitudes `amp`. -/
abbrev cutFamily (amp : Frequency → PhysicalWaveSum.WaveIndex 1 → LiftPoint → ℂ) :
    PhysicalCopyBounds.CopyFamily 1 Frequency :=
  ⟨gap, fun k L ↦ carrier (B := B) (N0 := N0) L k, amp⟩

/-- Support data (annulus, slot width, axial radius `2`, common gap) for a copy family whose
nonzero amplitudes come from a nonzero cut velocity or pressure at positive time. -/
private theorem cutFamily_support (amp : Frequency → PhysicalWaveSum.WaveIndex 1 → LiftPoint → ℂ)
    (hamp : ∀ k I x, amp k I x ≠ 0 → ∃ l : SignedLabel B N0, bandLabel l = I.1 ∧ 0 < x.1.1 ∧
      (cutNativeVelocity l (nativeAt I.1 k x) ≠ 0 ∨ cutNativePressure l (nativeAt I.1 k x) ≠ 0)) :
    LocalPhysicalCopyBounds.SupportData (cutFamily (B := B) (N0 := N0) amp) innerRadius
      outerRadius SelectedPrimary.h SelectedPrimary.slots.radius 2
      (CommonWindow.gap SelectedPrimary.h) where
  gap_le := gap_bound
  gap_native := gap_native
  angular_integer := fun k L ↦ carrier_integer L k
  geometry_support k I w hv := by
    obtain ⟨l, hl, ht, hn⟩ := hamp k I _ hv
    have hi := cut_pair_annulus l I.1 k _ ht hn
    have he : BaseChartJets.cellBand l.2 = I.1.val.1 :=
      congrArg (fun L : PhysicalWaveSum.BandLabel ↦ L.val.1) hl
    refine ⟨?_, ?_, ?_⟩
    · simpa only [PhysicalClassBounds.liftXY_commonLift] using hi.1
    · simpa only [liftZT_common] using hi.2
    · apply width_physical
      have hc := (cut_pair_support l (nativeAt I.1 k _) hn).2.2.2
      change (geometry I.1).coordinates k _ ∈
        (SelectedSignedGeometry.clockWindow SelectedPrimary.slots
          (BaseChartJets.cellBand l.2)).core at hc
      rwa [he] at hc
  mask_support k I w hw hv := by
    obtain ⟨l, hl, _, hn⟩ := hamp k I _ hv
    have hm := cut_pair_mask l (nativeAt I.1 k _) hn
    change SelectedPrimary.spatialMask l.2 (slowInput (PhysicalWaveSum.commonLift
      SelectedPrimary.h I.1.val.1 (gap I.1) w)) ≠ 0 at hm
    have he : BaseChartJets.cellBand l.2 = I.1.val.1 :=
      congrArg (fun L : PhysicalWaveSum.BandLabel ↦ L.val.1) hl
    rw [← he, spatialMask_physical l _ hw] at hm
    simpa only [hl] using hm

/-- Support data for the potential family. -/
theorem potential_support (B N0 : ℕ) (i : Fin 3) :
    LocalPhysicalCopyBounds.SupportData (potentialFamily B N0 i) innerRadius outerRadius
      SelectedPrimary.h SelectedPrimary.slots.radius 2 (CommonWindow.gap SelectedPrimary.h) :=
  cutFamily_support _ fun k I x hx ↦
    let ⟨l, hl, _, ht, hn⟩ := potential_amplitude_data i k I x hx
    ⟨l, hl, ht, .inl hn⟩

/-- Support data for the pressure family. -/
theorem pressure_support (B N0 : ℕ) :
    LocalPhysicalCopyBounds.SupportData (pressureFamily B N0) innerRadius outerRadius
      SelectedPrimary.h SelectedPrimary.slots.radius 2 (CommonWindow.gap SelectedPrimary.h) :=
  cutFamily_support _ fun k I x hx ↦
    let ⟨l, hl, _, ht, hn⟩ := pressure_amplitude_data k I x hx
    ⟨l, hl, ht, .inr hn⟩

/-- The initial primary potential.  The physical construction is
zero on the unused future side of the preterminal domain. -/
noncomputable def potential (B N0 : ℕ) : ProblemStatement.VelocityField :=
  PhysicalCopyBounds.vectorSum (potentialFamily B N0) innerRadius SelectedPrimary.h
    SelectedPrimary.slots.radius

/-- The initial primary pressure: the real part of the pressure copy sum. -/
noncomputable def pressure (B N0 : ℕ) : ProblemStatement.PressureField :=
  fun w ↦ ((pressureFamily B N0).sum innerRadius SelectedPrimary.h
    SelectedPrimary.slots.radius w).re

/-- The potential family packaged as a copy potential with one harmonic. -/
noncomputable def copyPotential (B N0 : ℕ) :
    MixedAxisPreservation.CopyPotential SelectedPrimary.h where
  Copy := Frequency
  harmonics := 1
  family := potentialFamily B N0
  inner := innerRadius
  outer := outerRadius
  width := SelectedPrimary.slots.radius
  axialRadius := 2
  gap := CommonWindow.gap SelectedPrimary.h
  inner_pos := innerRadius_pos
  support := potential_support B N0

/-- The field of the copy potential is the initial potential. -/
theorem copyPotential_field (B N0 : ℕ) : (copyPotential B N0).field = potential B N0 := rfl

/-- The slow region on which the carrier profiles of an active band are defined; empty for
inactive bands. -/
noncomputable def profileRegion (L : PhysicalWaveSum.BandLabel) : Set PhaseCalculus.Slow :=
  if hL : L ∈ active (B := B) (N0 := N0) then
    (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier
      (selected L hL).2
  else ∅

/-- Profile regions are open. -/
theorem profileRegion_open (L : PhysicalWaveSum.BandLabel) :
    IsOpen (profileRegion (B := B) (N0 := N0) L) := by
  unfold profileRegion
  split_ifs
  · exact (PrimaryGeometryAssembly.domain _ _).isOpen _
  · exact isOpen_empty

/-- The carrier profiles `F` and `G` have polynomial jets on the profile regions. -/
theorem carrierProfiles :
    PhaseJetBounds.PolynomialJets
      (PhysicalCopyBounds.copyBandDomain
        (fun (_ : Frequency) L ↦ profileRegion (B := B) (N0 := N0) L)
        (fun _ L ↦ profileRegion_open L))
      (fun i p ↦ ((carrier (B := B) (N0 := N0) i.2 i.1).F p,
        (carrier (B := B) (N0 := N0) i.2 i.1).G p)) := by
  have hfg := (SelectedPrimary.phases B N0 0).baseF.pair (SelectedPrimary.phases B N0 0).baseG
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hL : i.2 ∈ active (B := B) (N0 := N0)
    · change ContDiffOn ℝ ∞ (fun p ↦ ((carrier (B := B) (N0 := N0) i.2 i.1).F p,
        (carrier (B := B) (N0 := N0) i.2 i.1).G p)) (profileRegion (B := B) (N0 := N0) i.2)
      simp only [carrier, profileRegion, dite_eq_left hL]
      exact hfg.smooth (selected i.2 hL).2
    · intro p hp
      have hfalse : False := by
        simp only [PhysicalCopyBounds.copyBandDomain, profileRegion, dite_eq_right hL,
          mem_empty_iff_false] at hp
      exact hfalse.elim
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hfg.bound m
    refine ⟨C, hC, p, ?_⟩
    intro i j hj x hx
    by_cases hL : i.2 ∈ active (B := B) (N0 := N0)
    · change x ∈ profileRegion (B := B) (N0 := N0) i.2 at hx
      simp only [profileRegion, dite_eq_left hL] at hx
      change ‖iteratedFDeriv ℝ j (fun p ↦ ((carrier (B := B) (N0 := N0) i.2 i.1).F p,
        (carrier (B := B) (N0 := N0) i.2 i.1).G p)) x‖ ≤
        C * ChartScales.S i.2.val.1 ^ p
      rw [carrier, dite_eq_left hL, ← selected_band i.2 hL]
      exact hb (selected i.2 hL).2 j hj x hx
    · have hfalse : False := by
        simp only [PhysicalCopyBounds.copyBandDomain, profileRegion, dite_eq_right hL,
          mem_empty_iff_false] at hx
      exact hfalse.elim

/-- Inside a carrier cell and a chart domain, the slot slow point of the charted carrier lies
in the profile region. -/
private theorem profileRegion_contains (L : PhysicalWaveSum.BandLabel) (k : Frequency)
    (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hc : PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w ∈
      (cells (B := B) (N0 := N0) L).carrier L.val.1 k)
    (j : PolarCharts.Index)
    (hj : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PolarCharts.chartDomain innerRadius j) :
    LocalPhysicalCopyBounds.slotSlow ((carrier (B := B) (N0 := N0) L k).withChart j)
      innerRadius SelectedPrimary.h L.val.1 SelectedPrimary.slots.radius w ∈ profileRegion
        (B := B) (N0 := N0) L := by
  have hs := hc.2
  by_cases hL : L ∈ active (B := B) (N0 := N0)
  · change _ ∈ slowCell (B := B) (N0 := N0) L at hs
    simp only [slowCell, dite_eq_left hL, mem_preimage] at hs
    rw [SelectedSignedPhysicalData.slotSlow_eq_nativeSlow innerRadius_pos
      (carrier (B := B) (N0 := N0) L k) SelectedPrimary.h L.val.1
        SelectedPrimary.slots.radius j w hj]
    simp only [profileRegion, dite_eq_left hL]
    rw [← slowInput_common SelectedPrimary.h L.val.1 (gap L) w]
    exact SelectedGaussianCoverage.slowMaskCore_inside SelectedPrimary.certificate
      SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared (selected (B := B) (N0 := N0) L hL).2 hs
      (PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h L.val.1 (gap L) hw)
  · simp only [slowCell, dite_eq_right hL, mem_empty_iff_false] at hs

/-- Carrier bounds for a copy family on the common carriers. -/
noncomputable def cutFamilyCarrierBounds
    {amp : Frequency → PhysicalWaveSum.WaveIndex 1 → LiftPoint → ℂ}
    (cells : PhysicalCopyBounds.SupportCells (cutFamily (B := B) (N0 := N0) amp))
    (hcells : cells.cells = InitialPhysicalData.cells (B := B) (N0 := N0) := by rfl) :
    PhysicalCopyBounds.CarrierBounds (cutFamily (B := B) (N0 := N0) amp) cells
      innerRadius outerRadius SelectedPrimary.h SelectedPrimary.slots.radius where
  region _ L := profileRegion L
  open_region _ L := profileRegion_open L
  jets := carrierProfiles
  contains k I w hw _ _ hc j hj := profileRegion_contains I.1 k w hw (hcells ▸ hc) j hj

/-- The source strip pulled back to lifted points over the annulus. -/
noncomputable def sourceStrip : StripData LiftPoint :=
  CartesianCopySource.pullStrip strip innerRadius outerRadius innerRadius_pos

/-- The potential source coefficient: the rotated native potential source in component `i`. -/
noncomputable def potentialSource (B N0 : ℕ) (I : Fin 3 × SourceIndex)
    (n : ℕ) (x : LiftPoint) : ℂ :=
  CartesianCopySource.rotatedSource (nativePotentialSource B N0) I.2 n x I.1

/-- The pressure source coefficient: the native pressure source composed with the cylindrical
map. -/
noncomputable def pressureSource (B N0 : ℕ) (I : SourceIndex)
    (n : ℕ) (x : LiftPoint) : ℂ :=
  nativePressureSource B N0 I n (PhysicalClassBounds.cylindricalMap x)

/-- The potential sources satisfy local source bounds on the source strip with weight
`√ζ`. -/
theorem potentialSource_bounds (B N0 : ℕ) :
    LocalPhysicalCopyBounds.LocalSourceBounds sourceStrip SelectedPrimary.h 1
      (fun (_ : Fin 3 × SourceIndex) _ x ↦ Real.sqrt (sourceStrip.zeta x))
      (potentialSource B N0) :=
  SelectedSignedPhysicalData.localSourceBounds_components (CartesianCopySource.sourceBounds_rotated
    (b := outerRadius) innerRadius_pos (nativePotentialSource_bounds (B := B) (N0 := N0)))

/-- The pressure sources satisfy local source bounds on the source strip with weight
`√ζ`. -/
theorem pressureSource_bounds (B N0 : ℕ) :
    LocalPhysicalCopyBounds.LocalSourceBounds sourceStrip SelectedPrimary.h 1
      (fun (_ : SourceIndex) _ x ↦ Real.sqrt (sourceStrip.zeta x))
      (pressureSource B N0) :=
  CartesianCopySource.sourceBounds_pullback (b := outerRadius) innerRadius_pos
    (nativePressureSource_bounds (B := B) (N0 := N0))

/-- At positive time, a nonzero cut velocity or pressure coefficient places the point in the
source strip. -/
private theorem cut_pair_source_domain (l : SignedLabel B N0) (L : PhysicalWaveSum.BandLabel)
    (k : Frequency) (x : LiftPoint) (ht : 0 < x.1.1)
    (hne : cutNativeVelocity l (nativeAt L k x) ≠ 0 ∨ cutNativePressure l (nativeAt L k x) ≠ 0) :
    x ∈ sourceStrip.domain := by
  have hg := (cut_pair_annulus l L k x ht hne).1
  have hu : ‖PhysicalGraphBounds.liftXY x‖ ≤ outerRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hg.1
  have hl : innerRadius ≤ ‖PhysicalGraphBounds.liftXY x‖ := hg.2
  refine ⟨⟨?_, ?_⟩, cut_pair_domain l L k x ht hne⟩
  · change innerRadius / 2 < _
    linarith [innerRadius_pos]
  · change _ < outerRadius + 1
    linarith

/-- Points of the source strip have positive time. -/
private theorem sourceStrip_time {x : LiftPoint} (hx : x ∈ sourceStrip.domain) : 0 < x.1.1 :=
  BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal region hx.2

/-- On the source strip, each potential amplitude is the scale `Q ^ (-h)` times the
potential source. -/
theorem potential_amplitude_source (B N0 : ℕ) (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) :
    EqOn ((potentialFamily B N0 i).amplitude k I)
      (fun x ↦ ChartScales.Q I.1.val.1 ^ (-SelectedPrimary.h) •
        potentialSource B N0 (i, I, k) I.1.val.1 x) sourceStrip.domain := by
  intro x hx
  simp only [potentialFamily, ite_eq_left (sourceStrip_time hx)]
  rfl

/-- On the source strip, each pressure amplitude is the scale `Q ^ (-2A)` times the pressure
source. -/
theorem pressure_amplitude_source (B N0 : ℕ) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) :
    EqOn ((pressureFamily B N0).amplitude k I)
      (fun x ↦ ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) •
        pressureSource B N0 (I, k) I.1.val.1 x) sourceStrip.domain := by
  intro x hx
  simp only [pressureFamily, ite_eq_left (sourceStrip_time hx)]
  rfl

/-- The identity chart only needs its formula on the source
domain.  Its closure condition follows from the amplitude support. -/
noncomputable def identitySourceChartOn {N : ℕ} {K I : Type}
    (f : PhysicalCopyBounds.CopyFamily N K) (hc : PhysicalCopyBounds.SupportCells f)
    {a b h r Z σ : ℝ} {gap : ℕ} (ha : 0 < a)
    (hs : LocalPhysicalCopyBounds.SupportData f a b h r Z gap)
    (s : StripData LiftPoint) (source : I → ℕ → LiftPoint → ℂ)
    (idx : K → PhysicalWaveSum.WaveIndex N → I)
    (he : ∀ k J, EqOn (f.amplitude k J)
      (fun x ↦ ChartScales.Q J.1.val.1 ^ σ • source (idx k J) J.1.val.1 x) s.domain)
    (hd : ∀ k J x, f.amplitude k J x ≠ 0 → x ∈ s.domain) :
    LocalPhysicalCopyBounds.CommonChart f hc a b h r σ source where
  sourceIndex := idx
  map _ _ := id
  domain _ _ := s.domain
  open_domain _ _ := s.isOpen_domain
  smooth _ _ := contDiffOn_id
  positive_jets m := by
    refine ⟨1, le_rfl, 0, ?_⟩
    intro k J x hx j hj hjm
    simp only [pow_zero, mul_one]
    exact (ParametricKernelBounds.norm_iteratedFDeriv_linear_le
        (ContinuousLinearMap.id ℝ LiftPoint) _ hj x).trans (by simp)
  amplitude_eq := he
  contains k J z _ _ _ _ hz := by
    have hrad := (hs.tsupport_geometry J k hz).1
    have hm := (PhysicalWaveSum.commonLift_smoothAt h J.1.val.1 (f.gap J.1)
      (PhysicalGraphBounds.scaledRadial_ne_zero
        (PhysicalGraphBounds.annulus_axisFree ha hrad))).continuousAt
    exact hm.continuousWithinAt.mem_closure hz
      (fun y hy ↦ hd k J _ (PhysicalWaveSum.globalWave_ne_zero_amp hy))

/-- Common-chart data for the potential family with exponent `-h`. -/
noncomputable def potentialChart (B N0 : ℕ) (i : Fin 3) :
    LocalPhysicalCopyBounds.CommonChart (potentialFamily B N0 i) (potentialCells B N0 i)
      innerRadius outerRadius SelectedPrimary.h SelectedPrimary.slots.radius (-SelectedPrimary.h)
      (potentialSource B N0) :=
  identitySourceChartOn _ _ innerRadius_pos (potential_support B N0 i) sourceStrip _
    (fun k I ↦ (i, I, k)) (potential_amplitude_source B N0 i) fun k I x hx ↦
      let ⟨l, _, _, ht, hn⟩ := potential_amplitude_data i k I x hx
      cut_pair_source_domain l I.1 k x ht (.inl hn)

/-- Common-chart data for the pressure family with exponent `-2A`. -/
noncomputable def pressureChart (B N0 : ℕ) :
    LocalPhysicalCopyBounds.CommonChart (pressureFamily B N0) (pressureCells B N0)
      innerRadius outerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) (pressureSource B N0) :=
  identitySourceChartOn _ _ innerRadius_pos (pressure_support B N0) sourceStrip _
    (fun k I ↦ (I, k)) (pressure_amplitude_source B N0) fun k I x hx ↦
      let ⟨l, _, _, ht, hn⟩ := pressure_amplitude_data k I x hx
      cut_pair_source_domain l I.1 k x ht (.inr hn)

/-- The angular, axial and radial frequencies of every carrier are bounded by the phase size. -/
theorem carrier_frequencies (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    |(carrier (B := B) (N0 := N0) L k).angular| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |(carrier (B := B) (N0 := N0) L k).axial| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |(carrier (B := B) (N0 := N0) L k).radial| ≤ SelectedPhaseJetBounds.phaseSize B N0 := by
  by_cases hL : L ∈ active (B := B) (N0 := N0)
  · simp only [carrier, dite_eq_left hL, selectedCarrier, SelectedSignedPhysicalData.carrier]
    exact SelectedPhaseJetBounds.phase_constants_bound (selected L hL)
  · simp only [carrier, dite_eq_right hL, SelectedSignedPhysicalData.carrier, abs_zero]
    have hP := (SelectedPhaseJetBounds.one_le_phaseSize (B := B) (N0 := N0)).trans' zero_le_one
    exact ⟨hP, hP, hP⟩

/-- Native points with positive time and positive radial coordinate. -/
noncomputable def nativePast : Set LocalSignedRequest.Point :=
  {x | 0 < x.1 ∧ 0 < x.2.1.1}

/-- A source family built from coefficients smooth on `nativePast` is smooth on `nativePast`. -/
private theorem sourceFamily_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (hf : ∀ l n, ContDiffOn ℝ ∞ (f l n) nativePast)
    (I : SourceIndex) (n : ℕ) :
    ContDiffOn ℝ ∞ (sourceFamily f I n) nativePast := by
  by_cases hn : n = I.1.1.val.1
  · cases hc : sourceChoice (B := B) (N0 := N0) I with
    | none => rw [sourceFamily_eq_zero _ _ _ (Or.inr hc)]; exact contDiffOn_const
    | some l => rw [sourceFamily_eq_some _ _ _ hn l hc]; exact hf l n
  · rw [sourceFamily_eq_zero _ _ _ (Or.inl hn)]
    exact contDiffOn_const

/-- Lifted points over the cylindrical domain with positive time. -/
noncomputable def paddedPast : Set LiftPoint :=
  PhysicalClassBounds.cylindricalDomain innerRadius outerRadius ∩ {x | 0 < x.1.1}

/-- The padded past is open. -/
private theorem paddedPast_open : IsOpen paddedPast :=
  (PhysicalClassBounds.cylindricalDomain_open _ _).inter
    (isOpen_lt continuous_const continuous_fst.fst)

/-- The cylindrical map sends the padded past into `nativePast`. -/
private theorem paddedPast_map :
    MapsTo PhysicalClassBounds.cylindricalMap paddedPast nativePast := by
  intro x hx
  refine ⟨?_, hx.2⟩
  exact Real.sqrt_pos.mpr (PhysicalGraphBounds.sum_sq_pos
    (PhysicalClassBounds.cylindricalDomain_axisFree innerRadius_pos hx.1))

/-- Potential amplitudes are smooth on the padded past. -/
theorem potential_amplitude_smooth (B N0 : ℕ) (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) :
    ContDiffOn ℝ ∞ ((potentialFamily B N0 i).amplitude k I) paddedPast := by
  have hm : ContDiffOn ℝ ∞ PhysicalClassBounds.cylindricalMap paddedPast :=
    (PhysicalClassBounds.cylindricalMap_smooth innerRadius_pos).mono inter_subset_left
  have hn : ContDiffOn ℝ ∞ (nativePotentialSource B N0 (I, k) I.1.val.1) nativePast :=
    sourceFamily_smooth _
      (fun l n ↦ (InitialNativeRegularity.copyPotentialCoefficient_smooth l.1 l.2 n).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ hx)) _ _
  have hsrc := hn.comp hm paddedPast_map
  have hrot : ContDiffOn ℝ ∞ (fun x : LiftPoint ↦
      CartesianCopySource.rotationMap (PhysicalGraphBounds.liftXY x)) paddedPast :=
    CartesianCopySource.rotationMap_smooth.comp PhysicalGraphBounds.liftXY.contDiff.contDiffOn
      (fun _ hx ↦ PhysicalClassBounds.cylindricalDomain_axisFree innerRadius_pos hx.1)
  have hv := (ContinuousLinearMap.proj i : ComplexVector →L[ℝ] ℂ).contDiff.comp_contDiffOn
    (hrot.clm_apply hsrc)
  apply (hv.const_smul (ChartScales.Q I.1.val.1 ^ (-SelectedPrimary.h))).congr
  intro x hx
  have ht : 0 < x.1.1 := hx.2
  simp only [potentialFamily, ite_eq_left ht]
  rfl

/-- Pressure amplitudes are smooth on the padded past. -/
theorem pressure_amplitude_smooth (B N0 : ℕ) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) :
    ContDiffOn ℝ ∞ ((pressureFamily B N0).amplitude k I) paddedPast := by
  have hm : ContDiffOn ℝ ∞ PhysicalClassBounds.cylindricalMap paddedPast :=
    (PhysicalClassBounds.cylindricalMap_smooth innerRadius_pos).mono inter_subset_left
  have hn : ContDiffOn ℝ ∞ (nativePressureSource B N0 (I, k) I.1.val.1) nativePast :=
    sourceFamily_smooth _
      (fun l n ↦ (InitialNativeRegularity.copyPressureCoefficient_smooth_radial l.1 l.2 n).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ hx)) _ _
  have hsrc := hn.comp hm paddedPast_map
  apply (hsrc.const_smul
    (ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)))).congr
  intro x hx
  have ht : 0 < x.1.1 := hx.2
  simp only [pressureFamily, ite_eq_left ht, Function.comp_apply]

/-- On the preterminal domain over the annulus, the common lift lies in the padded past. -/
private theorem commonLift_mem_paddedPast (n d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hann : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus
      innerRadius outerRadius) :
    PhysicalWaveSum.commonLift SelectedPrimary.h n d w ∈ paddedPast := by
  refine ⟨?_, PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h n d hw⟩
  change innerRadius / 2 < ‖PhysicalGraphBounds.liftXY
    (PhysicalWaveSum.commonLift SelectedPrimary.h n d w)‖ ∧
    ‖PhysicalGraphBounds.liftXY
      (PhysicalWaveSum.commonLift SelectedPrimary.h n d w)‖ < outerRadius + 1
  rw [PhysicalClassBounds.liftXY_commonLift]
  have hu : ‖PhysicalGraphBounds.scaledRadial n w‖ ≤ outerRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hann.1
  have hl : innerRadius ≤ ‖PhysicalGraphBounds.scaledRadial n w‖ := hann.2
  exact ⟨by linarith [innerRadius_pos], by linarith⟩

/-- Smoothness data for a copy family on the common carriers whose amplitudes are smooth on the
padded past. -/
private theorem cutFamily_smooth {amp : Frequency → PhysicalWaveSum.WaveIndex 1 → LiftPoint → ℂ}
    (cells : PhysicalCopyBounds.SupportCells (cutFamily (B := B) (N0 := N0) amp))
    (hcells : cells.cells = InitialPhysicalData.cells (B := B) (N0 := N0))
      (hr : LocalPhysicalCopyBounds.SupportData (cutFamily (B := B) (N0 := N0) amp) innerRadius
      outerRadius SelectedPrimary.h SelectedPrimary.slots.radius 2
      (CommonWindow.gap SelectedPrimary.h))
    (hamp : ∀ k I, ContDiffOn ℝ ∞ (amp k I) paddedPast) :
    LocalPhysicalCopyBounds.SmoothData (cutFamily (B := B) (N0 := N0) amp) innerRadius
      SelectedPrimary.h SelectedPrimary.slots.radius := by
  constructor
  · intro k I w hw ht
    exact LocalPhysicalCopyBounds.SmoothNear.of_open paddedPast_open (hamp k I)
      (commonLift_mem_paddedPast _ _ hw (hr.tsupport_geometry I k ht).1)
  · intro k I w hw ht j hj
    have hc := cells.term_tsupport_mem innerRadius_pos I k (hr.tsupport_geometry I k ht).1 ht
    have hp := profileRegion_contains I.1 k w hw (hcells ▸ hc) j hj
    exact ⟨LocalPhysicalCopyBounds.SmoothNear.of_open (profileRegion_open I.1)
        ((carrierProfiles (B := B) (N0 := N0)).smooth (k, I.1)).fst hp,
      LocalPhysicalCopyBounds.SmoothNear.of_open (profileRegion_open I.1)
        ((carrierProfiles (B := B) (N0 := N0)).smooth (k, I.1)).snd hp⟩

/-- The initial potential copies with their proved support, local
regularity and uniform native jets. -/
noncomputable def potentialWaveData (B N0 : ℕ) :
    PhysicalStageBounds.WaveData SelectedPrimary.h LiftPoint
      (Fin 3 × SourceIndex) Frequency (Fin 3) where
  lowerRadius := innerRadius
  upperRadius := outerRadius
  nativeWidth := SelectedPrimary.slots.radius
  slowBound := 2
  frequencyBound := SelectedPhaseJetBounds.phaseSize B N0
  alpha := 1
  shift := -SelectedPrimary.h
  harmonics := 1
  gapBound := CommonWindow.gap SelectedPrimary.h
  lower_pos := innerRadius_pos
  width_nonneg := SelectedPrimary.slots.radius_pos.le
  slow_nonneg := by norm_num
  frequency_one_le := SelectedPhaseJetBounds.one_le_phaseSize
  strip := sourceStrip
  weight _ _ x := Real.sqrt (sourceStrip.zeta x)
  source := potentialSource B N0
  source_bounds := potentialSource_bounds B N0
  copies := potentialFamily B N0
  cells := potentialCells B N0
  chart := potentialChart B N0
  chart_maps _ _ _ := fun _ hx ↦ hx
  carrier i := cutFamilyCarrierBounds (potentialCells B N0 i)
  support := potential_support B N0
  smooth i := cutFamily_smooth (potentialCells B N0 i) rfl (potential_support B N0 i)
    (potential_amplitude_smooth B N0 i)
  frequencies _ k L := carrier_frequencies L k

/-- The pressure has the same copied source construction and its
physical pressure factor. -/
noncomputable def pressureWaveData (B N0 : ℕ) :
    PhysicalStageBounds.WaveData SelectedPrimary.h LiftPoint SourceIndex Frequency Unit where
  lowerRadius := innerRadius
  upperRadius := outerRadius
  nativeWidth := SelectedPrimary.slots.radius
  slowBound := 2
  frequencyBound := SelectedPhaseJetBounds.phaseSize B N0
  alpha := 1
  shift := -(2 * CoordinateAlgebra.A SelectedPrimary.h)
  harmonics := 1
  gapBound := CommonWindow.gap SelectedPrimary.h
  lower_pos := innerRadius_pos
  width_nonneg := SelectedPrimary.slots.radius_pos.le
  slow_nonneg := by norm_num
  frequency_one_le := SelectedPhaseJetBounds.one_le_phaseSize
  strip := sourceStrip
  weight _ _ x := Real.sqrt (sourceStrip.zeta x)
  source := pressureSource B N0
  source_bounds := pressureSource_bounds B N0
  copies _ := pressureFamily B N0
  cells _ := pressureCells B N0
  chart _ := pressureChart B N0
  chart_maps _ _ _ := fun _ hx ↦ hx
  carrier _ := cutFamilyCarrierBounds (pressureCells B N0)
  support _ := pressure_support B N0
  smooth _ := cutFamily_smooth (pressureCells B N0) rfl (pressure_support B N0)
    (pressure_amplitude_smooth B N0)
  frequencies _ k L := carrier_frequencies L k

/-- The initial potential is smooth on the preterminal domain. -/
theorem potential_smooth (B N0 : ℕ) :
    ContDiffOn ℝ ∞ (potential B N0) PhysicalWaveSum.preterminal :=
  (potentialWaveData B N0).vector_smooth SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half

end NavierStokes.InitialPhysicalData
