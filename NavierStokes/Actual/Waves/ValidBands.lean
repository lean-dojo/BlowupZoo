/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Waves.ValidDyadicBandCover
import NavierStokes.Actual.Current.Particular.Physical
import NavierStokes.Actual.Cycle.Parameters
import NavierStokes.Actual.Cycle.Coherence
import NavierStokes.Actual
import NavierStokes.Actual.Current.WaveSupport
import NavierStokes.Actual.Particular.Coherence.PotentialCoherence
import NavierStokes.Actual.Current.ParticularPhysicalCoherence
import NavierStokes.Actual.Particular.Data.CycleData

/-!
# Particular waves glued over the valid dyadic band cover

For a cycle state `x`, each band `n` carries a local potential and pressure: the finite
sum over labels and harmonics of the current-band particular solve, pulled back to
physical space through the native chart of band `n`. On the overlap of two bands the
native points differ by the band map, and the source transport laws of the cycle give
equal local fields there; on the axis both vanish as germs. The glued fields
`potential x N` and `pressure x N` are therefore compatible, agree near each band point
with the local fields, and are smooth on the physical sublevel set. Support,
active-window and axis properties are transported from the local fields.

## Main definitions

* `localPotential`, `localPressure`: the finite current-band fields of band `n`.
* `potential`, `pressure`: the fields glued over the valid dyadic band cover.

## Main results

* `local_fields_eq`: the local fields of two bands agree on their common points.
* `potential_germ`, `pressure_germ`: the glued fields agree near each band point with the
  local fields.
* `fields_smooth`: the glued fields are smooth on the physical sublevel set.
* `active_zero_germs`, `shrinking_support`, `axis_zero`: support, active-window and axis
  properties of the glued fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: the increments assembled with their physical rescalings over
  all labels and harmonics; Section 8.7: agreement on overlaps.
-/

noncomputable section

namespace NavierStokes.SelectedValidBandWaves

open Set Filter Function ProblemStatement
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff BigOperators


variable {B N0 : ℕ}

/-- The finite current-band potential of band `n`, in the initializer's label order. -/
noncomputable def localPotential
    (x : CorrectionStep.CycleState (SelectedInitialization.Index B N0)) (n : ℕ) : VelocityField :=
  SelectedCurrentParticularPhysical.localPotential (SelectedCycleParameters.particularState x) n

/-- The finite current-band pressure of band `n`, in the initializer's label order. -/
noncomputable def localPressure
    (x : CorrectionStep.CycleState (SelectedInitialization.Index B N0)) (n : ℕ) : PressureField :=
  SelectedCurrentParticularPhysical.localPressure (SelectedCycleParameters.particularState x) n

/-- The potential glued from the band-local potentials over the valid dyadic band cover from band
`N` on. -/
noncomputable def potential
    (x : CorrectionStep.CycleState (SelectedInitialization.Index B N0)) (N : ℕ) : VelocityField :=
  ValidDyadicBandCover.field h N (localPotential x)

/-- The pressure glued from the band-local pressures over the valid dyadic band cover from band `N`
on. -/
noncomputable def pressure
    (x : CorrectionStep.CycleState (SelectedInitialization.Index B N0)) (N : ℕ) : PressureField :=
  ValidDyadicBandCover.field h N (localPressure x)

/-- Off the axis, the band map sends the band-`n` native point of `w` to its band-`m` native
point: both bands use the same physical polar angle, so the whole fast fiber is kept. -/
private theorem nativePoint_bandMap (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (w : SpaceTime) (hr : 0 < PolarCharts.radius (PhysicalGraphBounds.radialProjection w)) :
    SelectedParticularCoherence.bandMap n m (SelectedCurrentParticularPhysical.nativePoint n w) =
      SelectedCurrentParticularPhysical.nativePoint m w := by
  have hp : 0 < (SelectedCurrentParticularPhysical.cylinderPoint w).2 0 := by
    simpa only [SelectedCurrentParticularPhysical.cylinderPoint, AxisymmetricResidual.pack_zero]
      using hr
  unfold SelectedCurrentParticularPhysical.nativePoint PhysicalParticularWave.nativeMap
  rw [SelectedParticularCoherence.bandMap_apply n m k hi,
    ← PhysicalParticularWave.waveEquiv_cylinderChange]
  congr 1
  simpa only [hi] using PhysicalParticularWave.cylinderChange_graph
    (ChartScales.Q_pos n) (ChartScales.Q_pos m) h (CommonWindow.index h n) k hp

/-- Two finite sums agree when the summands agree pointwise and each vanishes off its index set. -/
private theorem sum_eq_of_agree_and_zero {ι E : Type*} [AddCommMonoid E]
    (s t : Finset ι) (f g : ι → E) (he : ∀ i, f i = g i)
    (hf : ∀ i, i ∉ s → f i = 0) (hg : ∀ i, i ∉ t → g i = 0) :
    ∑ i ∈ s, f i = ∑ i ∈ t, g i :=
  Finset.sum_congr_of_eq_on_inter (fun i _ hi ↦ (he i).trans (hg i hi))
    (fun i _ hi ↦ (he i).symm.trans (hf i hi)) (fun i _ _ ↦ he i)

section Incoming

variable {σ : ℝ} {x : CorrectionStep.CycleState (SelectedInitialization.Index B N0)}
    {S : SelectedInitialization.Index B N0 → ℕ → Set LocalSignedRequest.Point}
    (H : CorrectionStep.CycleAnalyticInvariant SelectedInitialization.geometry (commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope S σ x)
    (C : SelectedCycleCoherence.Coherent x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hS : ∀ l n, IsClosed (S l n))
    (hcore : ∀ l n, S l n ⊆ SelectedCoreSupport.refinedCarrier l n)

include H

/-- Under the cycle invariant, the frequency of every current block in band `n` is the carrier
frequency of that band. -/
private theorem current_frequency (l : SelectedParticularStageControls.Label B N0) (n : ℕ) :
    ((SelectedCycleParameters.particularState x).coefficients.blocks l).frequency n =
      ChartScales.carrier h n :=
  SelectedCycleParameters.current_frequency x (l.2, l.1) (H.carrier (l.2, l.1)) n

include hcore in
/-- Each current block has its inputs supported in the refined core carrier. -/
private theorem refined_support (l : SelectedParticularStageControls.Label B N0) :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1))
      ((SelectedCycleParameters.particularState x).coefficients.blocks l)
      ((SelectedCycleParameters.particularState x).coefficients.gaussian l)
      ((SelectedCycleParameters.particularState x).coefficients.aliasCoefficients l) :=
  SelectedCycleAssembly.inputSupport_mono (H.inputSupport (l.2, l.1)) (hcore (l.2, l.1))

include C hN hcore in
/-- A label inactive in band `n` contributes zero potential and pressure modes at every point of
that band. -/
private theorem modes_zero_of_inactive (l : SelectedParticularStageControls.Label B N0)
    (j : ℤ) (n : ℕ) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n)
    (hl : l ∉ (SelectedCycleParameters.particularState x).coefficients.labels n) :
    SelectedCurrentParticularPhysical.localPotentialMode
        (SelectedCycleParameters.particularState x) l j n w = 0 ∧
      SelectedCurrentParticularPhysical.localPressureMode
        (SelectedCycleParameters.particularState x) l j n w = 0 := by
  apply SelectedCurrentWaveSupport.current_modes_zero_off_carrier hN
    (SelectedCycleParameters.particularState x) l (refined_support H hcore l) j n hw
  intro hc
  have ha := SelectedCyclePreservation.core_active (l.2, l.1) n
    (SelectedCurrentWaveSupport.nativePoint_parameterDomain n hw) hc
  have hb : (l.2, l.1) ∈ x.coefficients.labels n := by rwa [C.labels]
  exact hl ((SelectedCycleParameters.particularState_mem x n (l.2, l.1)).mpr hb)

include C hN hS hcore in
/-- The local potential and pressure of any two bands agree on their common points, off the axis by
band transport of each nonzero mode and on the axis because both vanish as germs. -/
private theorem local_fields_eq (n m : ℕ) {w : SpaceTime}
    (hn : w ∈ ValidDyadicBandCover.band h n) (hm : w ∈ ValidDyadicBandCover.band h m) :
    localPotential x n w = localPotential x m w ∧ localPressure x n w = localPressure x m w := by
  by_cases hr : 0 < PolarCharts.radius (PhysicalGraphBounds.radialProjection w)
  · have hord (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
        (hn : w ∈ ValidDyadicBandCover.band h n) (hm : w ∈ ValidDyadicBandCover.band h m) :
        localPotential x n w = localPotential x m w ∧
          localPressure x n w = localPressure x m w := by
      have he (l : SelectedParticularStageControls.Label B N0) (j : ℤ)
          (hj' : j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand) :
          SelectedCurrentParticularPhysical.localPotentialMode
              (SelectedCycleParameters.particularState x) l j n w =
            SelectedCurrentParticularPhysical.localPotentialMode
              (SelectedCycleParameters.particularState x) l j m w ∧
          SelectedCurrentParticularPhysical.localPressureMode
              (SelectedCycleParameters.particularState x) l j n w =
            SelectedCurrentParticularPhysical.localPressureMode
              (SelectedCycleParameters.particularState x) l j m w := by
        have hj := ((ParticularWaveAssembly.mem_modes x.coefficients.residualBand j).mp hj').1
        have hs := SelectedCycleCoherence.particular_source_inputs H hS hcore l
        have ht : ∀ s ∈ SelectedInitialCoherence.overlap n m, 0 < s.1 :=
          fun s hs ↦ standardRegion.time_pos s hs.1
        have hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m)
            (SelectedInitialCoherence.overlap n m) standardRegion.carrier := fun _ hs ↦ hs.2
        have hz : (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 ∈
            SelectedInitialCoherence.overlap n m := by
          refine ⟨SelectedCurrentWaveSupport.nativePoint_parameterDomain n hn, ?_⟩
          have he := nativePoint_bandMap n m k hi w hr
          rw [SelectedParticularCoherence.bandMap_apply n m k hi] at he
          have hp : (PhysicalParticularWave.parameterChange h (ChartScales.Q n) (ChartScales.Q m)
              (SelectedCurrentParticularPhysical.nativePoint n w).1.1).2 =
              (SelectedCurrentParticularPhysical.nativePoint m w).1.1.2 :=
            congrArg (fun z : PhysicalParticularWave.WaveSpace ↦ z.1.1.2) he
          have hs : (PhysicalParticularWave.parameterChange h (ChartScales.Q n) (ChartScales.Q m)
              (SelectedCurrentParticularPhysical.nativePoint n w).1.1).2 =
              GaugeStateCoherence.bandSlowEquiv h n m
                (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 :=
            congrArg (fun z : CorrectionStep.CyclePoint ↦ z.2.1)
              (SelectedReferenceRebase.associatedChart_stateChart n m 0
                ((SelectedCurrentParticularPhysical.nativePoint n w).1.1, 0))
          change GaugeStateCoherence.bandSlowEquiv h n m
              (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 ∈ standardRegion.carrier
          rw [← hs, hp]
          exact SelectedCurrentWaveSupport.nativePoint_parameterDomain m hm
        have hpot (q : ℕ) : SelectedCurrentParticularPhysical.nativePotential
            (SelectedCycleParameters.particularState x) l j q =
            SelectedParticularPotentialCoherence.potential
              (SelectedCycleParameters.particularState x) l j q := by
          rw [SelectedParticularPotentialCoherence.potential_eq_copyData]
          unfold SelectedCurrentParticularPhysical.nativePotential
          rw [SelectedCurrentParticularPhysical.copyData_eq_coherence _ _ _ (current_frequency H l)]
        have hpre (q : ℕ) : SelectedCurrentParticularPhysical.nativePressure
            (SelectedCycleParameters.particularState x) l j q =
            SelectedParticularPotentialCoherence.pressureMode
              (SelectedCycleParameters.particularState x) l j q := by
          rw [SelectedParticularPotentialCoherence.pressureMode_eq_copyData]
          unfold SelectedCurrentParticularPhysical.nativePressure
          rw [SelectedCurrentParticularPhysical.copyData_eq_coherence _ _ _ (current_frequency H l)]
        have ha := SelectedParticularPotentialCoherence.potential_band
          (SelectedCycleParameters.particularState x) l hs (current_frequency H l)
          (SelectedInitialCoherence.overlap_open n m) ht n m k hi hmap
          (C.reference_state n m k hi) (C.reference_block l n m k hi)
          j hj (SelectedCurrentParticularPhysical.nativePoint n w) hz
        have hp := SelectedParticularPotentialCoherence.pressureMode_band
          (SelectedCycleParameters.particularState x) l hs (current_frequency H l)
          (SelectedInitialCoherence.overlap_open n m) ht n m k hi hmap
          (C.reference_state n m k hi) (C.reference_block l n m k hi)
          j hj (SelectedCurrentParticularPhysical.nativePoint n w) hz
        rw [nativePoint_bandMap n m k hi w hr, ← hpot n, ← hpot m] at ha
        rw [nativePoint_bandMap n m k hi w hr, ← hpre n, ← hpre m] at hp
        exact ⟨CurrentParticularPhysicalCoherence.localPotentialMode_eq_of_native _ l j n m w ha,
          CurrentParticularPhysicalCoherence.localPressureMode_eq_of_native _ l j n m w hp⟩
      have hzn := fun l hl j ↦ modes_zero_of_inactive H C hN hcore l j n hn hl
      have hzm := fun l hl j ↦ modes_zero_of_inactive H C hN hcore l j m hm hl
      constructor <;> apply sum_eq_of_agree_and_zero
      · exact fun l ↦ Finset.sum_congr rfl fun j hj ↦ (he l j hj).1
      · exact fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ (hzn l hl j).1
      · exact fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ (hzm l hl j).1
      · exact fun l ↦ Finset.sum_congr rfl fun j hj ↦ (he l j hj).2
      · exact fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ (hzn l hl j).2
      · exact fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ (hzm l hl j).2
    rcases le_total (CommonWindow.index h n) (CommonWindow.index h m) with hle | hle
    · exact hord n m _ (Nat.add_sub_of_le hle) hn hm
    · have hh := hord m n _ (Nat.add_sub_of_le hle) hm hn
      exact ⟨hh.1.symm, hh.2.symm⟩
  · have haxis : PhysicalGraphBounds.radialProjection w = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm ((PolarCharts.norm_le_radius _).trans (le_of_not_gt hr)) (norm_nonneg _)
    have hzn := SelectedCurrentWaveSupport.current_local_axis_germs hN
      (SelectedCycleParameters.particularState x) (refined_support H hcore) n hn haxis
    have hzm := SelectedCurrentWaveSupport.current_local_axis_germs hN
      (SelectedCycleParameters.particularState x) (refined_support H hcore) m hm haxis
    exact ⟨hzn.1.eq_of_nhds.trans hzm.1.eq_of_nhds.symm,
      hzn.2.eq_of_nhds.trans hzm.2.eq_of_nhds.symm⟩

include C hN hS hcore in
/-- The band-local potentials and pressures form compatible families over the valid dyadic cover. -/
theorem compatible (N : ℕ) :
    ValidDyadicBandCover.Compatible h N (localPotential x) ∧
      ValidDyadicBandCover.Compatible h N (localPressure x) := by
  constructor
  · intro n m w hw
    exact (local_fields_eq H C hN hS hcore n.val m.val hw.1 hw.2).1
  · intro n m w hw
    exact (local_fields_eq H C hN hS hcore n.val m.val hw.1 hw.2).2

include C hN hS hcore in
/-- Near any point of band `n ≥ N`, the glued potential coincides with the band-`n` local potential.
-/
private theorem potential_germ (N n : ℕ) (hn : N ≤ n) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) :
    potential x N =ᶠ[𝓝 w] localPotential x n :=
  ValidDyadicBandCover.field_germ outgoing.data.h_pos outgoing.data.h_lt_half
    (compatible H C hN hS hcore N).1 hn hw

include C hN hS hcore in
/-- Near any point of band `n ≥ N`, the glued pressure coincides with the band-`n` local pressure.
-/
private theorem pressure_germ (N n : ℕ) (hn : N ≤ n) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) :
    pressure x N =ᶠ[𝓝 w] localPressure x n :=
  ValidDyadicBandCover.field_germ outgoing.data.h_pos outgoing.data.h_lt_half
    (compatible H C hN hS hcore N).2 hn hw

include C hN hS hcore in
/-- Pointwise form of `potential_germ` and `pressure_germ`. -/
theorem fields_eq (N n : ℕ) (hn : N ≤ n) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) :
    potential x N w = localPotential x n w ∧ pressure x N w = localPressure x n w :=
  ⟨(potential_germ H C hN hS hcore N n hn hw).eq_of_nhds,
    (pressure_germ H C hN hS hcore N n hn hw).eq_of_nhds⟩

include C hN hS hcore in
/-- Near any point of band `n ≥ N`, the spatial curl of the glued potential is the curl of the
band-`n` local potential. -/
theorem potential_curl_germ (N n : ℕ) (hn : N ≤ n) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) :
    SpatialCurl.spatialCurl (potential x N) =ᶠ[𝓝 w] SpatialCurl.spatialCurl (localPotential x n) :=
  SpatialCurl.spatialCurl_eventuallyEq (potential_germ H C hN hS hcore N n hn hw)

include C hN hS hcore in
/-- Outside the active window of the slow variable, the glued potential and pressure vanish near
every point of the physical sublevel set `Q ≤ qbig`. -/
theorem active_zero_germs {N : ℕ} {qbig : ℝ} (hqbig : qbig ≤ ChartScales.Q N)
    {w : SpaceTime} (hw : w ∈ CutStageEstimates.physicalSublevel h qbig)
    (hX : (SlowBorelBase.cartesianChart h w).2.1 ∉
      Icc (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal)) :
    (potential x N =ᶠ[𝓝 w] fun _ ↦ 0) ∧ (pressure x N =ᶠ[𝓝 w] fun _ ↦ 0) := by
  have hc := compatible H C hN hS hcore N
  exact SelectedCurrentWaveSupport.current_field_active_germs hN
    (SelectedCycleParameters.particularState x) (refined_support H hcore) hc.1 hc.2 hqbig hw hX

include C hN hS hcore in
/-- The glued potential and pressure have the shrinking support property on the sublevel set `Q ≤
qbig`, with the outer support constant of the physical stage. -/
theorem shrinking_support {N : ℕ} {qbig : ℝ} (hqbig : qbig ≤ ChartScales.Q N) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        qbig (potential x N) ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        qbig (pressure x N) := by
  have hc := compatible H C hN hS hcore N
  exact SelectedCurrentWaveSupport.current_field_support hN
    (SelectedCycleParameters.particularState x) (refined_support H hcore) hc.1 hc.2 hqbig

include C hN hS hcore in
/-- The glued potential vanishes on the axis within the local mixed domain. -/
theorem axis_zero {N : ℕ} {qbig : ℝ} (hqbig : qbig ≤ ChartScales.Q N) :
    GermCandidateAssembly.AxisZeroOn (MixedAxisPreservation.localDomain h qbig) (potential x N) :=
  SelectedCurrentWaveSupport.current_field_axisZeroOn hN
    (SelectedCycleParameters.particularState x) (refined_support H hcore)
    (compatible H C hN hS hcore N).1 hqbig

include C hN hS hcore in
/-- The glued potential and pressure are smooth on the physical sublevel set `Q ≤ qbig`: each
band-local field is smooth on its band, off the axis by the smoothness of the particular
solve under the cycle invariant with refined supports, and on the axis as a zero germ. -/
theorem fields_smooth {N : ℕ} {qbig : ℝ} (hqbig : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ (potential x N) (CutStageEstimates.physicalSublevel h qbig) ∧
      ContDiffOn ℝ ∞ (pressure x N) (CutStageEstimates.physicalSublevel h qbig) := by
  have hI : SelectedParticularCycleData.Invariant σ x :=
    { H with inputSupport := fun l ↦
      SelectedCycleAssembly.inputSupport_mono (H.inputSupport l) (hcore l) }
  have hs (n : ℕ) (w : SpaceTime) (hw : w ∈ ValidDyadicBandCover.band h n) :
      ContDiffAt ℝ ∞ (localPotential x n) w ∧ ContDiffAt ℝ ∞ (localPressure x n) w := by
    by_cases haxis : PhysicalGraphBounds.radialProjection w = 0
    · have hz := SelectedCurrentWaveSupport.current_local_axis_germs hN
        (SelectedCycleParameters.particularState x) (refined_support H hcore) n hw haxis
      exact ⟨contDiffAt_const.congr_of_eventuallyEq hz.1,
        contDiffAt_const.congr_of_eventuallyEq hz.2⟩
    · exact SelectedCurrentParticularPhysical.localFields_contDiffAt_of_invariant
        hI hN n (norm_pos_iff.mpr haxis)
        (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
          (PhysicalGraphBounds.radialProjection w))
        (SelectedCurrentParticularPhysical.chosenChart_valid haxis)
        ⟨SelectedCurrentWaveSupport.nativePoint_parameterDomain n hw, Set.mem_univ _⟩
  have hc := compatible H C hN hS hcore N
  exact ⟨ValidDyadicBandCover.field_smooth outgoing.data.h_pos outgoing.data.h_lt_half hc.1 hqbig
      (fun n _ w hw ↦ (hs n w hw).1.contDiffWithinAt),
    ValidDyadicBandCover.field_smooth outgoing.data.h_pos outgoing.data.h_lt_half hc.2 hqbig
      (fun n _ w hw ↦ (hs n w hw).2.contDiffWithinAt)⟩

end Incoming

end NavierStokes.SelectedValidBandWaves
