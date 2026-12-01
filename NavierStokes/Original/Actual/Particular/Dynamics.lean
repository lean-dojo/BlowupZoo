/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.FrameMatch
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Dynamics of the particular correction

The current harmonic residual is solved on the common cover, and the solved wave cancels it up
to the good and Gaussian parts. These pointwise identities are step (i) of Proposition 9.6 of
the paper. Starting from the frame matching `associated_frame_match`, the
principal, tangency and raw-jet identities hold on each control patch, and the curl, divergence
and cancellation identities of Section 7.4 then hold on the whole strip by the support
alternative. The last part assembles the finite harmonic blocks, proves their smoothness and
mode-solenoidality, and moves the linear cancellation to cycle points. Quantitative controls come
from `SelectedParticularStageControls`.

## Main definitions

* `SupportData`: the support alternative supplied by the incoming source and the common-cover
  cutoff.
* `currentWave`: the corrected common wave of a label and a harmonic.
* `currentUpdate`: the update block of a label at a truncation, and `cycleUpdate` the same block
  on cycle points.

## Main results

* `native_tangency_germ`: on a control patch, the normal component of the raw amplitude vanishes
  near the point.
* `pressure_smooth`: each pressure mode of the common wave is smooth.
* `cycle_modeSolenoidal`: the cycle update block is mode-solenoidal.
* `cycle_context_linear_cancellation`: on cycle points, the current residual is cancelled by the
  finite common-cover solve.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: `Lm(tm, πm) = −fm` for the cut solutions; Section 7.4: the
  cutoff residual (7.40); Lemma 7.7: exact curls with zero divergence.
-/

open NavierStokes.PhysicalParticularWave (Parameter)

noncomputable section

namespace NavierStokes.SelectedParticularDynamics

open Set Function Filter HarmonicCalculus
open CorrectionInitialization CorrectionState CorrectionStep
open SelectedParticularStageControls CommonCoverSolve TorusInverse ParticularWaveBounds
open ParticularWaveAssembly
open scoped ContDiff Topology InnerProductSpace BigOperators

variable {B N0 : ℕ}

/-- Graph directions along a selection of active pairs. -/
private noncomputable def selectedDirections (e : ℕ → ActivePair B N0) :
    LinearWaveBounds.GraphDirections Native :=
  { directions (B := B) with
    radialScale := fun q ↦ (directions (B := B)).radialScale (selectedBand e q)
    fastScale := fun q ↦ (directions (B := B)).fastScale (selectedBand e q) }

/-- Source strip along a selection of active pairs. -/
private noncomputable def modalStrip (e : ℕ → ActivePair B N0) :=
  UniformPrimaryWeights.reindexedStrip
    (CommonCoverClass.sourceStrip (SelectedParticularControl.angleStrip (selectedStrip e)))
    (fun q ↦ (q, ()))

section Harmonic

variable {x : CycleState (Label B N0)} (Hc : PreservesCarriers x) {α : ℝ} (j : ℤ) (hj : j ≠ 0)
  (Hs : LabelSumBounds.UniformWaveClass
    (CommonCoverClass.sourceStrip (SelectedParticularControl.angleStrip slowStrip))
    nativeEnvelope α (currentSource x j))

/-- Nonzero harmonics have nonzero data frequency. -/
theorem frequency_ne {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) :
    (data x l j).background.frequency n ≠ 0 := by
  rw [data_frequency Hc]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hj)
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos SelectedPrimary.h n)).ne'

/-- Points of a control patch have positive radius and time, and their reference point lies in the
carrier, the phase interval and the clock core. -/
private theorem controlPatch_geometry (x : CycleState (Label B N0)) (l : Label B N0)
    (n : ℕ) (k : Frequency) {z : Native} (hz : z ∈ controlPatch l n k) :
    0 < z.1.1.1 ∧ 0 < z.1.1.2.1 ∧
    (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2 ∧
    (referencePoint l n k z).2.2 ∈ Ioo 0 ((SelectedPrimary.phases B N0 l.1).L l.2) ∧
    (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core := by
  have hp := SelectedPrimaryCoherence.piece_domain_positive SelectedPrimary.standardRegion
    (show nativeToFull z ∈ (HarmonicWaveInteraction.productStrip
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
        SelectedPrimary.standardRegion)).domain from hz.2.1.1)
  have hslow : (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier l.2 :=
    hz.2.1.2.1
  have hclock : 0 < PhysicalParticularWave.clockWeight SelectedPrimary.h
      (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) :=
    PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos _) _
  have hc : (referencePoint l n k z).2 =
      CopySolveCompatibility.nativeTimeMap 0
        (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
          (ChartScales.Q (BaseChartJets.cellBand l.2)))
        (((canonicalParameters l).geometry n).coordinates k z.2) :=
    (transported_coordinates x l n k z).symm
  have ht : (referencePoint l n k z).2.2 ∈ Ioo 0 ((SelectedPrimary.phases B N0 l.1).L l.2) := by
    rw [hc]
    simp only [CopySolveCompatibility.nativeTimeMap, zero_add, mem_Ioo]
    refine ⟨mul_pos hclock hz.2.1.2.2.1, ?_⟩
    have hh := (lt_div_iff₀ hclock).mp hz.2.1.2.2.2
    simp only [mul_comm] at hh ⊢
    exact hh
  refine ⟨hp.1, hp.2, hslow, ht, ?_⟩
  change (referencePoint l n k z).2.1 ∈
    Icc (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius ∧
    (referencePoint l n k z).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.2)
  constructor
  · rw [hc]
    exact hz.2.2
  · exact ⟨ht.1.le, ht.2.le⟩

include Hc hj Hs in
/-- On a control patch, the raw data satisfy the principal identity. -/
private theorem native_principal (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    ((data x l j).raw k).principal (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n z = -(data x l j).source n z := by
  let e : ℕ → ActivePair B N0 := fun _ ↦ ⟨(l, n), hz.1⟩
  obtain ⟨hR, hT, hp, ht, hc⟩ := controlPatch_geometry x l n k hz
  have hcell : z ∈ selectedPatch e () 0 k := selected_controlPatch e () 0 k ▸ hz
  have hindex := CommonWindow.index_le (h := SelectedPrimary.h) hz.1.2
  have hnormal :
      (selectedBackground e x j ()).normal (modalStrip e) (selectedDirections e) 0 z =
        (data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n z := rfl
  have hN : (selectedBackground e x j ()).normal (modalStrip e) (selectedDirections e) 0 z =
      (selectedTangent e x j () 0).normal
        (ParticularWaveBounds.nativePoint (selectedGeometry e () 0) k z) := by
    rw [hnormal]
    exact native_normal_match Hc l j hj n k hindex hR hT hp ⟨ht.1.le, ht.2.le⟩ hc
  have hδ : (selectedTangent e x j () 0).damping
      (ParticularWaveBounds.nativePoint (selectedGeometry e () 0) k z) =
      (modalStrip e).epsilon 0 * (selectedBackground e x j ()).frequency 0 ^ 2 *
        ‖(selectedBackground e x j ()).normal (modalStrip e) (selectedDirections e) 0 z‖ ^ 2 := by
    rw [hnormal]
    exact native_damping_match Hc l j n k hindex hR hT hc
  exact NativePrincipalEquations.complexCopyCoefficients_principal_at
    (s := modalStrip e) (dirs := selectedDirections e)
    (frame := fun r ↦ selectedFrame e r) (t := selectedTangent e x j ())
    (source := selectedSource e x j ()) (harmonic := j)
    (g := selectedGeometry e ()) (L := selectedLength e ())
    (envelope := selectedPulseEnvelope e ()) (K := fun r ↦ selectedPatch e () r)
    (selectedBackground e x j ())
    (fun r ↦ ScaledParticularControl.length_pos (selectedConstruction e) (selectedClock e) () r)
    ((selectedSourceControl e x (preserves_frequency Hc) j hj Hs
      ParticularWaveBounds.realPart).pull (fun q ↦ (q, ())))
    ((selectedSourceControl e x (preserves_frequency Hc) j hj Hs
      ParticularWaveBounds.imagPart).pull (fun q ↦ (q, ())))
    0 k hz.2.1.1 hcell (frequency_ne Hc l j hj n) hN hδ (native_fast x l n hindex)
    (native_action_match x l j n k hindex hR hT)

include Hc hj Hs in
/-- On a control patch, the normal component of the raw amplitude vanishes near the point. -/
theorem native_tangency_germ (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    (fun y ↦ normalDot ((data x l j).background.normal
      (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B)) n y)
      ((data x l j).amplitude n k y)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  let e : ℕ → ActivePair B N0 := fun _ ↦ ⟨(l, n), hz.1⟩
  obtain ⟨hR, hT, hp, ht, hc⟩ := controlPatch_geometry x l n k hz
  have hN : (selectedBackground e x j ()).normal (modalStrip e) (selectedDirections e) 0 =ᶠ[𝓝 z]
      fun y ↦ (selectedTangent e x j () 0).normal
        (ParticularWaveBounds.nativePoint (selectedGeometry e () 0) k y) :=
    native_normal_germ Hc l j hj n k (CommonWindow.index_le hz.1.2) hR hT hp ht hc
  exact complexCopy_tangent_germ
    (s := modalStrip e) (ds := selectedDirections e)
    (frame := fun r ↦ selectedFrame e r) (t := selectedTangent e x j ())
    (source := selectedSource e x j ()) (j := j)
    (g := selectedGeometry e ()) (len := selectedLength e ())
    (envelope := selectedPulseEnvelope e ()) (C := fun r ↦ selectedPatch e () r)
    (selectedBackground e x j ())
    (fun r ↦ ScaledParticularControl.length_pos (selectedConstruction e) (selectedClock e) () r)
    ((selectedSourceControl e x (preserves_frequency Hc) j hj Hs
      ParticularWaveBounds.realPart).pull (fun q ↦ (q, ())))
    ((selectedSourceControl e x (preserves_frequency Hc) j hj Hs
      ParticularWaveBounds.imagPart).pull (fun q ↦ (q, ())))
    0 k hz.2.1.1 (selected_controlPatch e () 0 k ▸ hz) hN

include Hc hj Hs in
/-- On a control patch, the raw jet identities hold. -/
private theorem native_rawJets (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    ClosedNativeWaveIdentities.RawJetsAt ((data x l j).raw k)
      (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B))
      (fun m ↦ (data x l j).cutoff m k) n z := by
  obtain ⟨hR, hT, hp, ht, hcore⟩ := controlPatch_geometry x l n k hz
  have hindex := CommonWindow.index_le (h := SelectedPrimary.h) hz.1.2
  have hraw := SelectedParticularStageControls.raw_jets x (preserves_frequency Hc) j hj Hs
  exact rawJets_at Hc l j n k hindex hR hT hp ⟨ht.1.le, ht.2.le⟩ hcore
    (hraw.1.smooth l n k z hz.2.1.1 hz) (hraw.2.smooth l n k z hz.2.1.1 hz)

include Hc hj Hs in
/-- The common-cover inverse solves the current source at every
closed transverse cell point. -/
private theorem native_cancellation (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    ((data x l j).corrected (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) k).harmonicResidual (UniformBlockBounds.nativeStrip associatedStrip)
        (directions (B := B)) n z +
        (fun i ↦ (data x l j).source n z i *
          carrier ((data x l j).background.frequency n) ((data x l j).background.phase n) z) =
      (fun i ↦ ((data x l j).localGood (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n k z i +
          (data x l j).localGaussian (directions (B := B)) n k z i) *
        carrier ((data x l j).background.frequency n) ((data x l j).background.phase n) z) := by
  obtain ⟨hR, hT, _⟩ := controlPatch_geometry x l n k hz
  exact (native_rawJets Hc j hj Hs l n k hz).cancellation (native_angular x l j n k)
    (native_geometry x l j n hR hT).radial_radius (data x l j).source
    (native_principal Hc j hj Hs l n k hz)

include Hc hj Hs in
/-- On a control patch, the corrected amplitude is divergence free. -/
private theorem native_divergence_zero (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    cylindricalDivergence ((data x l j).background.radius n)
      ((directions (B := B)).radialField n) (fun _ ↦ (directions (B := B)).angular)
      ((directions (B := B)).axialField (UniformBlockBounds.nativeStrip associatedStrip) n)
      (vectorMode ((data x l j).background.frequency n) ((data x l j).background.phase n)
        (((data x l j).corrected (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) k).amplitude n)) z = 0 := by
  obtain ⟨hR, hT, _⟩ := controlPatch_geometry x l n k hz
  exact ClosedNativeWaveIdentities.native_divergence_zero_at (a := data x l j)
    (s := UniformBlockBounds.nativeStrip associatedStrip) (d := directions (B := B)) n k z
    (native_rawJets Hc j hj Hs l n k hz) (native_geometry x l j n hR hT)
    (frequency_ne Hc l j hj n) (native_tangency_germ Hc j hj Hs l n k hz)

/-- The support information supplied by the incoming source and
the common-cover cutoff. The last alternative is proved by zero source
on the whole native solve path. -/
structure SupportData (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) where
  /-- The native cells that contain the support of the common-cover cutoff. -/
  cells : PeriodizedWaveBounds.Cells Native Frequency
  /-- Each cutoff is supported in its designated native cell. -/
  cutoff_support : ∀ n k, support ((data x l j).cutoff n k) ⊆ cells.carrier n k
  /-- Each cell point is controlled, or the cutoff or all source fields vanish near that point. -/
  cover : ∀ n k z, z ∈ (UniformBlockBounds.nativeStrip associatedStrip).domain →
    z ∈ cells.carrier n k → z ∈ controlPatch l n k ∨
      ((data x l j).cutoff n k =ᶠ[𝓝 z] fun _ ↦ 0) ∨
      (((data x l j).amplitude n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
        ((data x l j).pressure n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
        ((data x l j).source n =ᶠ[𝓝 z] fun _ ↦ 0))

/-- Vanishing amplitude and pressure germs give vanishing localized germs. -/
private theorem localized_zero_of_fields {D I : Type} [NormedAddCommGroup D]
    (a : PeriodizedWaveBounds.CopyData D I) {n : ℕ} {k : I} {z : D}
    (ha : a.amplitude n k =ᶠ[𝓝 z] fun _ ↦ 0)
    (hp : a.pressure n k =ᶠ[𝓝 z] fun _ ↦ 0) :
    ((a.localized k).amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    ((a.localized k).pressure n =ᶠ[𝓝 z] fun _ ↦ 0) := by
  constructor
  · filter_upwards [ha] with y hy
    change a.cutoff n k y • a.amplitude n k y = 0
    rw [hy, smul_zero]
  · filter_upwards [hp] with y hy
    change (a.cutoff n k y : ℂ) * a.pressure n k y = 0
    rw [hy, mul_zero]

/-- A carrier point is in the control patch, or the localized amplitude and pressure vanish
near it. -/
theorem SupportData.localized_alternative {x : CycleState (Label B N0)}
    {l : Label B N0} {j : ℤ} (S : SupportData x l j)
    {n : ℕ} {k : Frequency} {z : Native}
    (hz : z ∈ (UniformBlockBounds.nativeStrip associatedStrip).domain)
    (hk : z ∈ S.cells.carrier n k) : z ∈ controlPatch l n k ∨
      (((data x l j).localized k).amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      (((data x l j).localized k).pressure n =ᶠ[𝓝 z] fun _ ↦ 0) := by
  rcases S.cover n k z hz hk with hc | hcut | ⟨ha, hp, _⟩
  · exact Or.inl hc
  · exact Or.inr (PeriodizedWaveBounds.CopyData.localized_zero_germs _ hcut)
  · exact Or.inr (localized_zero_of_fields _ ha hp)

/-- Corrected common wave of label `l` and harmonic `j`. -/
noncomputable def currentWave (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) :=
  (parameters x l).wave associatedStrip (assembly x l).context (assembly x l).state
    (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput j

include Hc hj Hs in
/-- On the strip, the common residual plus source equals the good plus Gaussian part. -/
private theorem common_cancellation (l : Label B N0) (S : SupportData x l j) (n : ℕ) {z : Native}
    (hz : z ∈ (UniformBlockBounds.nativeStrip associatedStrip).domain) :
    (currentWave x l j).harmonicResidual (UniformBlockBounds.nativeStrip associatedStrip)
        (directions (B := B)) n z +
      (fun i ↦ (data x l j).source n z i *
        carrier ((data x l j).background.frequency n) ((data x l j).background.phase n) z) =
      (fun i ↦ ((data x l j).globalGood (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n z i + (data x l j).globalGaussian (directions (B := B)) n z i) *
        carrier ((data x l j).background.frequency n) ((data x l j).background.phase n) z) := by
  apply (data x l j).common_cancellation S.cells S.cutoff_support
    (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B)) ?_ n hz
  intro m k y hy hk
  rcases S.cover m k y hy hk with hc | hcut | ⟨ha, hp, hf⟩
  · exact native_cancellation Hc j hj Hs l m k hc
  · exact cancellation_of_cutoff_germ _ _ _ hcut
  · obtain ⟨ha', hp'⟩ := localized_zero_of_fields _ ha hp
    exact CorrectionStep.local_cancellation_of_zero_germs _ _ _ ha' hp'
      ((data x l j).localGaussian_zero_of_fields _ ha hf) hf

include Hc hj Hs in
/-- On the strip, the common amplitude is divergence free. -/
private theorem common_divergence_zero (l : Label B N0) (S : SupportData x l j) (n : ℕ) {z : Native}
    (hz : z ∈ (UniformBlockBounds.nativeStrip associatedStrip).domain) :
    cylindricalDivergence ((data x l j).background.radius n)
      ((directions (B := B)).radialField n) (fun _ ↦ (directions (B := B)).angular)
      ((directions (B := B)).axialField (UniformBlockBounds.nativeStrip associatedStrip) n)
      (vectorMode ((currentWave x l j).frequency n) ((currentWave x l j).phase n)
        ((currentWave x l j).amplitude n)) z = 0 := by
  apply (data x l j).common_divergence_zero S.cells S.cutoff_support
    (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B)) ?_ n hz
  intro m k y hy hk
  rcases S.localized_alternative hy hk with hc | ⟨ha, _⟩
  · exact native_divergence_zero Hc j hj Hs l m k hc
  · exact (LocalizedCurlRealization.native_identities_of_zero_germ _ _ _ ha).2

include Hc hj Hs in
/-- The common amplitude and pressure are smooth on the strip. -/
private theorem common_smooth (l : Label B N0) (S : SupportData x l j) (n : ℕ) :
    ContDiffOn ℝ ∞ ((currentWave x l j).amplitude n)
      (UniformBlockBounds.nativeStrip associatedStrip).domain ∧
    ContDiffOn ℝ ∞ ((currentWave x l j).pressure n)
      (UniformBlockBounds.nativeStrip associatedStrip).domain := by
  have hs := (UniformBlockBounds.nativeStrip associatedStrip).isOpen_domain
  constructor <;> apply hs.contDiffOn_iff.mpr <;> intro z hz
  · by_cases he : ∃ k, z ∈ S.cells.carrier n k
    · obtain ⟨k, hk⟩ := he
      have hn : ContDiffAt ℝ ∞
          (((data x l j).corrected (UniformBlockBounds.nativeStrip associatedStrip)
            (directions (B := B)) k).amplitude n) z := by
        rcases S.localized_alternative hz hk with hc | ⟨ha, _⟩
        · exact (native_rawJets Hc j hj Hs l n k hc).corrected_amplitude
        · exact contDiffAt_const.congr_of_eventuallyEq
            (LocalizedCurlRealization.native_zero_germs _ _ _ ha).2.1
      exact hn.congr_of_eventuallyEq ((data x l j).commonCorrected_amplitude_germ
        S.cells S.cutoff_support (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n hk)
    · exact contDiffAt_const.congr_of_eventuallyEq ((data x l j).commonCorrected_zero_germ
        S.cells S.cutoff_support (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) (not_exists.mp he))
  · by_cases he : ∃ k, z ∈ S.cells.carrier n k
    · obtain ⟨k, hk⟩ := he
      have hn : ContDiffAt ℝ ∞ (((data x l j).localized k).pressure n) z := by
        rcases S.localized_alternative hz hk with hc | ⟨_, hp⟩
        · have hr := (SelectedParticularStageControls.raw_jets x (preserves_frequency Hc) j hj Hs).2
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
            (native_cutoff_smooth x l j n k).contDiffAt).mul (hr.smooth l n k z hz hc)
        · exact contDiffAt_const.congr_of_eventuallyEq hp
      exact hn.congr_of_eventuallyEq
        ((data x l j).common_pressure_germ S.cells S.cutoff_support n hk)
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((data x l j).common_zero_germs S.cells S.cutoff_support (not_exists.mp he)).2

/-- The common amplitude is angularly invariant. -/
theorem common_amplitude_invariant (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) :
    CopyAngularInvariance.Invariant (directions (B := B)).angular
        ((currentWave x l j).amplitude n) :=
  (data x l j).commonCorrected_invariant (UniformBlockBounds.nativeStrip associatedStrip)
    (directions (B := B)) (directions (B := B)).angular
    (fun m k ↦ (native_angular x l j m k).cutoff)
    (fun m k ↦ (native_angular x l j m k).amplitude)
    (fun m ↦ (native_angular x l j m 0).radius)
    (fun m ↦ (native_angular x l j m 0).radial_field)
    (fun _ ↦ CopyAngularInvariance.Invariant.const _)
    (fun m ↦ (native_angular x l j m 0).phase) n

/-- The common pressure is angularly invariant. -/
theorem common_pressure_invariant (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) :
    CopyAngularInvariance.Invariant (directions (B := B)).angular
        ((currentWave x l j).pressure n) :=
  (data x l j).common_pressure_invariant (directions (B := B)).angular
    (fun m k ↦ (native_angular x l j m k).cutoff)
    (fun m k ↦ (native_angular x l j m k).pressure) n

/-- The common good part is angularly invariant. -/
private theorem common_good_invariant (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) :
    CopyAngularInvariance.Invariant (directions (B := B)).angular
      ((data x l j).globalGood (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n) :=
  (data x l j).globalGood_invariant (UniformBlockBounds.nativeStrip associatedStrip)
    (directions (B := B))
    (fun m k ↦ (native_angular x l j m k).cutoff)
    (fun m k ↦ (native_angular x l j m k).amplitude)
    (fun m k ↦ (native_angular x l j m k).pressure)
    (fun m ↦ (native_angular x l j m 0).radius)
    (fun m ↦ (native_angular x l j m 0).radial_base)
    (fun m ↦ (native_angular x l j m 0).frequency_base)
    (fun m ↦ (native_angular x l j m 0).axial_base)
    (fun m ↦ (native_angular x l j m 0).radial_field)
    (fun _ ↦ CopyAngularInvariance.Invariant.const _)
    (fun m ↦ (native_angular x l j m 0).phase) n

/-- The common Gaussian part is angularly invariant. -/
private theorem common_gaussian_invariant (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) :
    CopyAngularInvariance.Invariant (directions (B := B)).angular
      ((data x l j).globalGaussian (directions (B := B)) n) :=
  (data x l j).globalGaussian_invariant (directions (B := B)) (directions (B := B)).angular
    (fun m k ↦ (native_angular x l j m k).cutoff)
    (fun m k ↦ (native_angular x l j m k).amplitude)
    (by
      intro m
      change CopyAngularInvariance.Invariant (((0 : Parameter), 1), (0 : Plane))
        (angleLift (residualSource (assembly x l).context (assembly x l).state
          (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput j m))
      exact angleLift_invariant _) n

/-- Preserved carriers have nonzero frequencies. -/
private theorem source_frequency_ne {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (n : ℕ) : (assembly x l).carrierBlock.frequency n ≠ 0 := by
  change (x.coefficients.blocks l).frequency n ≠ 0
  rw [preserves_frequency Hc]
  exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos SelectedPrimary.h n)).ne'

/-- Update block of label `l` at truncation `N`. -/
noncomputable def currentUpdate (x : CycleState (Label B N0)) (l : Label B N0) (N : ℕ) :=
  (parameters x l).updateBlock associatedStrip (assembly x l).context (assembly x l).state
    (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput N

/-- Good block of label `l` at truncation `N`. -/
noncomputable def currentGood (x : CycleState (Label B N0)) (l : Label B N0) (N : ℕ) :=
  (parameters x l).goodBlock associatedStrip (assembly x l).context (assembly x l).state
    (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput N

/-- Gaussian block of label `l` at truncation `N`. -/
noncomputable def currentGaussian (x : CycleState (Label B N0)) (l : Label B N0) (N : ℕ) :=
  (parameters x l).gaussianBlock (assembly x l).context (assembly x l).state
    (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput N

/-- The update velocity and pressure are the real parts of the sums of the common wave modes. -/
private theorem update_represents {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (N : ℕ) :
    (currentUpdate x l N).oscillation =
      (fun n z i ↦ ∑ j ∈ modes N, (vectorMode ((currentWave x l j).frequency n)
        ((currentWave x l j).phase n) ((currentWave x l j).amplitude n) (angleShuffle z) i).re) ∧
    (currentUpdate x l N).oscillatoryPressure =
      (fun n z ↦ ∑ j ∈ modes N, (mode ((currentWave x l j).frequency n)
        ((currentWave x l j).phase n) ((currentWave x l j).pressure n) (angleShuffle z)).re) := by
  have hθ : (directions (B := B)).angular = (((0 : Parameter), 1), (0 : Plane)) := rfl
  constructor
  · funext n z i
    rw [currentUpdate, ParticularParameters.updateBlock, assembledBlock_value]
    apply Finset.sum_congr rfl
    intro j _
    have hinv := common_amplitude_invariant x l j n
    rw [hθ] at hinv
    have hi := invariant_angleShuffle hinv z.1 z.2
    change Complex.re (_ * _) = ((currentWave x l j).amplitude n (angleShuffle z) i *
      carrier
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).frequency n)
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).phase n)
        (angleShuffle z)).re
    rw [residualCarrier_character (parameters x l).background (assembly x l).carrierBlock j
      (source_frequency_ne Hc l) n z, hi]
    rfl
  · funext n z
    rw [currentUpdate, ParticularParameters.updateBlock, assembledBlock_pressure_value]
    apply Finset.sum_congr rfl
    intro j _
    have hinv := common_pressure_invariant x l j n
    rw [hθ] at hinv
    have hi := invariant_angleShuffle hinv z.1 z.2
    change Complex.re (_ * _) = ((currentWave x l j).pressure n (angleShuffle z) *
      carrier
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).frequency n)
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).phase n)
        (angleShuffle z)).re
    rw [residualCarrier_character (parameters x l).background (assembly x l).carrierBlock j
      (source_frequency_ne Hc l) n z, hi]
    rfl

/-- The data phase is smooth on the strip. -/
private theorem native_phase_smooth {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    ContDiffOn ℝ ∞ ((data x l j).background.phase n)
      (UniformBlockBounds.nativeStrip associatedStrip).domain := by
  apply (UniformBlockBounds.nativeStrip associatedStrip).isOpen_domain.contDiffOn_iff.mpr
  intro z hz
  have hp := SelectedPrimaryCoherence.piece_domain_positive SelectedPrimary.standardRegion
    (show nativeToFull z ∈ (HarmonicWaveInteraction.productStrip
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
        SelectedPrimary.standardRegion)).domain from hz)
  exact data_phase_smoothAt Hc l j n hp.1 hp.2

include Hc hj Hs in
/-- Each velocity mode of the common wave is smooth. -/
private theorem wave_smooth (l : Label B N0) (S : SupportData x l j) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z ↦ vectorMode ((currentWave x l j).frequency n)
      ((currentWave x l j).phase n) ((currentWave x l j).amplitude n) (angleShuffle z) i)
      (HarmonicResidual.liftDomain associatedStrip.domain) := by
  have hf := HarmonicCalculus.contDiffOn_mode ((currentWave x l j).frequency n)
    (native_phase_smooth Hc l j n) (contDiffOn_pi.mp (common_smooth Hc j hj Hs l S n).1 i)
  exact hf.comp (angleShuffle (P := Parameter)).contDiff.contDiffOn (fun _ hz ↦ hz.1)

include Hc hj Hs in
/-- Each pressure mode of the common wave is smooth. -/
theorem pressure_smooth (l : Label B N0) (S : SupportData x l j) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z ↦ mode ((currentWave x l j).frequency n)
      ((currentWave x l j).phase n) ((currentWave x l j).pressure n) (angleShuffle z))
      (HarmonicResidual.liftDomain associatedStrip.domain) := by
  have hf := HarmonicCalculus.contDiffOn_mode ((currentWave x l j).frequency n)
    (native_phase_smooth Hc l j n) (common_smooth Hc j hj Hs l S n).2
  exact hf.comp (angleShuffle (P := Parameter)).contDiff.contDiffOn (fun _ hz ↦ hz.1)

/-- Support data of label `l` from the input support. -/
noncomputable def supportData (x : CycleState (Label B N0))
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Label B N0) (j : ℤ) :
    SupportData x l j where
  cells := SelectedParticularStageControls.carrierCells l
  cutoff_support := SelectedParticularStageControls.data_cutoff_support x l j
  cover n k _ hz hk :=
    SelectedParticularStageControls.data_control_alternative x hs hN l j n k hz hk

/-- The carrier phase is smooth on the associated strip. -/
private theorem source_phase_smooth {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((assembly x l).carrierBlock.phase n) associatedStrip.domain := by
  have hsection : ContDiff ℝ ∞ (fun z : Parameter × Plane ↦ angleShuffle (z, 0)) :=
    (angleShuffle (P := Parameter)).contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap : MapsTo (fun z : Parameter × Plane ↦ angleShuffle (z, 0))
      associatedStrip.domain (UniformBlockBounds.nativeStrip associatedStrip).domain :=
    fun _ hz ↦ hz
  have hh := (native_phase_smooth Hc l 1 n).comp hsection.contDiffOn hmap
  have he : (fun z ↦ (data x l 1).background.phase n (angleShuffle (z, 0))) =
      (assembly x l).carrierBlock.phase n := by
    funext z
    change (assembly x l).carrierBlock.phase n z +
      ((assembly x l).carrierBlock.angularFrequency n : ℝ) /
        (assembly x l).carrierBlock.frequency n * 0 = _
    simp
  change ContDiffOn ℝ ∞ (fun z ↦ (data x l 1).background.phase n (angleShuffle (z, 0)))
    associatedStrip.domain at hh
  rw [he] at hh
  exact hh

/-- Preserved carriers have nonzero angular frequency. -/
private theorem source_angular_ne {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (l : Label B N0) (n : ℕ) : (assembly x l).carrierBlock.angularFrequency n ≠ 0 := by
  change (x.coefficients.blocks l).angularFrequency n ≠ 0
  rw [← (Hc l).angular]
  exact PrimaryGeometryAssembly.angularMode_ne_zero SelectedPrimary.certificate
    SelectedPrimary.modulation
    (SelectedPrimary.choice B N0).prepared l.1 l.2

/-- The radial frame of the associated context is smooth. -/
private theorem associated_radial_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame (associatedContext (B := B)) n).radial
      associatedStrip.domain := by
  apply associatedStrip.isOpen_domain.contDiffOn_iff.mpr
  intro z hz
  have hR : 0 < z.1.1 := BaseContextAssembly.nativeStrip_radius
    SelectedPrimary.nominal SelectedPrimary.standardRegion hz
  have hp : ContDiffAt ℝ ∞ (associatedContext (B := B)).operators.radialProfile z := by
    change ContDiffAt ℝ ∞ (fun y : Parameter × Plane ↦
      ChartScales.radialExponent SelectedPrimary.h *
        y.1.1 ^ (ChartScales.radialExponent SelectedPrimary.h - 1)) z
    exact contDiffAt_const.mul (contDiffAt_fst.fst.rpow_const_of_ne hR.ne')
  exact contDiffAt_const.add ((contDiffAt_const.mul hp).smul contDiffAt_const)

/-- Velocity and pressure coefficients of the update block are smooth. -/
private theorem update_smooth {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ)
    (Hs : ∀ j ∈ modes N, LabelSumBounds.UniformWaveClass
      (CommonCoverClass.sourceStrip (SelectedParticularControl.angleStrip slowStrip))
      nativeEnvelope α (currentSource x j))
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j) (n : ℕ) :
    (∀ i, HarmonicResidual.SmoothCoefficients associatedStrip.domain
      ((currentUpdate x l N).velocity n i)) ∧
      HarmonicResidual.SmoothCoefficients associatedStrip.domain
        ((currentUpdate x l N).pressure n) := by
  have hj (j : ℤ) (h : j ∈ modes N) : j ≠ 0 := (mem_modes N j).mp h |>.1
  have hsection : ContDiff ℝ ∞ (fun z : Parameter × Plane ↦ angleShuffle (z, 0)) :=
    (angleShuffle (P := Parameter)).contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap : MapsTo (fun z : Parameter × Plane ↦ angleShuffle (z, 0))
      associatedStrip.domain (UniformBlockBounds.nativeStrip associatedStrip).domain :=
    fun _ hz ↦ hz
  constructor
  · intro i m
    change ContDiffOn ℝ ∞ ((∑ j ∈ modes N,
      ErrorHarmonics.conjugatePair j
        (fun z ↦ (currentWave x l j).amplitude n (angleShuffle (z, 0)) i)) m) _
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    convert! ContDiffOn.sum (fun j h ↦ LocalSignedRequest.smooth_conjugatePair
      ((contDiffOn_pi.mp (common_smooth Hc j (hj j h) (Hs j h) l (S j h) n).1 i).comp
        hsection.contDiffOn hmap) j m) using 1
    ext y
    simp only [Finset.sum_apply, Function.comp_def]
  · intro m
    change ContDiffOn ℝ ∞ ((∑ j ∈ modes N, ErrorHarmonics.conjugatePair j
      (fun z ↦ (currentWave x l j).pressure n (angleShuffle (z, 0)))) m) _
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    convert! ContDiffOn.sum (fun j h ↦ LocalSignedRequest.smooth_conjugatePair
      ((common_smooth Hc j (hj j h) (Hs j h) l (S j h) n).2.comp
        hsection.contDiffOn hmap) j m) using 1
    ext y
    simp only [Finset.sum_apply, Function.comp_def]

/-- Every harmonic of `modes N` has a source in the uniform wave class. -/
abbrev SourceClasses (x : CycleState (Label B N0)) (N : ℕ) (α : ℝ) : Prop :=
  ∀ j ∈ modes N, LabelSumBounds.UniformWaveClass
    (CommonCoverClass.sourceStrip (SelectedParticularControl.angleStrip slowStrip))
    nativeEnvelope α (currentSource x j)

include Hc hj Hs in
/-- The common residual on a section equals the good and Gaussian parts minus the source. -/
private theorem section_equation (l : Label B N0) (S : SupportData x l j) (n : ℕ)
    (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) (i : Fin 3) :
    (currentWave x l j).harmonicResidual (UniformBlockBounds.nativeStrip associatedStrip)
        (directions (B := B)) n (angleShuffle z) i +
      residualSource (assembly x l).context (assembly x l).state (assembly x l).carrierBlock
        (assembly x l).gaussianInput (assembly x l).aliasInput j n z.1 i *
          HarmonicFields.character j ((assembly x l).carrierBlock.frequency n *
            (assembly x l).carrierBlock.phase n z.1 +
              ((assembly x l).carrierBlock.angularFrequency n : ℝ) * z.2) =
      ((data x l j).globalGood (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n (angleShuffle (z.1, 0)) i +
        (data x l j).globalGaussian (directions (B := B)) n (angleShuffle (z.1, 0)) i) *
          HarmonicFields.character j ((assembly x l).carrierBlock.frequency n *
            (assembly x l).carrierBlock.phase n z.1 +
              ((assembly x l).carrierBlock.angularFrequency n : ℝ) * z.2) := by
  have hg := common_good_invariant x l j n
  have he := common_gaussian_invariant x l j n
  have hθ : (directions (B := B)).angular = (((0 : Parameter), 1), (0 : Plane)) := rfl
  rw [hθ] at hg he
  have hgs := invariant_angleShuffle hg z.1 z.2
  have hes := invariant_angleShuffle he z.1 z.2
  have hh := congrFun (common_cancellation Hc j hj Hs l S n (z := angleShuffle z) hz) i
  change (currentWave x l j).harmonicResidual (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n (angleShuffle z) i +
    residualSource (assembly x l).context (assembly x l).state (assembly x l).carrierBlock
      (assembly x l).gaussianInput (assembly x l).aliasInput j n z.1 i *
      carrier
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).frequency n)
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).phase n)
        (angleShuffle z) =
    ((data x l j).globalGood (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n (angleShuffle z) i +
      (data x l j).globalGaussian (directions (B := B)) n (angleShuffle z) i) *
      carrier
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).frequency n)
        ((residualCarrier (parameters x l).background (assembly x l).carrierBlock j).phase n)
        (angleShuffle z) at hh
  rw [residualCarrier_character (parameters x l).background (assembly x l).carrierBlock j
    (source_frequency_ne Hc l) n z, hgs, hes] at hh
  exact hh

end Harmonic

/-- Summing over harmonics, the linear field cancels the band-limited residual up to good and
Gaussian blocks. -/
private theorem cancellation_sum {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α)
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j)
    (hBand : (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
      (assembly x l).carrierBlock (assembly x l).gaussianInput
        (assembly x l).aliasInput).BandLimited N)
    (n : ℕ) (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) :
    (fun i ↦ ∑ j ∈ modes N, ((currentWave x l j).harmonicResidual
      (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B)) n
        (angleShuffle z) i).re) +
      (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
        (assembly x l).carrierBlock (assembly x l).gaussianInput
          (assembly x l).aliasInput).oscillation n z =
      (currentGood x l N).oscillation n z + (currentGaussian x l N).oscillation n z := by
  apply finite_cancellation (assembly x l).context (assembly x l).state (assembly x l).carrierBlock
    (assembly x l).gaussianInput (assembly x l).aliasInput N hBand
    (fun j n z ↦
      (currentWave x l j).harmonicResidual (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n (angleShuffle z))
    (fun j n z ↦ (data x l j).globalGood (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n (angleShuffle (z, 0)))
    (fun j n z ↦ (data x l j).globalGaussian (directions (B := B)) n (angleShuffle (z, 0))) n z
  intro j hj i
  exact section_equation Hc j ((mem_modes N j).mp hj).1 (Hs j hj) l (S j hj) n z hz i

/-- The linear field of the update block is the sum of its harmonic residuals. -/
private theorem context_linear_sum {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α)
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j)
    (n : ℕ) (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) :
    linearBlockField (assembly x l).context (assembly x l).carrierBlock (currentUpdate x l N) n z =
      fun i ↦ ∑ j ∈ modes N, ((currentWave x l j).harmonicResidual
        (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B)) n
          (angleShuffle z) i).re := by
  have hu := update_represents Hc l N
  have hv (j : ℤ) (hj : j ∈ modes N) (i : Fin 3) :=
    wave_smooth Hc j ((mem_modes N j).mp hj).1 (Hs j hj) l (S j hj) n i
  have hp (j : ℤ) (hj : j ∈ modes N) :=
    pressure_smooth Hc j ((mem_modes N j).mp hj).1 (Hs j hj) l (S j hj) n
  have hvs (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (currentUpdate x l N).oscillation n y i)
          (HarmonicResidual.liftDomain associatedStrip.domain) := by
    rw [hu.1]
    exact ContDiffOn.sum (fun j hj ↦ Complex.reCLM.contDiff.comp_contDiffOn (hv j hj i))
  have hps : ContDiffOn ℝ ∞ ((currentUpdate x l N).oscillatoryPressure n)
      (HarmonicResidual.liftDomain associatedStrip.domain) := by
    rw [hu.2]
    exact ContDiffOn.sum (fun j hj ↦ Complex.reCLM.contDiff.comp_contDiffOn (hp j hj))
  have hcarrier : LabelSumBounds.SameCarrier (assembly x l).carrierBlock (currentUpdate x l N) :=
    ⟨rfl, rfl, rfl⟩
  have hr : ContDiffOn ℝ ∞ (radialDirection (assembly x l).context n)
      (HarmonicResidual.liftDomain associatedStrip.domain) :=
    HarmonicResidual.liftDirection_smooth (associated_radial_smooth n)
  rw [linearBlockField_eq_real associatedStrip.isOpen_domain (assembly x l).context
    (assembly x l).carrierBlock (currentUpdate x l N) n hr
    (LiftedMeanResidual.axialDirection_smooth _ n _)
    (by simpa only [withCarrier_of_same hcarrier] using hvs)
    (by simpa only [withCarrier_of_same hcarrier] using hps) ⟨hz, trivial⟩,
    withCarrier_of_same hcarrier, hu.1, hu.2]
  have he := real_linearResidual_sum (Vθ := angularDirection) (modes N)
    (HarmonicResidual.liftDomain_open associatedStrip.isOpen_domain)
    ((assembly x l).context.operators.epsilon n)
    (fun y : (Parameter × Plane) × ℝ ↦ (assembly x l).context.operators.radius y.1)
    (timeDirection (assembly x l).context n) hr contDiffOn_const
    (show ContDiffOn ℝ ∞ (axialDirection (assembly x l).context n)
      (HarmonicResidual.liftDomain associatedStrip.domain) from
        LiftedMeanResidual.axialDirection_smooth _ n _)
    (contextRealBase (assembly x l).context n)
    (fun j y ↦ vectorMode ((currentWave x l j).frequency n) ((currentWave x l j).phase n)
      ((currentWave x l j).amplitude n) (angleShuffle y))
    (fun j y ↦ mode ((currentWave x l j).frequency n) ((currentWave x l j).phase n)
      ((currentWave x l j).pressure n) (angleShuffle y)) hv hp ⟨hz, trivial⟩
  rw [← complexBase_eq_realLift] at he
  rw [he]
  funext i
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun f ↦ (f i).re)
    ((parameters x l).native_context_residual associatedStrip (assembly x l).context
    (assembly x l).state (assembly x l).carrierBlock (assembly x l).gaussianInput
    (assembly x l).aliasInput j (associated_frame_match l) n z).symm

/-- Linear cancellation in associated coordinates from the support data. -/
private theorem context_linear_cancellation_of_support {x : CycleState (Label B N0)}
    (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α)
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j)
    (hBand : (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
      (assembly x l).carrierBlock (assembly x l).gaussianInput
        (assembly x l).aliasInput).BandLimited N)
    (n : ℕ) (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) :
    linearBlockField (assembly x l).context (assembly x l).carrierBlock (currentUpdate x l N) n z +
      (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
        (assembly x l).carrierBlock (assembly x l).gaussianInput
          (assembly x l).aliasInput).oscillation n z =
      (currentGood x l N).oscillation n z + (currentGaussian x l N).oscillation n z := by
  rw [context_linear_sum Hc N Hs l S n z hz]
  exact cancellation_sum Hc N Hs l S hBand n z hz

/-- Every mode of the update is divergence free. -/
private theorem full_divergence_zero {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α)
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j)
    (n : ℕ) (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) :
    cylindricalDivergence (fun y ↦ (assembly x l).context.operators.radius y.1)
      (radialDirection (assembly x l).context n) angularDirection
      (axialDirection (assembly x l).context n)
      (fun y i ↦ ((currentUpdate x l N).oscillation n y i : ℂ)) z = 0 := by
  rw [(update_represents Hc l N).1]
  apply real_divergence_sum_zero (modes N)
  · intro j hj i
    exact ((wave_smooth Hc j ((mem_modes N j).mp hj).1 (Hs j hj) l (S j hj) n i).contDiffAt
      ((HarmonicResidual.liftDomain_open associatedStrip.isOpen_domain).mem_nhds
        ⟨hz, trivial⟩)).differentiableAt (by simp)
  · intro j hj
    rw [(parameters x l).native_context_divergence associatedStrip (assembly x l).context
      (associated_frame_match l)]
    exact common_divergence_zero Hc j ((mem_modes N j).mp hj).1 (Hs j hj) l (S j hj) n hz

/-- The update block is mode-solenoidal. -/
private theorem modeSolenoidal_of_support {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α)
    (l : Label B N0) (S : ∀ j ∈ modes N, SupportData x l j) :
    HarmonicWaveInteraction.ModeSolenoidal associatedStrip (assembly x l).context
        (currentUpdate x l N) := by
  apply HarmonicWaveInteraction.modeSolenoidal_of_full (assembly x l).context (currentUpdate x l N)
  · exact source_phase_smooth Hc l
  · exact source_angular_ne Hc l
  · intro n
    exact (update_smooth Hc N Hs l S n).1
  · exact full_divergence_zero Hc N Hs l S

/-- Incoming support and source classes imply solenoidality of
the finite particular correction. -/
private theorem modeSolenoidal {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α) (l : Label B N0) :
    HarmonicWaveInteraction.ModeSolenoidal associatedStrip (assembly x l).context
        (currentUpdate x l N) :=
  modeSolenoidal_of_support Hc N Hs l (fun j _ ↦ supportData x hs hN l j)

/-- The current residual is cancelled by the finite common-cover
solve, with the computed retained and Gaussian terms on the right. -/
private theorem context_linear_cancellation {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α) (l : Label B N0)
    (hBand : (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
      (assembly x l).carrierBlock (assembly x l).gaussianInput
        (assembly x l).aliasInput).BandLimited N)
    (n : ℕ) (z : (Parameter × Plane) × ℝ) (hz : z.1 ∈ associatedStrip.domain) :
    linearBlockField (assembly x l).context (assembly x l).carrierBlock (currentUpdate x l N) n z +
      (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
        (assembly x l).carrierBlock (assembly x l).gaussianInput
          (assembly x l).aliasInput).oscillation n z =
      (currentGood x l N).oscillation n z + (currentGaussian x l N).oscillation n z :=
  context_linear_cancellation_of_support Hc N Hs l (fun j _ ↦ supportData x hs hN l j) hBand n z hz

/-- The update block on cycle points. -/
noncomputable def cycleUpdate (x : CycleState (Label B N0)) (l : Label B N0) (N : ℕ) :=
  StateReindex.block cycleAssoc (currentUpdate x l N)

/-- The cycle update block is mode-solenoidal. -/
theorem cycle_modeSolenoidal {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α) (l : Label B N0) :
    HarmonicWaveInteraction.ModeSolenoidal
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion)
      (SelectedPrimary.commonContext B) (cycleUpdate x l N) := by
  have hh := ModeSolenoidalReindex.modeSolenoidal_pull cycleAssoc (modeSolenoidal Hc hs hN N Hs l)
  simp only [assembly, associatedStrip, associatedContext, MeanBoundsReindex.strip_roundtrip,
    StateReindex.context_roundtrip] at hh ⊢
  exact hh

/-- The linear block field commutes with a linear isometric change of coordinates. -/
private theorem linearBlockField_pull {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : D ≃ₗᵢ[ℝ] E)
    (c : Context E) (a b : HarmonicBlock E) (n : ℕ) (z : D × ℝ) :
    linearBlockField (StateReindex.context e c) (StateReindex.block e a) (StateReindex.block e b)
        n z =
      linearBlockField c a b n (StateReindex.cylinder e z) := by
  have hcar :
      HarmonicWaveInteraction.withCarrier (StateReindex.block e a) (StateReindex.block e b) =
        StateReindex.block e (HarmonicWaveInteraction.withCarrier a b) := rfl
  have he :=
    StateReindex.linearResidual_field_pull (StateReindex.cylinder e) (c.operators.epsilon n)
      (fun y : E × ℝ ↦ c.operators.radius y.1) (radialDirection c n) angularDirection
      (axialDirection c n) (timeDirection c n) (complexBase c n)
      (LinearWaveResidual.realLift ((HarmonicWaveInteraction.withCarrier a b).oscillation n))
      (fun y ↦ ((HarmonicWaveInteraction.withCarrier a b).oscillatoryPressure n y : ℂ)) z
  have hθ : StateReindex.vector (StateReindex.cylinder e) (angularDirection (D := E)) =
      angularDirection (D := D) := by
    funext y
    change (e.symm 0, (1 : ℝ)) = (0, 1)
    rw [map_zero]
  have hr : radialDirection (StateReindex.context e c) n =
      StateReindex.vector (StateReindex.cylinder e) (radialDirection c n) :=
    StateReindex.radialDirection_pull e c n
  have hz : axialDirection (StateReindex.context e c) n =
      StateReindex.vector (StateReindex.cylinder e) (axialDirection c n) :=
    StateReindex.axialDirection_pull e c n
  have ht : timeDirection (StateReindex.context e c) n =
      StateReindex.vector (StateReindex.cylinder e) (timeDirection c n) :=
    StateReindex.timeDirection_pull e c n
  have hb : complexBase (StateReindex.context e c) n =
      fun y ↦ complexBase c n (StateReindex.cylinder e y) := rfl
  rw [hθ] at he
  unfold linearBlockField
  rw [hcar, StateReindex.block_oscillation, StateReindex.block_pressure,
    hr, hz, ht, hb]
  exact congrArg (fun f ↦ fun i ↦ (f i).re) he

/-- Linear cancellation on cycle points. -/
theorem cycle_context_linear_cancellation {x : CycleState (Label B N0)} (Hc : PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ) (Hs : SourceClasses x N α) (l : Label B N0)
    (hBand : (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).BandLimited N)
    (n : ℕ) (z : CyclePoint × ℝ)
    (hz : z.1 ∈
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
        SelectedPrimary.standardRegion).domain) :
    linearBlockField (SelectedPrimary.commonContext B) (x.coefficients.blocks l)
        (cycleUpdate x l N) n z +
      (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).oscillation n z =
      (StateReindex.block cycleAssoc (currentGood x l N)).oscillation n z +
        (StateReindex.block cycleAssoc (currentGaussian x l N)).oscillation n z := by
  have hBand' : (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
      (assembly x l).carrierBlock (assembly x l).gaussianInput
        (assembly x l).aliasInput).BandLimited N := by
    change (HarmonicResidual.residualBlock
      (StateReindex.context cycleAssoc.symm (SelectedPrimary.commonContext B))
      (StateReindex.state cycleAssoc.symm x.state)
      (StateReindex.block cycleAssoc.symm (x.coefficients.blocks l))
      (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.gaussian l))
      (StateReindex.blockCoefficients cycleAssoc.symm
        (x.coefficients.aliasCoefficients l))).BandLimited N
    rw [StateReindex.residualBlock_pull]
    exact StateReindex.block_bandLimited cycleAssoc.symm hBand
  have hz' : (StateReindex.cylinder cycleAssoc z).1 ∈ associatedStrip.domain := by
    change cycleAssoc.symm (cycleAssoc z.1) ∈
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
        SelectedPrimary.standardRegion).domain
    simpa only [cycleAssoc.symm_apply_apply] using hz
  have hh :=
    context_linear_cancellation Hc hs hN N Hs l hBand' n (StateReindex.cylinder cycleAssoc z) hz'
  have hlin := linearBlockField_pull cycleAssoc (assembly x l).context (assembly x l).carrierBlock
    (currentUpdate x l N) n z
  have hlin' : linearBlockField (SelectedPrimary.commonContext B) (x.coefficients.blocks l)
      (cycleUpdate x l N) n z =
        linearBlockField (assembly x l).context (assembly x l).carrierBlock (currentUpdate x l N) n
          (StateReindex.cylinder cycleAssoc z) := by cas
  have hres : (HarmonicResidual.residualBlock (assembly x l).context (assembly x l).state
      (assembly x l).carrierBlock (assembly x l).gaussianInput
        (assembly x l).aliasInput).oscillation n
        (StateReindex.cylinder cycleAssoc z) =
      (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).oscillation n z := by
    change (HarmonicResidual.residualBlock
      (StateReindex.context cycleAssoc.symm (SelectedPrimary.commonContext B))
      (StateReindex.state cycleAssoc.symm x.state)
      (StateReindex.block cycleAssoc.symm (x.coefficients.blocks l))
      (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.gaussian l))
      (StateReindex.blockCoefficients cycleAssoc.symm
        (x.coefficients.aliasCoefficients l))).oscillation n _ = _
    rw [StateReindex.residualBlock_pull, StateReindex.block_oscillation]
    simp only [StateReindex.oscillation, StateReindex.cylinder_apply,
      cycleAssoc.symm_apply_apply, Prod.eta]
  rw [hres] at hh
  rw [hlin', StateReindex.block_oscillation, StateReindex.block_oscillation]
  exact hh

end NavierStokes.SelectedParticularDynamics
