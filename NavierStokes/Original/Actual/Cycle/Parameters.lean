/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Initialization
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Original.Actual.Cycle.Geometry

/-!
# Cycle parameters on the initialized labels

Every correction cycle reuses the primary choice of the initialization: the same moving
strip, pressure gauge, common index, axial data and rank patch. The particular solver
indexes waves by `(sign, cell)` while the initialization and the signed solver use
`(cell, sign)`, so the stored coefficient family is transported along the swap
`swap : Index B N0 ≃ ParticularIndex B N0` (`reindexState`, `particularState`).
`parameters x` assembles the four-stage parameters of a state `x`, and
`fixedParameters B N0` is the state-independent version built from the canonical
particular parameters. When every stored block has the carrier of the initialized
tangent block, the two agree (`parameters_eq_fixed`), and the signed block keeps that
carrier (`fixedParameters_signed_carrier`).
-/

noncomputable section

namespace NavierStokes.SelectedCycleParameters

open Set Function CorrectionState CorrectionStep CorrectionInitialization
open scoped BigOperators

/-! ## Exact transport of the stored coefficient family -/

/-- Pull a coefficient family on labels `ι` back along `e : κ ≃ ι`: labels are mapped
by `e.symm`, and blocks, Gaussian and alias coefficients are read at `e l`. -/
noncomputable def reindexCoefficients {ι κ : Type} (e : κ ≃ ι)
    (v : CycleCoefficients ι) : CycleCoefficients κ where
  labels n := (v.labels n).map e.symm.toEmbedding
  blocks l := v.blocks (e l)
  gaussian l := v.gaussian (e l)
  aliasCoefficients l := v.aliasCoefficients (e l)
  residualBand := v.residualBand

/-- Pull a cycle state back along `e : κ ≃ ι`, keeping the state and the alias and
reindexing the coefficient family. -/
noncomputable def reindexState {ι κ : Type} (e : κ ≃ ι)
    (x : CycleState ι) : CycleState κ where
  state := x.state
  coefficients := reindexCoefficients e x.coefficients
  axisymmetricAlias := x.axisymmetricAlias

/-- Label membership is preserved by `reindexCoefficients`. -/
@[simp] private theorem reindexCoefficients_mem {ι κ : Type} (e : κ ≃ ι)
    (v : CycleCoefficients ι) (n : ℕ) (l : κ) :
    l ∈ (reindexCoefficients e v).labels n ↔ e l ∈ v.labels n := by
  classical
  simp [reindexCoefficients]

/-- The `state` field of `reindexState`. -/
@[simp] theorem reindexState_state {ι κ : Type} (e : κ ≃ ι)
    (x : CycleState ι) : (reindexState e x).state = x.state := rfl

/-- The `axis` field of `reindexState`. -/
@[simp] theorem reindexState_axis {ι κ : Type} (e : κ ≃ ι)
    (x : CycleState ι) : (reindexState e x).axisymmetricAlias = x.axisymmetricAlias := rfl

/-- The `band` field of `reindexState`. -/
@[simp] theorem reindexState_band {ι κ : Type} (e : κ ≃ ι)
    (x : CycleState ι) :
    (reindexState e x).coefficients.residualBand = x.coefficients.residualBand := rfl

/-! ## The two label orders describe the same primary choice -/

/-- Initialization labels `(cell, sign)`. -/
abbrev Index (B N0 : ℕ) := SelectedInitialization.Index B N0
/-- Particular-solver labels `(sign, cell)`. -/
abbrev ParticularIndex (B N0 : ℕ) := SelectedParticularStageControls.Label B N0

/-- The swap from initialization labels to particular-solver labels. -/
noncomputable def swap (B N0 : ℕ) : Index B N0 ≃ ParticularIndex B N0 :=
  Equiv.prodComm _ _

/-- `swap` swaps the two components of a label. -/
@[simp] theorem swap_apply {B N0 : ℕ} (l : Index B N0) : swap B N0 l = (l.2, l.1) := rfl

/-- The inverse of `swap` swaps the two components back. -/
@[simp] theorem swap_symm_apply {B N0 : ℕ} (l : ParticularIndex B N0) :
    (swap B N0).symm l = (l.2, l.1) := rfl

/-- A cycle state seen through the particular-solver label order. -/
noncomputable def particularState {B N0 : ℕ} (x : CycleState (Index B N0)) :
    CycleState (ParticularIndex B N0) := reindexState (swap B N0).symm x

/-- The `state` field of `particularState`. -/
@[simp] theorem particularState_state {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (particularState x).state = x.state := rfl

/-- Label membership is preserved by `particularState`. -/
theorem particularState_mem {B N0 : ℕ} (x : CycleState (Index B N0))
    (n : ℕ) (l : Index B N0) :
    swap B N0 l ∈ (particularState x).coefficients.labels n ↔ l ∈ x.coefficients.labels n := by
  simpa only [particularState, reindexState, Equiv.symm_apply_apply] using
    reindexCoefficients_mem (swap B N0).symm x.coefficients n (swap B N0 l)

/-! ## The four-stage parameter constructor -/

/-- The four-stage parameters of the cycle at state `x`: the initialized geometry and
axial data, the particular parameters read from `particularState x`, the signed
parameters of the initialization and the primary rank patch. -/
noncomputable def parameters {B N0 : ℕ} (x : CycleState (Index B N0)) :
    CycleParameters (Index B N0) :=
  CycleParameters.ofGeometry SelectedInitialization.geometry SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
    (fun l ↦ SelectedParticularStageControls.parameters (particularState x) (swap B N0 l))
    SelectedSignedStageControls.parameters SelectedPrimary.rankData

/-- The `gauge` field of `parameters`. -/
@[simp] theorem parameters_gauge {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).gauge = SelectedPrimary.commonGauge := rfl

/-- The `strip` field of `parameters`. -/
@[simp] theorem parameters_strip {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).strip = SelectedInitialMean.strip := rfl

/-- The `patch` field of `parameters`. -/
@[simp] theorem parameters_patch {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).patch = SelectedInitialization.patch := rfl

/-- The `coordinate` field of `parameters`. -/
@[simp] theorem parameters_coordinate {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).coordinate = 2 * SelectedPrimary.h := rfl

/-- The `timeExponent` field of `parameters`. -/
@[simp] theorem parameters_timeExponent {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).timeExponent = SelectedPrimary.h := rfl

/-- The `commonIndex` field of `parameters`. -/
@[simp] theorem parameters_commonIndex {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).commonIndex = CommonWindow.index SelectedPrimary.h := rfl

/-- The `axial` field of `parameters`. -/
@[simp] theorem parameters_axial {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).axial = SelectedInitialization.axial := rfl

/-- The `rank` field of `parameters`. -/
@[simp] theorem parameters_rank {B N0 : ℕ} (x : CycleState (Index B N0)) :
    (parameters x).rank = SelectedPrimary.rankData := rfl

/-- The `particular` field of `parameters`. -/
@[simp] theorem parameters_particular {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : Index B N0) :
    (parameters x).particular l =
      SelectedParticularStageControls.parameters (particularState x) (swap B N0 l) := rfl

/-- The `signed` field of `parameters`. -/
@[simp] theorem parameters_signed {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : Index B N0) :
    (parameters x).signed l = SelectedSignedStageControls.parameters l := rfl

/-- The band floor `N` of the selected primary choice, independent of the correction
state. -/
noncomputable def bandFloor (B N0 : ℕ) : ℕ := (SelectedPrimary.choice B N0).prepared.N

/-- The dyadic band of the cell underlying label `l`. -/
noncomputable def sourceBand {B N0 : ℕ} (l : Index B N0) : ℕ := BaseChartJets.cellBand l.1

/-- For an active label, the common index at stage `n` is at most the native index of
its source band, since the source band is among the common levels of `n`. -/
theorem activeLabel_index {B N0 : ℕ} (n : ℕ) (l : Index B N0)
    (hl : l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n) :
    CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (sourceBand l) := by
  classical
  apply CommonWindow.index_le
  have hm := (SelectedPrimary.mem_activeLabels SelectedPrimary.standardRegion n l.1 l.2).mp hl
  obtain ⟨m, hm, hg⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hg
  have he : m = sourceBand l := congrArg Prod.fst hk
  simpa only [he] using hm

/-! ## The signed update uses the initialized primary carrier -/

/-- The exact signed block keeps the frequency of its base block. -/
private theorem signed_frequency (p : PeriodizedSignedParameters CyclePoint TorusInverse.Frequency)
    (s : WeightedClasses.StripData CyclePoint)
    (request : ℕ → CyclePoint × ℝ → Vec2) :
    (p.exactBlock s request).frequency = p.base.frequency := rfl

/-- The exact signed block reads the phase of its base block on the plane `θ = 0`. -/
private theorem signed_phase (p : PeriodizedSignedParameters CyclePoint TorusInverse.Frequency)
    (s : WeightedClasses.StripData CyclePoint)
    (request : ℕ → CyclePoint × ℝ → Vec2) :
    (p.exactBlock s request).phase = fun n z ↦ p.base.phase n (z, 0) := rfl

/-- The exact signed block keeps the angular frequency of its parameters. -/
private theorem signed_angular (p : PeriodizedSignedParameters CyclePoint TorusInverse.Frequency)
    (s : WeightedClasses.StripData CyclePoint)
    (request : ℕ → CyclePoint × ℝ → Vec2) :
    (p.exactBlock s request).angularFrequency = p.angularFrequency := rfl

/-- The harmonic block of a primary piece keeps the piece frequency. -/
private theorem primaryPiece_frequency (p : PrimaryPiece (CyclePoint × ℝ))
    (phase : ℕ → CyclePoint → ℝ) (angular : ℕ → ℤ) :
    (p.harmonicBlock phase angular).frequency = p.coefficients.frequency := rfl

/-- The harmonic block of a primary piece has the prescribed phase. -/
private theorem primaryPiece_phase (p : PrimaryPiece (CyclePoint × ℝ))
    (phase : ℕ → CyclePoint → ℝ) (angular : ℕ → ℤ) :
    (p.harmonicBlock phase angular).phase = phase := rfl

/-- The harmonic block of a primary piece has the prescribed angular modes. -/
private theorem primaryPiece_angular (p : PrimaryPiece (CyclePoint × ℝ))
    (phase : ℕ → CyclePoint → ℝ) (angular : ℕ → ℤ) :
    (p.harmonicBlock phase angular).angularFrequency = angular := rfl

/-- The signed block of label `l` has the carrier of the initialized tangent block: it has
the frequencies, phases and angular modes of the initialized primary block. The component
lemmas above keep the kernel from unfolding both blocks. -/
private theorem signed_tangent_carrier {B N0 : ℕ} (l : Index B N0)
    (s : WeightedClasses.StripData CyclePoint)
    (request : ℕ → CyclePoint × ℝ → Vec2) :
    LabelSumBounds.SameCarrier (SelectedInitialization.tangentBlock l)
      ((SelectedSignedStageControls.parameters l).exactBlock s request) := by
  have hs : LabelSumBounds.SameCarrier (SelectedInitialization.primaryBlock l)
      ((SelectedSignedStageControls.parameters l).exactBlock s request) :=
    ⟨(signed_frequency (SelectedSignedStageControls.parameters l) s request).trans
      (primaryPiece_frequency (SelectedInitialization.primaryPiece l)
        (SelectedInitialMean.phase l) (SelectedInitialMean.angularMode l)).symm,
    (signed_phase (SelectedSignedStageControls.parameters l) s request).trans
      (primaryPiece_phase (SelectedInitialization.primaryPiece l)
        (SelectedInitialMean.phase l) (SelectedInitialMean.angularMode l)).symm,
    (signed_angular (SelectedSignedStageControls.parameters l) s request).trans
      (primaryPiece_angular (SelectedInitialization.primaryPiece l)
        (SelectedInitialMean.phase l) (SelectedInitialMean.angularMode l)).symm⟩
  have hp := SelectedInitialization.primary_tangent_carrier l
  exact ⟨hs.frequency.trans hp.frequency.symm, hs.phase.trans hp.phase.symm,
    hs.angular.trans hp.angular.symm⟩

/-! ## The same fixed primitives at every valid state -/

/-- The state-independent cycle parameters, with the canonical particular parameters
in place of those read from the state. -/
noncomputable def fixedParameters (B N0 : ℕ) : CycleParameters (Index B N0) :=
  CycleParameters.ofGeometry SelectedInitialization.geometry SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
    (fun l ↦ SelectedParticularStageControls.canonicalParameters (swap B N0 l))
    SelectedSignedStageControls.parameters SelectedPrimary.rankData

/-- The `particular` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_particular (B N0 : ℕ) (l : Index B N0) :
    (fixedParameters B N0).particular l =
      SelectedParticularStageControls.canonicalParameters (l.2, l.1) := rfl

/-- The `signed` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_signed (B N0 : ℕ) (l : Index B N0) :
    (fixedParameters B N0).signed l = SelectedSignedStageControls.parameters l := rfl

/-- The `strip` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_strip (B N0 : ℕ) :
    (fixedParameters B N0).strip = SelectedInitialization.geometry.strip := rfl

/-- The `gauge` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_gauge (B N0 : ℕ) :
    (fixedParameters B N0).gauge = SelectedInitialization.geometry.gauge := rfl

/-- The `patch` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_patch (B N0 : ℕ) :
    (fixedParameters B N0).patch = SelectedInitialization.geometry.patch := rfl

/-- The `coordinate` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_coordinate (B N0 : ℕ) :
    (fixedParameters B N0).coordinate = SelectedInitialization.geometry.coord := rfl

/-- The `timeExponent` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_timeExponent (B N0 : ℕ) :
    (fixedParameters B N0).timeExponent = SelectedPrimary.h := rfl

/-- The `commonIndex` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_commonIndex (B N0 : ℕ) :
    (fixedParameters B N0).commonIndex = CommonWindow.index SelectedPrimary.h := rfl

/-- The `axial` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_axial (B N0 : ℕ) :
    (fixedParameters B N0).axial = SelectedInitialization.axial := rfl

/-- The `rank` field of `fixedParameters`. -/
@[simp] theorem fixedParameters_rank (B N0 : ℕ) :
    (fixedParameters B N0).rank = SelectedPrimary.rankData := rfl

/-- A stored block with the tangent carrier has frequency `ChartScales.carrier h n` at
stage `n`. -/
theorem current_frequency {B N0 : ℕ} (x : CycleState (Index B N0)) (l : Index B N0)
    (H : LabelSumBounds.SameCarrier (x.coefficients.blocks l)
      (SelectedInitialization.tangentBlock l)) (n : ℕ) :
    (x.coefficients.blocks l).frequency n = ChartScales.carrier SelectedPrimary.h n := by
  calc
    _ = (SelectedInitialization.tangentBlock l).frequency n := congrFun H.frequency.symm n
    _ = (SelectedInitialization.primaryBlock l).frequency n :=
      congrFun (SelectedInitialization.primary_tangent_carrier l).frequency n
    _ = (SelectedInitialization.primaryPiece l).coefficients.frequency n :=
      congrFun (primaryPiece_frequency (SelectedInitialization.primaryPiece l)
        (SelectedInitialMean.phase l) (SelectedInitialMean.angularMode l)) n
    _ = _ := rfl

/-- If every stored block has the tangent carrier, the state parameters equal
`fixedParameters`: the particular parameters of each label are the canonical ones. -/
private theorem parameters_eq_fixed {B N0 : ℕ} (x : CycleState (Index B N0))
    (H : ∀ l, LabelSumBounds.SameCarrier (x.coefficients.blocks l)
      (SelectedInitialization.tangentBlock l)) :
    parameters x = fixedParameters B N0 := by
  have hp : (parameters x).particular = (fixedParameters B N0).particular :=
    funext fun l ↦ SelectedParticularStageControls.parameters_eq_canonical (particularState x)
      (swap B N0 l) (current_frequency x l (H l))
  exact congrArg (fun part : Index B N0 → ParticularParameters CycleSlow ↦
    CycleParameters.ofGeometry SelectedInitialization.geometry SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
      part SelectedSignedStageControls.parameters SelectedPrimary.rankData) hp

/-- Under the analytic cycle invariant, the state parameters equal `fixedParameters`. -/
theorem invariant_parameters_eq_fixed {B N0 : ℕ} {x : CycleState (Index B N0)}
    {P : Index B N0 → ℕ → CyclePoint → ℝ}
    {labelCarrier : Index B N0 → ℕ → Set CyclePoint} {sigma : ℝ}
    (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock P labelCarrier sigma x) :
    parameters x = fixedParameters B N0 := parameters_eq_fixed x H.carrier

/-- The signed block produced by `fixedParameters` has the carrier of the stored block,
whenever the stored block has the tangent carrier. -/
theorem fixedParameters_signed_carrier {B N0 : ℕ} (x : CycleState (Index B N0))
    (c : Context CyclePoint) (l : Index B N0)
    (H : LabelSumBounds.SameCarrier (x.coefficients.blocks l)
      (SelectedInitialization.tangentBlock l)) :
    LabelSumBounds.SameCarrier (x.coefficients.blocks l)
      ((fixedParameters B N0).signedBlock x.coefficients c x.state l) := by
  have hs := signed_tangent_carrier l (fixedParameters B N0).strip
    ((fixedParameters B N0).signedRequest x.coefficients c x.state)
  exact ⟨hs.frequency.trans H.frequency, hs.phase.trans H.phase, hs.angular.trans H.angular⟩

/-- Under the analytic cycle invariant, each signed block produced by
`fixedParameters` has the carrier of the stored block. -/
theorem invariant_fixedParameters_signed_carrier {B N0 : ℕ} {x : CycleState (Index B N0)}
    {P : Index B N0 → ℕ → CyclePoint → ℝ}
    {labelCarrier : Index B N0 → ℕ → Set CyclePoint} {sigma : ℝ}
    (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock P labelCarrier sigma x) (l : Index B N0) :
    LabelSumBounds.SameCarrier (x.coefficients.blocks l)
      ((fixedParameters B N0).signedBlock x.coefficients (SelectedPrimary.commonContext B) x.state
        l) :=
  fixedParameters_signed_carrier x _ l (H.carrier l)

/-! ## Harmonic fields off their carrier -/

/-- A harmonic field with no zero mode vanishes at `x` when its nonzero real
coefficients do. -/
theorem field_zero_of_support {U K : Set LocalSignedRequest.Point}
    (a : HarmonicFields.Coefficients LocalSignedRequest.Point)
    (hs : HarmonicSourceSupport.NonzeroSupportedOn U K (HarmonicResidual.realCoefficients a))
    (hzero : a 0 = 0) (frequency : ℝ) (phase : LocalSignedRequest.Point → ℝ) (angular : ℤ)
    {x : LocalSignedRequest.Point} (hx : x ∈ U) (hn : x ∉ K) (theta : ℝ) :
    (HarmonicFields.field a frequency phase angular (x, theta)).re = 0 := by
  have hc (j : ℤ) : HarmonicResidual.realCoefficients a j x = 0 := by
    by_cases hj : j = 0
    · subst j
      simp [HarmonicResidual.realCoefficients_apply, hzero]
    · exact hs j hj x hx hn
  have he : HarmonicFields.field (HarmonicResidual.realCoefficients a)
      frequency phase angular (x, theta) = 0 := by
    rw [HarmonicFields.field_expansion]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hc, zero_mul, zero_mul]
  rw [HarmonicResidual.field_realCoefficients] at he
  exact Complex.ofReal_eq_zero.mp he

end NavierStokes.SelectedCycleParameters
