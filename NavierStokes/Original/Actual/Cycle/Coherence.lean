/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Mean.PhysicalData
import NavierStokes.Original.Actual.Cycle.Parameters
import NavierStokes.Original.Iteration.Correction.Analytic
import NavierStokes.Original.Actual.Carrier.ReferenceRebase
import NavierStokes.Original.Actual.Initial.CoreSupport
import NavierStokes.Original.Actual.Waves.ParticularRegularity
import NavierStokes.Original.Actual.Signed.Coherence
import NavierStokes.Original.Actual.Signed.Native.Gaussian.Coherence
import NavierStokes.Original.Actual.Particular.Coherence.Basic

/-!
# Chart coherence of the correction recurrence

Two dyadic bands `n, m` with `index n + k = index m` see the same physical field through the
band chart `bandChartEquiv h n m k`. A cycle state is `Coherent` when its state, its stored
blocks with their Gaussian and alias inputs, and its axisymmetric alias all transform correctly
between every such pair of charts, and its label set is the initializer's. The particular and
signed wave insertions satisfy the band transport law, so the mean, pressure and alias
operations built from them do too. Labels outside the current set contribute nothing, by their
support and zero modes.

## Main definitions

* `StateCoherent`, `BlocksCoherent`, `AxisCoherent`: band coherence of the state, the stored
  blocks and the axisymmetric alias.
* `Coherent`: the geometric induction invariant of the cycle.

## Main results

* `initial`: the initialized state is coherent.
* `waves`: the wave insertions satisfy the band transport law.
* `step`: one correction cycle preserves coherence.
* `label_waves_of_support`: labels outside the current set contribute nothing.
* `mean_input_of_transport`: the input of the physical mean atlas.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the agreement of the constructions between charts, through (8.4), (8.23) and
  Lemma 6.2.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)
open NavierStokes.SelectedInitialCoherence (overlap)

noncomputable section

namespace NavierStokes.SelectedCycleCoherence

open Set Function Filter CorrectionState CorrectionStep
open PhysicalResidualNaturality GaugeStateCoherence
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open scoped ContDiff Topology BigOperators

/-- The initial mean geometry. -/
abbrev geometry := SelectedMeanPhysicalData.initialGeometry

/-- The state transforms between every pair of band charts, on the intersection of the
two normalized slow charts; the radial and torus fibers are unrestricted. -/
def StateCoherent (u : State Point) : Prop :=
  ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
    StateOn (PhysicalMeanDomain.slowDomain (overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m

/-- Each stored block, with the Gaussian and alias inputs used by the next particular
solve, transforms between every pair of band charts. -/
def BlocksCoherent {ι : Type} (v : CycleCoefficients ι) : Prop :=
  ∀ l n m k, CommonWindow.index h n + k = CommonWindow.index h m →
    BlockFieldsOn (PhysicalMeanDomain.slowDomain (overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m)
      (v.blocks l) (v.blocks l) (v.gaussian l) (v.aliasCoefficients l)
      (v.gaussian l) (v.aliasCoefficients l) n m

/-- The axisymmetric alias transforms between every pair of band charts. -/
def AxisCoherent (a : AxisymmetricAlias) : Prop :=
  ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
    CycleStateCoherence.AxisBand geometry (overlap n m) n m k a

/-- The geometric induction invariant of the cycle, separate from the quantitative
residual estimates. -/
structure Coherent {B N0 : ℕ} (x : CycleState (Index B N0)) : Prop where
  /-- The state is coherent. -/
  state : StateCoherent x.state
  /-- The stored blocks are coherent. -/
  blocks : BlocksCoherent x.coefficients
  /-- The alias is coherent. -/
  axis : AxisCoherent x.axisymmetricAlias
  /-- The label set is the initializer's active label set. -/
  labels : x.coefficients.labels = activeLabels standardRegion B N0

/-- The fixed cycle parameters realize the initial mean geometry. -/
private theorem realizes (B N0 : ℕ) :
    CycleStateCoherence.Realizes geometry (SelectedCycleParameters.fixedParameters B N0)
      (commonContext B) :=
  SelectedMeanPhysicalData.initial_realizes B _ _

/-- The common context transforms between band charts. -/
theorem context (B n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    CycleStateCoherence.ContextBand geometry (overlap n m) n m k (commonContext B) :=
  SelectedInitialCoherence.context_band B
    (fun s hs ↦ standardRegion.time_pos s (And.left hs)) n m k hi

/-- The initialized cycle state is coherent. -/
theorem initial (B N0 : ℕ) : Coherent (SelectedInitialization.initialCycleState B N0) where
  state := SelectedInitialization.initial_on_overlap B N0
  blocks l n m k hi := SelectedInitialCoherence.blockFields_band l
    (PhysicalMeanDomain.slowDomain (overlap n m)) n m k hi
  axis n m k hi x hx i := by
    have H := (SelectedInitialization.initial_on_overlap B N0 n m k hi).aliasError x hx 0 i
    rwa [(SelectedInitialization.initialState_error_components B N0).2.2] at H
  labels := rfl

/-- A coherent cycle state gives the state comparison used by the reference rebase. -/
theorem Coherent.reference_state {B N0 : ℕ} {x : CycleState (Index B N0)} (H : Coherent x)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    SelectedReferenceRebase.StateComparison (SelectedCycleParameters.particularState x)
      (overlap n m) n m k := H.state n m k hi

/-- A coherent cycle state gives the block comparison used by the reference rebase, in
particular label order. -/
theorem Coherent.reference_block {B N0 : ℕ} {x : CycleState (Index B N0)} (H : Coherent x)
    (l : SelectedParticularStageControls.Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    SelectedReferenceRebase.BlockComparison (SelectedCycleParameters.particularState x) l
      (overlap n m) n m k :=
  H.blocks ((SelectedCycleParameters.swap B N0).symm l) n m k hi

/-! ## Omitted labels vanish by their primitive support and zero modes -/

/-- Off its carrier, a supported block with no zero modes has zero oscillation and
pressure, and so has its Gaussian block. -/
private theorem wave_fields_zero_of_support {U : Set Point} {K : ℕ → Set Point}
    (b g : HarmonicBlock Point)
    (hs : HarmonicSourceSupport.InputSupportOn U K b g.velocity 0)
    (hv : HarmonicWaveInteraction.ZeroMode b)
    (hp : ∀ n, b.pressure n 0 = 0)
    (hg : HarmonicWaveInteraction.ZeroMode g)
    (n : ℕ) {x : Point} (hx : x ∈ U) (hn : x ∉ K n) (theta : ℝ) :
    b.oscillation n (x, theta) = 0 ∧ b.oscillatoryPressure n (x, theta) = 0 ∧
      g.oscillation n (x, theta) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    exact SelectedCycleParameters.field_zero_of_support (b.velocity n i) (hs.velocity n i) (hv n i)
      (b.frequency n) (b.phase n) (b.angularFrequency n) hx hn theta
  · exact SelectedCycleParameters.field_zero_of_support (b.pressure n) (hs.pressure n) (hp n)
      (b.frequency n) (b.phase n) (b.angularFrequency n) hx hn theta
  · funext i
    exact SelectedCycleParameters.field_zero_of_support (g.velocity n i) (hs.gaussian n i) (hg n i)
      (g.frequency n) (g.phase n) (g.angularFrequency n) hx hn theta

/-- Supported blocks whose carriers are covered by the label set satisfy the label-wise
transport law once each label does: omitted labels vanish on both charts. -/
private theorem label_waves_of_support {ι : Type}
    (labels : ℕ → Finset ι) (b g : ι → HarmonicBlock Point) (S : ι → ℕ → Set Point)
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (S l) (b l) (g l).velocity 0)
    (hv : ∀ l, HarmonicWaveInteraction.ZeroMode (b l))
    (hp : ∀ l n, (b l).pressure n 0 = 0)
    (hg : ∀ l, HarmonicWaveInteraction.ZeroMode (g l))
    (hcover : ∀ l n x, x ∈ SelectedInitialization.geometry.domain → x ∈ S l n → l ∈ labels n)
    (n m k : ℕ)
    (HW : ∀ l, CycleStateCoherence.WaveOn (PhysicalMeanDomain.slowDomain (overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m)
      (b l).oscillation (b l).oscillatoryPressure (g l).oscillation
      (b l).oscillation (b l).oscillatoryPressure (g l).oscillation n m) :
    CycleStateCoherence.LabelWavesOn (PhysicalMeanDomain.slowDomain (overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m)
      labels b g n m := by
  refine ⟨HW, ?_, ?_⟩
  · intro l hl x hx theta
    have hxU : x ∈ SelectedInitialization.geometry.domain := hx.1
    exact wave_fields_zero_of_support (b l) (g l) (hs l) (hv l) (hp l) (hg l) n hxU
      (fun h ↦ hl (hcover l n x hxU h)) theta
  · intro l hl x hx theta
    have hxU : bandChartEquiv h n m k x ∈ SelectedInitialization.geometry.domain := hx.2
    exact wave_fields_zero_of_support (b l) (g l) (hs l) (hv l) (hp l) (hg l) m hxU
      (fun h ↦ hl (hcover l m _ hxU h)) theta

/-! ## The particular source on every fast-variable fiber -/

/-- The residual source of the stored block of label `l`, read in associated
coordinates. -/
noncomputable def particularSource {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : SelectedParticularStageControls.Label B N0) (j : ℤ) (n : ℕ) :
    PhysicalParticularWave.Parameter × Plane → HarmonicCalculus.ComplexVector :=
  ParticularWaveAssembly.residualSource (commonContext B) x.state
    (x.coefficients.blocks (l.2,l.1)) (x.coefficients.gaussian (l.2,l.1))
    (x.coefficients.aliasCoefficients (l.2,l.1)) j n ∘ cycleAssoc.symm

/-- A point of the refined carrier makes the label ordered at stage `n`. -/
theorem core_ordered {B N0 : ℕ} (l : Index B N0) (n : ℕ) {z : Point}
    (hz : z ∈ SelectedInitialization.geometry.domain)
    (hc : z ∈ SelectedCoreSupport.refinedCarrier l n) :
    SelectedWaveRegularityData.Ordered l n := by
  have hT := standardRegion.time_pos z.2.1 hz
  have hq := ((SelectedCoreSupport.mem_refinedCarrier_iff l n hT).mp hc).2.2
  change SimilarityHomogeneity.chartQ h (nativeSlow l.1 (toAbsolute n z)) ∈ _ at hq
  rw [nativeSlow_toAbsolute_eq_slowChange] at hq
  exact SelectedWaveRegularityData.ordered_of_native_band l n
    (p := BaseContextAssembly.slowCoordinates z) hT hz.2 hq

/-- Points of the refined carrier have positive radius. -/
theorem core_radius_pos {B N0 : ℕ} (l : Index B N0) (n : ℕ) {z : Point}
    (hz : z ∈ SelectedInitialization.geometry.domain)
    (hc : z ∈ SelectedCoreSupport.refinedCarrier l n) : 0 < z.1 := by
  have hT := standardRegion.time_pos z.2.1 hz
  have hr := ((SelectedCoreSupport.mem_refinedCarrier_iff l n hT).mp hc).2.1.1
  have hlen := VariableGaugeMean.qLength_pos standardRegion.coord_pos standardRegion.coord_lt_one hT
  have hratio := (PrimaryTargetBounds.leftRadius_pos nominal).trans_le hr
  exact (div_pos_iff_of_pos_right hlen).mp hratio

/-- The point of the particular wave space over `z`, at zero angle. -/
noncomputable def particularPoint (z : Point) : PhysicalParticularWave.WaveSpace :=
  ParticularWaveAssembly.angleShuffle (cycleAssoc z, 0)

/-- `particularPoint` intertwines the band charts. -/
private theorem particularPoint_chart (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (z : Point) :
    SelectedParticularCoherence.bandMap n m (particularPoint z) =
      particularPoint (bandChartEquiv h n m k z) := by
  rw [SelectedParticularCoherence.bandMap_apply n m k hi]
  have he := congrArg cycleAssoc
    (SelectedReferenceRebase.associatedChart_stateChart n m k (cycleAssoc z))
  simp only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply] at he
  exact congrArg (fun y : PhysicalResidualNaturality.Associated ↦
    ParticularWaveAssembly.angleShuffle (y,0)) he

/-! ## Propagation through one cycle -/

section Step

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
  {S : Index B N0 → ℕ → Set Point}
  (H : CycleAnalyticInvariant SelectedInitialization.geometry (commonContext B)
    SelectedInitialization.tangentBlock SelectedInitialization.envelope S σ x)
  (W : CorrectionAnalyticStep.WaveData SelectedInitialization.geometry
    (SelectedCycleParameters.fixedParameters B N0) x.coefficients (commonContext B) x.state
    SelectedInitialization.envelope S σ ChartScales.kappa)

include H in
/-- A nonzero particular source lies over the carrier of the stored block. -/
private theorem source_support (hS : ∀ l n, IsClosed (S l n))
    (l : SelectedParticularStageControls.Label B N0) (j : ℤ) (n : ℕ)
    {p : PhysicalParticularWave.Parameter} (hp : p.2 ∈ standardRegion.carrier)
    {Y : Plane} (hne : particularSource x l j n (p, Y) ≠ 0) :
    cycleAssoc.symm (p,Y) ∈ S (l.2,l.1) n := by
  by_contra hn
  exact hne (HarmonicSourceSupport.residualSource_zero_germ_on (commonContext B) x.state
    (x.coefficients.blocks (l.2,l.1)) (x.coefficients.gaussian (l.2,l.1))
    (x.coefficients.aliasCoefficients (l.2,l.1)) SelectedInitialization.geometry.domain_open
    (hS (l.2,l.1)) (H.inputSupport (l.2,l.1)) j n hp hn).self_of_nhds

include H in
/-- The residual source is smooth on the whole domain when carriers are closed and lie at
positive radius. -/
theorem source_smooth (hS : ∀ l n, IsClosed (S l n))
    (hpos : ∀ l n z, z ∈ SelectedInitialization.geometry.domain → z ∈ S l n → 0 < z.1)
    (l : Index B N0) (j : ℤ) (n : ℕ) :
    ContDiffOn ℝ ∞ (ParticularWaveAssembly.residualSource (commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l)
      (x.coefficients.aliasCoefficients l) j n) SelectedInitialization.geometry.domain := by
  apply SelectedInitialization.geometry.domain_open.contDiffOn_iff.mpr
  intro z hz
  by_cases hr : 0 < z.1
  · have hs : ContDiffOn ℝ ∞ (ParticularWaveAssembly.residualSource (commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l) j n)
        (LocalRankDefect.positiveDomain standardRegion.carrier) := by
        let U := LocalRankDefect.positiveDomain standardRegion.carrier
        have hu : U ⊆ SelectedInitialization.geometry.domain := fun _ hz ↦ hz.2
        have hf : (HarmonicResidual.contextFrame (commonContext B) n).Regular U :=
          HarmonicResidual.contextFrame_regular (commonContext B) n contDiffOn_fst
            (fun z hz ↦ hz.1.ne') H.primitives.operators.regular.radialProfile
        have hb (i : Fin 3) : ContDiffOn ℝ ∞
            (fun z ↦ HarmonicResidual.contextBase (commonContext B) n z i) U := by
          fin_cases i
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (H.primitives.base.smooth.radial n)
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (H.primitives.base.smooth.angular n)
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (H.primitives.base.smooth.axial n)
        have hm (i : Fin 3) : ContDiffOn ℝ ∞
            (fun z ↦ HarmonicResidual.stateMean x.state n z i) U := by
          fin_cases i
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((H.primitives.mean.radial.smooth n).mono hu)
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((H.primitives.mean.angular.smooth n).mono hu)
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((H.primitives.mean.axial.smooth n).mono hu)
        have hp : ContDiffOn ℝ ∞ ((x.coefficients.blocks l).phase n) U := by
          rw [← (H.carrier l).phase]
          exact (SelectedPrimaryCoherence.chart_phase_smooth l.2 l.1 n).comp
            (HarmonicWaveInteraction.inclusion (D := Point)).contDiff.contDiffOn
            (fun z hz ↦ ⟨hz.1, standardRegion.time_pos z.2.1 hz.2⟩)
        have hd : (HarmonicResidual.ofBlock (x.coefficients.blocks l)
            (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l) n).Regular U :=
          ⟨hp, fun i ↦ (show HarmonicResidual.SmoothCoefficients U
            ((x.coefficients.blocks l).velocity n i) from fun k ↦
              (H.coefficientSmooth l n i k).mono hu).realCoefficients,
            (show HarmonicResidual.SmoothCoefficients U
            ((x.coefficients.blocks l).pressure n) from fun k ↦
              (H.pressureCoefficientSmooth l n k).mono hu).realCoefficients⟩
        have hg (i : Fin 3) : HarmonicResidual.SmoothCoefficients U
            (x.coefficients.gaussian l n i) := fun k ↦
              (H.gaussianCoefficientSmooth l n i k).mono hu
        have ha (i : Fin 3) : HarmonicResidual.SmoothCoefficients U
            (x.coefficients.aliasCoefficients l n i) := by
          rw [H.aliasCoefficients l]
          exact HarmonicResidual.smoothCoefficients_zero U
        exact contDiffOn_pi.mpr (fun i ↦ HarmonicResidual.LabelData.waveResidualCoefficients_smooth
          (LocalRankDefect.positiveDomain_open standardRegion.isOpen) hf _ _ hb hm _ hd hg ha i j)
    exact hs.contDiffAt
      ((LocalRankDefect.positiveDomain_open standardRegion.isOpen).mem_nhds ⟨hr,hz⟩)
  · apply contDiffAt_const.congr_of_eventuallyEq
    exact HarmonicSourceSupport.residualSource_zero_germ_on (commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
      SelectedInitialization.geometry.domain_open (hS l) (H.inputSupport l) j n hz
      (fun hc ↦ hr (hpos l n z hz hc))

include H in
/-- The source inputs of the particular solver, derived from the cycle invariant: the
source is continuous on each fast-variable fiber, lies over the refined carrier, and is
nonzero only on ordered labels. -/
theorem particular_source_inputs (hS : ∀ l n, IsClosed (S l n))
    (hcore : ∀ l n, S l n ⊆ SelectedCoreSupport.refinedCarrier l n)
    (l : SelectedParticularStageControls.Label B N0) :
    SelectedParticularCoherence.SourceInputs (SelectedCycleParameters.particularState x) l := by
  have hpos (a : Index B N0) (n : ℕ) (z : Point)
      (hz : z ∈ SelectedInitialization.geometry.domain) (hs : z ∈ S a n) : 0 < z.1 :=
    core_radius_pos a n hz (hcore a n hs)
  have he (j : ℤ) (n : ℕ) :
      SelectedParticularCoherence.source (SelectedCycleParameters.particularState x) l j n =
        particularSource x l j n :=
    funext fun z ↦ SelectedReferenceRebase.assembly_source
      (SelectedCycleParameters.particularState x) l j n z
  constructor
  · intro j n p hp
    have hsmooth : ContDiffOn ℝ ∞ (particularSource x l j n) {z | z.1.2 ∈ standardRegion.carrier} :=
      (source_smooth H hS hpos (l.2,l.1) j n).comp cycleAssoc.symm.contDiff.contDiffOn
        (fun _ hz ↦ hz)
    have hc : Continuous (fun Y ↦ particularSource x l j n (p,Y)) :=
      continuousOn_univ.mp (hsmooth.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ hp))
    simpa only [he] using hc
  · intro j n p hp Y hn
    rw [he] at hn
    exact hcore (l.2,l.1) n (source_support H hS l j n hp hn)
  · intro j n p hp Y hn
    rw [he] at hn
    exact core_ordered (l.2,l.1) n hp (hcore _ _ (source_support H hS l j n hp hn))

include H W in
/-- The covariance increments of the particular and signed stages are moving fields. -/
private theorem covariance_moving :
    (∀ i j, GaugeMomentBalances.MovingField standardRegion geometry.inner geometry.outer
      (SignedMeanGain.covarianceIncrement x.state.oscillation
        ((SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
          (commonContext B) x.state) i j)) ∧
    (∀ i j, GaugeMomentBalances.MovingField standardRegion geometry.inner geometry.outer
      (SignedMeanGain.covarianceIncrement
        ((SelectedCycleParameters.fixedParameters B N0).afterParticular x.coefficients
          (commonContext B) x.state).oscillation
        ((SelectedCycleParameters.fixedParameters B N0).signedVelocity x.coefficients
          (commonContext B) x.state) i j)) :=
  W.covariance_moving H.oscillationSmooth H.oscillationPeriodic

include H in
/-- The rank geometry of the fixed parameters at the current state. -/
theorem rank_geometry :
    LocalRankDefect.RankGeometry (SelectedCycleParameters.fixedParameters B N0).gauge
      (SelectedCycleParameters.fixedParameters B N0).rank standardRegion.carrier
        (commonContext B) x.state :=
  CorrectionInitialization.SelectedPrimary.rank_geometry standardRegion B x.state
    (MeanStageRegularity.debt_smooth H.primitives SelectedInitialization.geometry.patch.a_pos
      SelectedInitialization.geometry.patch.a_lt_b)

variable
  (C : Coherent x)
  (hcover : ∀ l n z, z ∈ SelectedInitialization.geometry.domain → z ∈ S l n →
    l ∈ x.coefficients.labels n)

include H W C in
/-- The state after the particular stage is coherent. -/
theorem afterParticular_coherent
    (HP : ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
      CycleStateCoherence.LabelWavesOn (PhysicalMeanDomain.slowDomain (overlap n m))
        (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) x.coefficients.labels
        ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
          (commonContext B) x.state)
        ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock x.coefficients
          (commonContext B) x.state)
        n m) :
    StateCoherent ((SelectedCycleParameters.fixedParameters B N0).afterParticular
      x.coefficients (commonContext B) x.state) := by
  intro n m k hi
  exact CycleStateCoherence.wave_stage_band (realizes B N0)
    (SelectedInitialCoherence.overlap_open n m) inter_subset_left n m k hi
    (fun _ hz ↦ hz.2) (context B n m k hi) H.primitives (C.state n m k hi)
    (covariance_moving H W).1 (HP n m k hi).sum

include H W C hcover in
/-- The particular and signed wave insertions satisfy the band transport law, derived from
the incoming state, its support and the solver primitives. Omitted labels vanish by
`label_waves_of_support`. -/
theorem waves (hS : ∀ l n, IsClosed (S l n))
    (hcore : ∀ l n, S l n ⊆ SelectedCoreSupport.refinedCarrier l n)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    CycleStateCoherence.CycleWavesOn geometry (SelectedCycleParameters.fixedParameters B N0)
      x.coefficients (commonContext B) x.state (overlap n m) n m k := by
  have HP (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m) :=
    label_waves_of_support _ _ _ S W.particularSupport
      ((SelectedCycleParameters.fixedParameters B N0).particularBlock_zero x.coefficients
        (commonContext B) x.state)
      (fun l n ↦ funext fun z ↦
        congrFun ((ParticularWaveAssembly.assembledBlock_zero _ _ _ _ _ _).2 n) (cycleAssoc z))
      ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock_zero x.coefficients
        (commonContext B) x.state)
      hcover n m k (fun l ↦ by
        let xp := SelectedCycleParameters.particularState x
        let lp : SelectedParticularStageControls.Label B N0 := (l.2,l.1)
        have hw (n m : ℕ) : PhysicalParticularWave.pressureWeight h (ChartScales.Q n)
            (ChartScales.Q m) = bandVelocityScale h n m * bandVelocityScale h n m := by
          rw [← SelectedSignedCoherence.velocityWeight_eq, PhysicalParticularWave.velocityWeight,
            PhysicalParticularWave.ratioPower_mul (ChartScales.Q_pos n) (ChartScales.Q_pos m)]
          unfold PhysicalParticularWave.pressureWeight
          congr 1
          ring
        have I := particular_source_inputs H hS hcore lp
        have hf (a : ℕ) : (xp.coefficients.blocks lp).frequency a = ChartScales.carrier h a :=
          SelectedCycleParameters.current_frequency x l (H.carrier l) a
        have hs := C.reference_state n m k hi
        have hb := C.reference_block lp n m k hi
        have ht : ∀ s ∈ overlap n m, 0 < s.1 := fun s hs ↦ standardRegion.time_pos s hs.1
        have hmap : MapsTo (bandSlowEquiv h n m) (overlap n m) standardRegion.carrier :=
          fun _ hz ↦ hz.2
        have hphi (z : Point) (hz : z.2.1 ∈ overlap n m) :
            (x.coefficients.blocks l).frequency n * (x.coefficients.blocks l).phase n z =
              (x.coefficients.blocks l).frequency m *
                (x.coefficients.blocks l).phase m (bandChartEquiv h n m k z) :=
          (C.blocks l n m k hi).phase hz
        have ha (j : ℤ) (hj : j ≠ 0) (z : Point) (hz : z.2.1 ∈ overlap n m) :
            (SelectedParticularCoherence.corrected xp lp j).amplitude n (particularPoint z) =
              bandVelocityScale h n m • (SelectedParticularCoherence.corrected xp lp j).amplitude m
                (particularPoint (bandChartEquiv h n m k z)) := by
          simpa only [SelectedSignedCoherence.velocityWeight_eq,
            particularPoint_chart n m k hi] using
            SelectedParticularCoherence.corrected_amplitude_on xp lp I hf
              (SelectedInitialCoherence.overlap_open n m) ht n m k hi hmap hs hb j hj
              (particularPoint z) hz
        have hr (j : ℤ) (hj : j ≠ 0) (z : Point) (hz : z.2.1 ∈ overlap n m) :=
          SelectedParticularCoherence.raw_outputs xp lp I hf
            (SelectedInitialCoherence.overlap_open n m) ht n m k hi hs hb j hj
              (particularPoint z) hz
            (by rw [SelectedParticularCoherence.parameterChange_slow]; exact hmap hz)
        have hp (j : ℤ) (hj : j ≠ 0) (z : Point) (hz : z.2.1 ∈ overlap n m) :
            (SelectedParticularCoherence.corrected xp lp j).pressure n (particularPoint z) =
              (bandVelocityScale h n m * bandVelocityScale h n m) •
                (SelectedParticularCoherence.corrected xp lp j).pressure m
                  (particularPoint (bandChartEquiv h n m k z)) := by
          have he := (hr j hj z hz).2.1
          simp only [hw, particularPoint_chart n m k hi] at he
          exact he
        have hg (j : ℤ) (hj : j ≠ 0) (z : Point) (hz : z.2.1 ∈ overlap n m) :
            (SelectedParticularCoherence.copyData xp lp j).globalGaussian
                (SelectedParticularStageControls.directions (B := B)) n (particularPoint z) =
              (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) •
                (SelectedParticularCoherence.copyData xp lp j).globalGaussian
                  (SelectedParticularStageControls.directions (B := B)) m
                    (particularPoint (bandChartEquiv h n m k z)) := by
          simpa only [← SelectedReferenceRebase.state_sourceWeight,
            particularPoint_chart n m k hi] using
            (hr j hj z hz).2.2
        have hve (n : ℕ) (z : Point) (theta : ℝ) (i : Fin 3) :
            ((SelectedCycleParameters.parameters x).particularBlock x.coefficients (commonContext B)
              x.state l).oscillation n (z,theta) i =
              ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
                ((SelectedParticularCoherence.corrected (SelectedCycleParameters.particularState x)
                  (l.2,l.1) j).amplitude n (particularPoint z) i * HarmonicFields.character j
                  ((x.coefficients.blocks l).frequency n * (x.coefficients.blocks l).phase n z +
                    ((x.coefficients.blocks l).angularFrequency n : ℝ) * theta)).re := by
          simp only [CycleParameters.particularBlock, StateReindex.block_oscillation,
            StateReindex.oscillation, StateReindex.cylinder, ParticularParameters.updateBlock,
            ParticularWaveAssembly.assembledBlock_value]
          rfl
        have hpe (n : ℕ) (z : Point) (theta : ℝ) :
            ((SelectedCycleParameters.parameters x).particularBlock x.coefficients (commonContext B)
              x.state l).oscillatoryPressure n (z,theta) =
              ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
                ((SelectedParticularCoherence.corrected (SelectedCycleParameters.particularState x)
                  (l.2,l.1) j).pressure n (particularPoint z) * HarmonicFields.character j
                  ((x.coefficients.blocks l).frequency n * (x.coefficients.blocks l).phase n z +
                    ((x.coefficients.blocks l).angularFrequency n : ℝ) * theta)).re := by
          simp only [CycleParameters.particularBlock, StateReindex.block_pressure,
            StateReindex.cylinder, ParticularParameters.updateBlock,
            ParticularWaveAssembly.assembledBlock_pressure_value]
          rfl
        have hge (n : ℕ) (z : Point) (theta : ℝ) (i : Fin 3) :
            ((SelectedCycleParameters.parameters x).particularGaussianBlock x.coefficients
              (commonContext B) x.state l).oscillation n (z,theta) i =
              ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
                ((SelectedParticularCoherence.copyData (SelectedCycleParameters.particularState x)
                  (l.2,l.1) j).globalGaussian (SelectedParticularStageControls.directions (B := B))
                    n (particularPoint z) i * HarmonicFields.character j
                  ((x.coefficients.blocks l).frequency n * (x.coefficients.blocks l).phase n z +
                    ((x.coefficients.blocks l).angularFrequency n : ℝ) * theta)).re := by
          simp only [CycleParameters.particularGaussianBlock, StateReindex.block_oscillation,
            StateReindex.oscillation, StateReindex.cylinder, ParticularParameters.gaussianBlock,
            ParticularWaveAssembly.assembledBlock_value]
          rfl
        rw [← SelectedCycleParameters.invariant_parameters_eq_fixed H]
        constructor
        · intro z hz theta i
          rw [hve, hve, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ha j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 z hz,
            hphi z hz, (C.blocks l n m k hi).angular]
          simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        · intro z hz theta
          rw [hpe, hpe, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hp j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 z hz,
            hphi z hz, (C.blocks l n m k hi).angular]
          simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        · intro z hz theta i
          rw [hge, hge, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hg j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 z hz,
            hphi z hz, (C.blocks l n m k hi).angular]
          simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring)
  have HU := afterParticular_coherent H W C HP
  have HS := (CycleStateCoherence.stage_primitives (realizes B N0) H.primitives
    (covariance_moving H W).1 (covariance_moving H W).2 (rank_geometry H)).particular
  exact ⟨HP n m k hi, label_waves_of_support _ _ _ S W.signedSupport
    (fun l ↦ ((SelectedCycleParameters.fixedParameters B N0).signed l).exactBlock_zero _ _)
    (fun l ↦
      ((SelectedCycleParameters.fixedParameters B N0).signed l).exactBlock_pressure_zero _ _)
    ((SelectedCycleParameters.fixedParameters B N0).signedGaussianBlock_zero x.coefficients
      (commonContext B) x.state)
    hcover n m k (fun l ↦ ⟨SelectedSignedCoherence.exactBlock_velocity_transport l _ HS rfl
      n m k hi (HU n m k hi), SelectedSignedCoherence.exactBlock_pressure_transport l _ HS rfl
      n m k hi (HU n m k hi), SelectedSignedGaussianCoherence.gaussianBlock_transport l _ HS rfl
      n m k hi (HU n m k hi)⟩)⟩

include H W C hcover in
/-- One correction cycle preserves coherence of the state, the stored blocks with their
Gaussian and alias data, the alias and the label set: the transport law of the wave
insertions gives the transport of the whole cycle. -/
theorem step (hS : ∀ l n, IsClosed (S l n))
    (hcore : ∀ l n, S l n ⊆ SelectedCoreSupport.refinedCarrier l n) :
    Coherent (x.step (SelectedCycleParameters.fixedParameters B N0) (commonContext B)) := by
  have HW := waves H W C hcover hS hcore
  have HT (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m) :=
    CycleStateCoherence.cycle_transport (realizes B N0) (SelectedInitialCoherence.overlap_open n m)
      inter_subset_left n m k hi (fun _ hz ↦ hz.2) (context B n m k hi) (C.state n m k hi)
      H.primitives (covariance_moving H W).1 (covariance_moving H W).2 (rank_geometry H)
      (HW n m k hi)
  refine ⟨fun n m k hi ↦ (HT n m k hi).next, fun l n m k hi ↦ ?_,
    fun n m k hi ↦ (HT n m k hi).axis (C.axis n m k hi), C.labels⟩
  exact CycleStateCoherence.block_fields_next (HW n m k hi) W.carrier l (C.blocks l n m k hi)

end Step

/-! ## The recurrence and the mean atlas input -/

/-- The correction recurrence: the `n`-th iterate of the correction cycle with the fixed cycle
parameters, from the initialized cycle state. -/
noncomputable def _root_.NavierStokes.SelectedCyclePreservation.state (B N0 : ℕ) :
    ℕ → CycleState (Index B N0) :=
  CycleState.iterate (fun _ ↦ SelectedCycleParameters.fixedParameters B N0)
    (commonContext B) (SelectedInitialization.initialCycleState B N0)

/-- The transport laws of every cycle, collected as the input of the physical mean atlas.
The covariance fields come from the same stage data as the analytic induction. -/
theorem mean_input_of_transport (B N0 N : ℕ) (sigma : ℕ → ℝ)
    (S : Index B N0 → ℕ → Set Point)
    (H : ∀ j, CycleAnalyticInvariant SelectedInitialization.geometry (commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope S (sigma j)
        (SelectedCyclePreservation.state B N0 j))
    (W : ∀ j, CorrectionAnalyticStep.WaveData SelectedInitialization.geometry
      (SelectedCycleParameters.fixedParameters B N0)
      (SelectedCyclePreservation.state B N0 j).coefficients (commonContext B)
      (SelectedCyclePreservation.state B N0 j).state SelectedInitialization.envelope S
      (sigma j) ChartScales.kappa)
    (HW : ∀ j n m k, CommonWindow.index h n + k = CommonWindow.index h m →
      CycleStateCoherence.CycleWavesOn geometry (SelectedCycleParameters.fixedParameters B N0)
        (SelectedCyclePreservation.state B N0 j).coefficients (commonContext B)
        (SelectedCyclePreservation.state B N0 j).state (overlap n m) n m k) :
    SelectedMeanPhysicalData.InitialCycleInput B N0 N
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0) where
  realizes := fun _ ↦ realizes B N0
  covariance_particular := fun j ↦ (covariance_moving (H j) (W j)).1
  covariance_signed := fun j ↦ (covariance_moving (H j) (W j)).2
  waves := fun n _ m _ k hi j ↦ HW j n m k hi

end NavierStokes.SelectedCycleCoherence
