/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Analytic
import NavierStokes.Original.Actual.Cycle.Parameters
import NavierStokes.Original.Actual.Carrier.Geometry
import NavierStokes.Original.Actual.Initial.CoreSupport
import NavierStokes.Original.Actual.Waves.RegularityData
import NavierStokes.Original.Actual.Particular.MeanGain
import NavierStokes.Original.Actual.Signed.Physical.OutputBounds
import NavierStokes.Original.Actual.Signed.Native.Gaussian.Basic
import NavierStokes.Original.Actual.Cycle.Assembly
import NavierStokes.Original.Actual.Signed.MeanBinding
import NavierStokes.Original.Actual.Signed.Native.CommonDynamics
import NavierStokes.Original.Actual.Particular.Data.CycleData
import NavierStokes.Original.Actual.Iteration.IntermediateDebtBounds
import NavierStokes.Original.Actual.Cycle.Coherence
import NavierStokes.Original.Actual.Cycle.Periodicity
import NavierStokes.Original.Actual.Iteration.Ledger

/-!
# Propositions 9.5 and 9.6 for the selected parameters

We run the correction cycle of §9.3 for one choice of the base flow, the primary waves and the
cycle parameters, and prove that every state `NavierStokes.SelectedCyclePreservation.state B N0 j`
of the run satisfies the cycle invariant, our form of Definition 9.4, at `σ_j = 1/5 + j/10`
(`NavierStokes.Original.state_runInvariant`). Stage zero is Proposition 9.5, and
each cycle is Proposition 9.6 for the waves of §7 and the mean inverses of §8. The invariant we
carry adds chart coherence and torus periodicity of the stored coefficients, which Definition 9.4
leaves implicit. On this run we prove the common domain of Lemma 9.7 and the stage estimates of
Lemma 9.8, and `NavierStokes.SelectedCandidateAssembly.selected_witness` is the local field of
Proposition 9.9 with its force, which `NavierStokes.Local` and `NavierStokes.R3` use.

## How it works

We fix the data once: the base flow, the primary family of §7 on one window of bands and torus
labels shared by all stages, and the cycle parameters, that is the strip, the pressure gauge, the
rank patch and the inverse operators of §8. Stage zero adds the curls of the primary potentials
to the base and applies the temporal mean update and the five-equation correction, reconstructing
the pressure each time, and we check every clause of Definition 9.4 for it with residual orders
`0.7` and `1.2`. The general cycle of Proposition 9.6 computes the mean corrections itself and
asks for estimates on the two wave increments. We build the particular waves by the transport
solves of Proposition 7.2 on the common cover and the signed waves from the signed amplitudes of
Corollary 7.8, realized as curls as in Lemma 7.7, and prove those estimates for them. To build
the next waves we also need the band charts of §6.1 to agree on their overlaps and the stored
harmonic coefficients to be periodic on the auxiliary torus, so we carry both facts along the
induction. The run so obtained lives on the common domain of Lemma 9.7, and the stage estimates
of Lemma 9.8 follow from the native bounds of its waves and means.

## Main definitions

* `NavierStokes.SelectedCyclePreservation.Invariant`: the cycle invariant for the selected data,
  with the refined carriers as source supports.
* `NavierStokes.SelectedCyclePreservation.RunInvariant`: `Invariant` together with chart coherence
  and torus periodicity of the stored coefficients.
* `NavierStokes.SelectedCyclePreservation.staticData`: the fixed geometry, base operators and rank
  data of every cycle.
* `NavierStokes.SelectedCyclePreservation.stepDataOfParticular`: the step data of one cycle, built
  from the particular cycle data and the signed waves.

## Main results

* `NavierStokes.SelectedCyclePreservation.initial_runInvariant`: Proposition 9.5, the run
  invariant at stage zero with `σ_0 = 1/5`, that is with residual orders `B₀ = 0.7` and
  `C₀∗ = 1.2` in (9.8).
* `NavierStokes.SelectedCyclePreservation.next_runInvariant`: Proposition 9.6 for the selected
  cycle, from `σ ≥ 1/5` to `σ + 1/10`.
* `NavierStokes.Original.state_runInvariant`: every stage `j` satisfies the run
  invariant at `σ_j`.
* `NavierStokes.SelectedCyclePreservation.state_waveData` and
  `NavierStokes.SelectedCyclePreservation.stateStepData`: the inputs of the general step at every
  stage, from which `NavierStokes.SelectedCandidateAssembly.runData` and the stage estimates of
  Lemma 9.8 are built.

## Layout

* `Base` (§6.1, §9.3): the fixed slow base read in the common charts of the bands, its normalized
  residual and the jet rates of its velocity near `(1, 0)`.
* `Primary` (§7.1–§7.4): the primary waves fixed on the common window: their absolute chart, native
  copies on the lattice of §6.3, the pulse equation of §7.2, the covariance of Proposition 7.5, the
  phase jets of Lemma 7.1 and the estimates that Propositions 7.5 and 7.6 need.
* `Carrier` (§6–§7): the carriers of the Gaussian sources, the band from which the reference charts
  exist, the polar coverage of the active annulus and the transported cutoff with the Gaussian slot
  cutoff of (6.16).
* `Initial` (Proposition 9.5): the state at stage zero, built by the temporal mean update (8.20)
  and the five-equation correction (8.25) with the pressure of (8.12), with its excluded errors,
  mean equations, chart coherence, torus periodicity and refined supports.
* `Particular` (step (i) of Proposition 9.6): the particular waves of Proposition 7.2 and
  Corollary 7.3 for the current harmonic residual, their frame, Gaussian error and band coherence,
  and the mean data after the update.
* `Signed` (step (ii) of Proposition 9.6): the signed waves of Corollary 7.8, with their native
  sources and controls, Gaussian errors, physical families, supports and chart coherence.
* `Current` (§9.4): the waves of the current cycle on each dyadic band, with uniform phase and chart
  jets, the Cartesian curls of the particular sum and the signed potential, the label count of
  Lemma 6.3 and their supports.
* `Waves` (§6.2): smoothness, deck periodicity and radial support of the wave updates of a cycle,
  and the gluing of band formulas over the valid dyadic bands.
* `Mean` (§8, §9.4): the physical mean fields glued from their valid bands, the curls of the mean
  stream potentials, their angular stage data and their vanishing outside the active annulus.
* `Cycle` (Proposition 9.6): the fixed geometry and parameters of every cycle, the support of the
  assembled waves, chart coherence and torus periodicity of the stored coefficients, and residual
  jet bounds from the invariant.
* `Stage` (Lemma 9.8, Proposition 9.5): the physical stage estimates (9.17) from native wave and
  mean data, the initial stage as finite label sums with its copies and supports, and one shrinking
  support for all increments.
* `Iteration` (§9.4–§9.5): the exponent ledger of (9.8), the debts within a cycle, the run data,
  the prefixes outside the active annulus, the threshold of Lemma 9.7, the glued stage estimates of
  Lemma 9.8, the endpoint inputs and the selected candidate.

## Implementation notes

The general step needs the stored labels of a state to be the active labels of each band, and the
particular solve needs the incoming coefficients to be invariant under the deck translations of
the torus cover. Neither is part of the analytic invariant, so
`NavierStokes.SelectedCyclePreservation.RunInvariant` adds
`NavierStokes.SelectedCycleCoherence.Coherent` and `NavierStokes.SelectedCyclePeriodicity.Periodic`,
and each cycle preserves both (`NavierStokes.SelectedCycleCoherence.step`,
`NavierStokes.SelectedCyclePeriodicity.periodic_step`). The source supports of Proposition 9.3 are
the closed refined carriers `NavierStokes.SelectedCoreSupport.refinedCarrier`, cut out by the
radial window of the primary and the native dyadic band; they lie in the broader label carriers
(`NavierStokes.SelectedCyclePreservation.broad_invariant`). Each cycle asks the band threshold
`N0` to be at least `NavierStokes.SelectedCarrierGeometry.geometricThreshold`, the band from which
the positive reference charts of the labels exist. The general step asks the loss `κs = 10⁻⁵` of
(6.2) to satisfy `κs ≤ 1/200` (`NavierStokes.ChartScales.kappa_small`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 9.3 to 9.5: Definition 9.4, Propositions 9.5, 9.6 and 9.9 and Lemmas 9.7 and 9.8.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedCyclePreservation

open Set Function Filter WeightedClasses CorrectionState CorrectionStep CorrectionInitialization
open scoped ContDiff Topology BigOperators

local notation "G" => SelectedInitialization.geometry
local notation "κ" => ChartScales.kappa

/-- The static data of the analytic step: the similarity geometry, the base operators and
bounds, and the rank parameters of the primary. It is the same at every stage. -/
noncomputable def staticData (B : ℕ) :
    CorrectionAnalyticStep.StaticData G SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
      SelectedPrimary.rankData (SelectedPrimary.commonContext B) κ where
  aliasData := SelectedCycleGeometry.similarityData
  coord := rfl
  region := HEq.rfl
  inner := rfl
  outer := rfl
  gauge := SelectedCycleGeometry.gauge_eq_geometry.symm
  strip := rfl
  time := rfl
  index_eq := rfl
  operators_eq := rfl
  operators := SelectedInitialization.operatorBounds_commonContext B
  base := SelectedInitialization.base_bounds B
  axial_eq := rfl
  temporal := rfl
  fast := fun _ ↦ rfl
  angular_slow := by
    intro n R p hp Y
    rfl
  axial_slow := by
    intro n R p hp Y
    rfl
  rankExponent := CoordinateAlgebra.A SelectedPrimary.h
  rankCoefficient := SelectedPrimary.rankAmplitude
  rankParameters := SelectedPrimary.rankData_parameters (G).region.carrier
  rankCoefficient_ne := SelectedPrimary.rankAmplitude_pos.ne'
  rank_left := SelectedPrimary.active_left_before_rank
  rank_right := SelectedPrimary.rank_before_active_right

/-- Each tangent block of the primary has band limit `1`. -/
theorem primary_band {B N0 : ℕ} (l : Index B N0) :
    (SelectedInitialization.tangentBlock l).BandLimited 1 :=
  SignedWaveUpdate.coefficientBlock_band _ _ _ _ _

section CurrentState

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
    {S : Index B N0 → ℕ → Set Point}
    (H : CycleAnalyticInvariant G (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope S σ x)

include H

/-- The rank geometry of the current state. The debt is smooth by the primitive part of the
invariant, and the base is the initialized one. -/
private theorem rank_geometry :
    LocalRankDefect.RankGeometry (G).gauge SelectedPrimary.rankData (G).region.carrier
      (SelectedPrimary.commonContext B) x.state :=
  SelectedPrimary.rank_geometry (G).region B x.state
    (MeanStageRegularity.debt_smooth H.primitives (G).patch.a_pos
      ((G).patch.a_lt_left.trans ((G).patch.left_lt_right.trans (G).patch.right_lt_b)))

end CurrentState

/-! ## The iterated state -/

/-- A local unweighted estimate on cells `C` restricts to cells `K` that lie in `C` on the
strip domain. -/
private theorem localUnweighted_restrict {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : StripData Point} {C K : ℕ → I → Set Point} {α : ℝ}
    {f : ℕ → I → Point → E}
    (h : LocalizedWaveBounds.LocalUnweighted s C α f)
    (hKC : ∀ n l z, z ∈ s.domain → z ∈ K n l → z ∈ C n l) :
    LocalizedWaveBounds.LocalUnweighted s K α f where
  weight_nonneg := h.weight_nonneg
  smooth := fun n l z hz hk ↦ h.smooth n l z hz (hKC n l z hz hk)
  bounds := by
    intro m
    obtain ⟨A, hA, p, hb⟩ := h.bounds m
    exact ⟨A, hA, p, fun n l z hz hk j hj ↦ hb n l z hz (hKC n l z hz hk) j hj⟩

/-- The primary field of a signed family assembly with the tangent blocks and the active
labels is `SelectedSignedMeanBinding.primaryField`. -/
private theorem family_primary_eq {B N0 : ℕ} {α δ β η : ℝ}
    (f : LabelSumBounds.SignedFamily (G).strip
      (SelectedInitialization.envelope (B := B) (N0 := N0)) α δ β η)
    (a : SignedMeanGain.Assembly f)
    (hp : f.primary = SelectedInitialization.tangentBlock)
    (hl : a.labels = SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0) :
    SignedMeanGain.primaryField f a = SelectedSignedMeanBinding.primaryField B N0 := by
  simp only [SignedMeanGain.primaryField, SelectedSignedMeanBinding.primaryField, hp, hl]

/-- The analytic cycle invariant with the refined carriers (closed radial window and native
dyadic band) as input supports. -/
abbrev Invariant {B N0 : ℕ} (σ : ℝ) (x : CycleState (Index B N0)) : Prop :=
  CycleAnalyticInvariant G (SelectedPrimary.commonContext B)
    SelectedInitialization.tangentBlock SelectedInitialization.envelope
    SelectedCoreSupport.refinedCarrier σ x

/-- Past the geometric threshold, refined carriers on the strip lie in the mean control
cells. -/
private theorem core_control {B N0 : ℕ}
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ)
    {z : Point} (hz : z ∈ (G).strip.domain)
    (hc : z ∈ SelectedCoreSupport.refinedCarrier l n) :
    z ∈ SelectedInitialization.meanControlCell n l := by
  have h := (SelectedCoreSupport.mem_refinedCarrier_iff l n
    (SelectedInitialization.strip_time z hz)).mp hc
  obtain ⟨k, hn, hcell, hclock⟩ := SelectedCarrierGeometry.labelCarrier_phaseCell hN
    (l.2,l.1) n (x := (z,0)) hz h.1
  refine ⟨k, hn, hcell, hclock, ?_⟩
  rw [← congrFun (SelectedSignedStageControls.nativePoint_eq_fullCopy l n k hn) (z,0)]
  exact h.2.2

/-- The invariant on the refined carriers implies the invariant on the broader label
carriers, since the refined carriers are contained in them. -/
theorem broad_invariant {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
    (H : Invariant σ x) :
    CycleAnalyticInvariant G (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope
      SelectedInitialization.labelCarrier σ x := by
  refine { H with inputSupport := ?_ }
  intro l
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i j hj z hz hn
    exact (H.inputSupport l).velocity n i j hj z hz
      (fun hc ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n hc))
  · intro n j hj z hz hn
    exact (H.inputSupport l).pressure n j hj z hz
      (fun hc ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n hc))
  · intro n i j hj z hz hn
    exact (H.inputSupport l).gaussian n i j hj z hz
      (fun hc ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n hc))
  · intro n i j hj z hz hn
    exact (H.inputSupport l).aliasError n i j hj z hz
      (fun hc ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n hc))

/-- Each coordinate of the physical position is continuous. -/
private theorem physicalPosition_continuous (n : ℕ) (i : Fin 3) :
    Continuous (fun z : Point ↦ SelectedPrimary.physicalPosition n z i) := by
  fin_cases i
  · exact continuous_const.mul continuous_fst
  · exact continuous_const.mul continuous_snd.fst.snd
  · exact continuous_const.mul continuous_snd.fst.fst

/-- A label whose refined carrier contains a point of the domain is active in that band,
including at the two closed radial edges. -/
theorem core_active {B N0 : ℕ} (l : Index B N0) (n : ℕ) {z : Point}
    (hz : z ∈ (G).domain) (hc : z ∈ SelectedCoreSupport.refinedCarrier l n) :
    l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n := by
  have hT := (G).region.time_pos z.2.1 hz
  have hcore := (SelectedCoreSupport.mem_refinedCarrier_iff l n hT).mp hc
  have hclose : z ∈ closure (G).strip.domain := by
    let ell := VariableGaugeMean.qLength (2 * SelectedPrimary.h) z.2.1
    have hp : 0 < ell := VariableGaugeMean.qLength_pos
      (by linarith [SelectedPrimary.outgoing.data.h_pos])
      (by linarith [SelectedPrimary.outgoing.data.h_lt_half]) hT
    let f : ℝ → Point := fun r ↦ (r * ell, z.2)
    have hf : Continuous f := (continuous_id.mul continuous_const).prodMk continuous_const
    have hi : SelectedCoreSupport.radialRatio z ∈ closure (Ioo (G).patch.a (G).patch.b) := by
      rw [closure_Ioo ((G).patch.a_lt_left.trans
        ((G).patch.left_lt_right.trans (G).patch.right_lt_b)).ne]
      exact hcore.2.1
    have hm : MapsTo f (Ioo (G).patch.a (G).patch.b) (G).strip.domain := by
      intro r hrr
      apply (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
        SelectedPrimary.standardRegion _).mpr
      refine ⟨hz, ?_⟩
      rw [PrimaryTargetBounds.profileRadius, BaseChartJets.normalizedCoordinates_eq]
      change r * ell / ell ∈ Ioo (G).patch.a (G).patch.b
      simpa only [mul_div_cancel_right₀ _ hp.ne'] using hrr
    have hc := hf.continuousAt.continuousWithinAt.mem_closure hi hm
    have he : f (SelectedCoreSupport.radialRatio z) = z := by
      change (z.1 / ell * ell, z.2) = z
      rw [div_mul_cancel₀ _ hp.ne']
    rwa [he] at hc
  have hslow := SelectedCarrierGeometry.labelCarrier_slow_core (l.2,l.1) n hcore.1
  have hbox := SelectedCarrierGeometry.nativeSlowCore_physicalBox (l.2,l.1) hslow
  rw [SelectedPrimaryCovariance.nativePoint_position] at hbox
  have hnear : SelectedPrimaryBounds.Near (l.2,l.1) n := by
    apply SelectedWaveRegularityData.near_of_native_band l n
      (p := BaseContextAssembly.slowCoordinates z) hT
    · exact hz.2
    · have hq := hcore.2.2
      change SimilarityHomogeneity.chartQ SelectedPrimary.h
        (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n z)) ∈ Icc (1/2 : ℝ) 2 at hq
      rwa [SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange] at hq
  apply (SelectedPrimary.mem_activeLabels SelectedPrimary.standardRegion n l.1 l.2).mpr
  apply Finset.mem_biUnion.mpr
  refine ⟨BaseChartJets.cellBand l.1, hnear.2, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(PrimaryGeometryAssembly.label SelectedPrimary.nominal l.1).2, ?_, rfl⟩
  have hbound (i : Fin 3) : |SelectedPrimary.physicalPosition n z i| ≤
      BaseContextAssembly.geometryBound SelectedPrimary.nominal SelectedPrimary.standardRegion := by
    have hC : IsClosed {x : Point | |SelectedPrimary.physicalPosition n x i| ≤
        BaseContextAssembly.geometryBound SelectedPrimary.nominal SelectedPrimary.standardRegion} :=
      isClosed_le (physicalPosition_continuous n i).abs continuous_const
    exact closure_minimal (fun x hx ↦
      SelectedPrimary.physicalPosition_bound SelectedPrimary.standardRegion n hx i) hC hclose
  apply CommonWindow.grid_mem_of_box l.1.val.property.1 hbound
  exact hbox

section Factory
variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
local notation "p" => SelectedCycleParameters.fixedParameters B N0
local notation "c" => SelectedPrimary.commonContext B
local notation "v" => x.coefficients
local notation "u" => x.state
local notation "post" => CycleParameters.afterParticular p v c u
local notation "request" => CycleParameters.signedRequest p v c u

/-- The wave data of the analytic step, from the particular cycle data and the signed wave
bounds. -/
theorem waveData_of_particular (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hσ : 1 / 5 ≤ σ)
    (P : SelectedParticularCycleData.Data x σ) :
    CorrectionAnalyticStep.WaveData G p v c u SelectedInitialization.envelope
      SelectedCoreSupport.refinedCarrier σ κ := by
  have first := SelectedParticularMeanGain.postParticular_gain H
    { amplitude := P.amplitude
      smooth := P.field
      periodic := P.periodic
      supported := P.support
      old_support := SelectedCycleAssembly.supportedOscillations_blocks x H hN
        SelectedCoreSupport.refinedCarrier_subset_broad
      particular_support := SelectedCycleAssembly.particular_supported_of_inputSupport x hN
        (SelectedCycleAssembly.cycle_particular_inputSupport hN x c
          (broad_invariant H).inputSupport) } hσ
  have hj := SelectedSignedStageControls.fullRequest_jets_from_residuals G c post (1+σ-κ)
    first.primitive first.reconstructed first.theta first.axial
    (SelectedSignedStageControls.phaseCell (B := B) (N0 := N0))
  have hb := SelectedSignedOutputBounds.block_bounds_of_state (B := B) (N0 := N0)
    G rfl c post (1+σ-κ) first.primitive first.reconstructed first.theta first.axial
  have hc := SelectedSignedOutputBounds.common_bounds_of_state (B := B) (N0 := N0)
    G rfl c post (1+σ-κ) first.primitive first.reconstructed first.theta first.axial
  have hsc (l : Index B N0) : LabelSumBounds.SameCarrier ((p).beforeSignedBlock v c u l)
      ((p).signedBlock v c u l) := by
    have h := SelectedCycleParameters.invariant_fixedParameters_signed_carrier H l
    exact ⟨h.frequency,h.phase,h.angular⟩
  have hl := SelectedSignedCommonDynamics.linearGood_bounds_of_state G rfl post (1+σ-κ)
    first.primitive first.reconstructed first.theta first.axial
    ((p).beforeSignedBlock v c u) hsc
  simp only [show (1+σ-κ)-1 = σ-κ by ring] at hj
  simp only [show (1+σ-κ)-1/2 = 1/2+σ-κ by ring, show (1+σ-κ)-κ = 1+σ-2*κ by ring,
    show (1+σ-κ)-3*κ = 1+σ-4*κ by ring] at hb hc hl
  exact {
    carrier := SelectedCycleParameters.invariant_fixedParameters_signed_carrier H
    particular := P.amplitude
    tangent := hb.1
    curl := hb.2.2.2.1
    particularPressure := P.pressure
    signedPressure := hb.2.2.1
    particularSmooth := P.coefficients
    signedSmooth := fun l ↦
      SelectedWaveRegularityData.signed_exact_coefficients_smooth l request (hc.amplitude.each l)
    particularPressureSmooth := P.pressureCoefficients
    signedPressureSmooth := fun l ↦
      SelectedWaveRegularityData.signed_pressure_coefficients_smooth l request (hc.pressure.each l)
    particularGaussianSmooth := P.gaussianCoefficients
    signedGaussianSmooth := fun l ↦
      SelectedWaveRegularityData.signed_gaussian_coefficients_smooth l
      request ((SelectedSignedGaussian.globalGaussian_all_gains hj 0).each l)
    particularSolenoidal := P.solenoidal
    signedSolenoidal := SelectedSignedCommonDynamics.modeSolenoidal_of_state G rfl post (1+σ-κ)
      first.primitive first.reconstructed first.theta first.axial
    particularSupport := SelectedCycleAssembly.cycle_refined_particular_inputSupport hN x c
      H.inputSupport
    signedSupport := fun l ↦ SelectedCycleAssembly.refined_signed_inputSupport l (G).strip request
    particularGaussian := P.gaussian
    signedGaussian := SelectedSignedGaussian.gaussianBlock_jets_of_state (B := B) (N0 := N0)
      G rfl c post (1+σ-κ) first.primitive first.reconstructed first.theta first.axial
    particularField := P.field
    signedField := SelectedWaveRegularity.finite_smooth _ _ fun l ↦
      SelectedWaveRegularityData.signed_exact_smooth l (G).patch (G).coord c post
        (hc.amplitude.each l)
    particularPressureField := P.pressureField
    signedPressureField := fun n ↦ ContDiffOn.sum fun l _ ↦
      SelectedWaveRegularityData.signed_pressure_smooth l (G).patch (G).coord c post
        (hc.pressure.each l) n
    particularPeriodic := P.periodic
    signedPeriodic := SelectedWaveRegularity.finite_periodic _ _ fun l ↦
      SelectedWaveRegularityData.signed_block_periodic l (G).strip (G).patch (G).coord c post
    particularRadialSupport := P.support
    signedRadialSupport := SelectedWaveRegularity.finite_support _ _ fun l ↦
      SelectedWaveRegularityData.signed_exact_support l (G).patch (G).coord c post
    tangentField := SelectedWaveRegularity.finite_smooth _ _ fun l ↦
      SelectedWaveRegularityData.signed_tangent_smooth l (G).patch (G).coord c post
        (hc.amplitude.each l)
    tangentPeriodic := SelectedWaveRegularity.finite_periodic _ _ fun l ↦
      SelectedWaveRegularityData.signed_tangent_periodic l (G).patch (G).coord c post
    tangentRadialSupport := SelectedWaveRegularity.finite_support _ _ fun l ↦
      SelectedWaveRegularityData.signed_tangent_support l (G).patch (G).coord c post
    particularLinear := P.linear
    signedLinear := hl }

/-- The step data of the analytic step built from the particular cycle data. The assembly is
`SelectedCycleAssembly.assembly`, the cells are the refined carriers and the primary field is
`SelectedSignedMeanBinding.primaryField`. -/
noncomputable def stepDataOfParticular (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hσ : 1 / 5 ≤ σ)
    (hl : (v).labels = SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0)
    (P : SelectedParticularCycleData.Data x σ) :
    CorrectionAnalyticStep.StepData G SelectedPrimary.h (CommonWindow.index SelectedPrimary.h)
      SelectedInitialization.axial
      (fun l ↦ SelectedParticularStageControls.canonicalParameters (l.2,l.1))
      SelectedSignedStageControls.parameters SelectedPrimary.rankData c x
      SelectedInitialization.tangentBlock SelectedInitialization.envelope
      SelectedCoreSupport.refinedCarrier (staticData B) H hσ := by
  let W := waveData_of_particular H hN hσ P
  let hP0 := fun (l : Index B N0) n z (_hz : z ∈ (G).strip.domain) ↦
    SelectedInitialization.envelope_nonneg l n z
  let hP1 := fun (l : Index B N0) n z (_hz : z ∈ (G).strip.domain) ↦
    SelectedInitialization.envelope_le_one l n z
  let a := SelectedCycleAssembly.assembly x H hσ W.particular W.tangent W.curl hP0 hP1 hN
    SelectedCoreSupport.refinedCarrier_subset_broad
  have hs := SelectedCycleAssembly.assembly_supports x H hσ W.particular W.tangent W.curl
    hP0 hP1 hN SelectedCoreSupport.refinedCarrier_subset_broad
  have ha : a.labels = SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 :=
    hs.1.trans hl
  refine {
    waves := W
    primaryBand := 1
    primary_band := primary_band
    envelope_nonneg := hP0
    envelope_le_one := hP1
    cells := fun n l ↦ SelectedCoreSupport.refinedCarrier l n
    carrier_closed := SelectedCoreSupport.refinedCarrier_closed
    carrier_cells := fun _ _ ↦ Subset.rfl
    normal := fun i ↦ localUnweighted_restrict (C := SelectedInitialization.meanControlCell)
      (by
        convert SelectedInitialization.slowNormal_local B N0 i using 1
        · rfl
        funext n l z
        rw [← (H.carrier l).phase]
        rfl)
      (fun n l _ hz hc ↦ core_control hN l n hz hc)
    frequency := localUnweighted_restrict (C := SelectedInitialization.meanControlCell)
      (by
        convert SelectedInitialization.frequency_local B N0 using 1
        · rfl
        funext n l z
        rw [← (H.carrier l).frequency]
        rfl)
      (fun n l _ hz hc ↦ core_control hN l n hz hc)
    angular := localUnweighted_restrict (C := SelectedInitialization.meanControlCell)
      (by
        convert SelectedInitialization.angularFrequency_local B N0 using 1
        · rfl
        funext n l z
        rw [← (H.carrier l).angular]
        rfl)
      (fun n l _ hz hc ↦ core_control hN l n hz hc)
    assembly := a
    labels := hs.1
    old_support := hs.2.1
    particular_support := hs.2.2
    primary_smooth := (congrArg (WaveStateRegularity.AngularSmooth (G).domain)
      ((family_primary_eq _ a rfl ha).trans
        (show SelectedSignedMeanBinding.primaryField B N0 =
            SelectedPrimaryCovariance.tangentSum B N0 by
          funext n z i
          apply Finset.sum_congr rfl
          intro l hl
          exact congrArg (fun f : Oscillation Point ↦ f n z i)
            (SelectedInitialization.tangentBlock_represents l)))).mpr
      (SelectedInitialMean.tangent_angularSmooth B N0)
    primary_periodic := (congrArg (OscillationPeriodic (G).region.carrier)
      (family_primary_eq _ a rfl ha)).mpr (by
      intro n R s hs theta Y k
      funext i
      apply Finset.sum_congr rfl
      intro l hl
      simp only [SelectedInitialization.tangentBlock_represents]
      have he := congrFun (SelectedPrimaryCoherence.piece_tangentVelocity_periodic
          SelectedPrimary.standardRegion l.2 l.1 n
            (SelectedCycleParameters.activeLabel_index n l hl)
          k ((R, (s, Y)), theta)) i
      simp only [SelectedPrimaryCoherence.chartDeck, TorusAverages.latticePoint,
        Prod.add_def, add_zero] at he
      exact he)
    rank_geometry := rank_geometry H
    tailStart := (SelectedPrimary.choice B N0).prepared.N + 1
    cross_tail := ?_ }
  intro n hn z hz i
  exact SelectedSignedMeanBinding.family_requested_cross_tail c
    ((p).afterParticular v c u) _ a rfl rfl ha hn hz i

end Factory

/-- The invariant carried along the iteration: analytic bounds, chart coherence and torus
periodicity of the stored coefficients. -/
structure RunInvariant {B N0 : ℕ} (σ : ℝ) (x : CycleState (Index B N0)) : Prop where
  /-- The analytic cycle invariant on the refined carriers. -/
  analytic : Invariant σ x
  /-- Chart coherence of the stored coefficients. -/
  coherent : SelectedCycleCoherence.Coherent x
  /-- Torus periodicity of the stored coefficients. -/
  periodic : SelectedCyclePeriodicity.Periodic x

/-- The initialized state satisfies the run invariant with exponent `sigma 0`. -/
private theorem initial_runInvariant (B N0 : ℕ) :
    RunInvariant (SelectedIterationLedger.sigma 0) (state B N0 0) where
  analytic := by
    rw [SelectedIterationLedger.sigma_zero]
    exact SelectedCoreSupport.initial_invariant B N0
  coherent := SelectedCycleCoherence.initial B N0
  periodic := SelectedCyclePeriodicity.periodic_initialCycleState B N0

/-- In a coherent state, every label whose refined carrier meets the domain is stored. -/
private theorem coherent_core_cover {B N0 : ℕ} {x : CycleState (Index B N0)}
    (C : SelectedCycleCoherence.Coherent x) :
    ∀ l n z, z ∈ SelectedInitialization.geometry.domain →
      z ∈ SelectedCoreSupport.refinedCarrier l n → l ∈ x.coefficients.labels n := by
  intro l n z hz hc
  rw [C.labels]
  exact core_active l n hz hc

/-- One cycle preserves the run invariant and raises the exponent by `1/10`. -/
theorem next_runInvariant {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
    (R : RunInvariant σ x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hσ : 1 / 5 ≤ σ) :
    RunInvariant (σ+1/10)
      (x.step (SelectedCycleParameters.fixedParameters B N0)
        (SelectedPrimary.commonContext B)) := by
  have P := SelectedParticularCycleData.cycleData_of_invariant R.analytic R.periodic hN hσ
  exact {
    analytic := (CorrectionAnalyticStep.step _ _ _ _ _ _ _ _ _ _ _ _ (staticData B) R.analytic hσ
      ChartScales.kappa_small (stepDataOfParticular R.analytic hN hσ R.coherent.labels
        P)).invariant
    coherent := SelectedCycleCoherence.step R.analytic (waveData_of_particular R.analytic hN hσ P)
      R.coherent (coherent_core_cover R.coherent) SelectedCoreSupport.refinedCarrier_closed
      (fun _ _ ↦ Subset.rfl)
    periodic := SelectedCyclePeriodicity.periodic_step R.analytic R.periodic }

/-- Every stage of the iteration satisfies the run invariant with exponent `sigma j`. -/
theorem _root_.NavierStokes.Original.state_runInvariant (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    RunInvariant (SelectedIterationLedger.sigma j) (state B N0 j) := by
  induction j with
  | zero => exact initial_runInvariant B N0
  | succ j ih =>
      rw [SelectedIterationLedger.sigma_succ]
      exact next_runInvariant ih hN (SelectedIterationLedger.sigma_admissible j)

/-- Every stage satisfies the analytic invariant. -/
theorem state_invariant (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    Invariant (SelectedIterationLedger.sigma j) (state B N0 j) :=
  (NavierStokes.Original.state_runInvariant B N0 hN j).analytic

/-- Every stage is chart coherent. -/
theorem state_coherent (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedCycleCoherence.Coherent (state B N0 j) :=
  (NavierStokes.Original.state_runInvariant B N0 hN j).coherent

/-- The particular cycle data at every stage. -/
theorem state_particularData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedParticularCycleData.Data (state B N0 j) (SelectedIterationLedger.sigma j) :=
  SelectedParticularCycleData.cycleData_of_invariant (NavierStokes.Original.state_runInvariant B N0 hN j).analytic
    (NavierStokes.Original.state_runInvariant B N0 hN j).periodic hN (SelectedIterationLedger.sigma_admissible j)

/-- The inputs of the particular mean gain at every stage. -/
theorem state_particularInputs (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedParticularMeanGain.Inputs (state B N0 j) (SelectedIterationLedger.sigma j) :=
  (state_particularData B N0 hN j).inputs (state_invariant B N0 hN j) hN

/-- The wave data of the analytic step at every stage. -/
theorem state_waveData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    CorrectionAnalyticStep.WaveData SelectedInitialization.geometry
      (SelectedCycleParameters.fixedParameters B N0) (state B N0 j).coefficients
      (SelectedPrimary.commonContext B) (state B N0 j).state SelectedInitialization.envelope
      SelectedCoreSupport.refinedCarrier (SelectedIterationLedger.sigma j) ChartScales.kappa :=
  waveData_of_particular (state_invariant B N0 hN j) hN
    (SelectedIterationLedger.sigma_admissible j) (state_particularData B N0 hN j)

/-- The step data of the analytic step at every stage. -/
noncomputable def stateStepData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    CorrectionAnalyticStep.StepData SelectedInitialization.geometry SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
      (fun l ↦ SelectedParticularStageControls.canonicalParameters (l.2,l.1))
      SelectedSignedStageControls.parameters SelectedPrimary.rankData
        (SelectedPrimary.commonContext B)
      (state B N0 j) SelectedInitialization.tangentBlock SelectedInitialization.envelope
      SelectedCoreSupport.refinedCarrier (staticData B) (state_invariant B N0 hN j)
      (SelectedIterationLedger.sigma_admissible j) :=
  stepDataOfParticular (state_invariant B N0 hN j) hN
    (SelectedIterationLedger.sigma_admissible j) (by induction j with
      | zero => rfl
      | succ n ih => exact ih)
    (state_particularData B N0 hN j)

/-- At every stage, the cycle waves are transported between overlapping charts. -/
theorem state_wave_transport (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j n m k : ℕ)
    (hi : CommonWindow.index SelectedPrimary.h n + k = CommonWindow.index SelectedPrimary.h m) :
    CycleStateCoherence.CycleWavesOn SelectedCycleCoherence.geometry
      (SelectedCycleParameters.fixedParameters B N0) (state B N0 j).coefficients
      (SelectedPrimary.commonContext B) (state B N0 j).state
      (SelectedInitialCoherence.overlap n m) n m k :=
  SelectedCycleCoherence.waves (state_invariant B N0 hN j) (state_waveData B N0 hN j)
    (state_coherent B N0 hN j) (coherent_core_cover (state_coherent B N0 hN j))
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl) n m k hi

end NavierStokes.SelectedCyclePreservation
