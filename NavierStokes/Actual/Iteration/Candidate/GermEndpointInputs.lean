/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.EndpointInputs
import NavierStokes.Iteration
import NavierStokes.Actual.Stage.InitialData

/-!
# Endpoint inputs for physical fields assembled by germs

These are the interior estimates used for the endpoint extension of Section 10.2, for the
fields of Proposition 9.9. The potential increments may be glued physical fields. Only their
interior smoothness and derivative estimates enter the extension argument, so no fixed-reference
copy family is needed. The zeroth potential and pressure keep the separately extended slow
base.

## Main definitions

* `PhysicalJets`: interior jet bounds for one physical field.

## Main results

* `PhysicalJets.extension`: interior jet bounds give one-sided extensions.
* `endpoints_of_bounds`: the three endpoint inputs of the candidate.
* `germ_stage_endpoints_of_initial`, `germ_stage_endpoints_of_initial_estimates`: the
  endpoint inputs of the mixed raw sequence.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 3: bounds for one more time derivative give the one-sided
  limits; the proof of Lemma 10.2: the endpoint bounds away from the origin.
-/

noncomputable section

namespace NavierStokes.GermEndpointInputs

open Set Function Filter ProblemStatement
open scoped Topology ContDiff

/-- Interior jet bounds for one physical field on the physical sublevel. The exponent and the
logarithmic loss may depend on the derivative order and on the field. -/
structure PhysicalJets (h qbig : ℝ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : SpaceTime → V) : Prop where
  /-- The field is smooth on the physical sublevel set. -/
  smooth : ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig)
  /-- Each jet has a power-log bound where physical time and scale are at most one. -/
  bound : ∀ m : ℕ, ∃ C p e : ℝ, ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
    |w.1| ≤ 1 → PhysicalWaveSum.physicalQ h w ≤ 1 →
    ‖iteratedFDeriv ℝ m f w‖ ≤
      C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p *
        PhysicalWaveSum.physicalQ h w ^ e

namespace PhysicalJets

variable {h qbig : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : SpaceTime → V}

/-- Power bounds `‖D^m f‖ ≤ C q^e` on the part of the sublevel with `|t| ≤ 1` and `q ≤ 1` give
`PhysicalJets`. -/
private theorem of_power
    (hf : ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∀ m : ℕ, ∃ C e : ℝ, ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      |w.1| ≤ 1 → PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ e) :
    PhysicalJets h qbig f := by
  refine ⟨hf, fun m ↦ ?_⟩
  obtain ⟨C, e, hm⟩ := hb m
  refine ⟨C, 0, e, fun w hw ht hq ↦ ?_⟩
  simpa only [Real.rpow_zero, mul_one] using hm w hw ht hq

/-- The positive-index restriction in `RawStageBounds` is preserved. -/
private theorem of_rawStage {A : ℕ → SpaceTime → V} {g L : ℕ → ℝ}
    {C p : ℕ → ℕ → ℝ}
    (hb : CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) A g L C p
      (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig))
    {j : ℕ} (hj : 1 ≤ j)
    (hf : ContDiffOn ℝ ∞ (A j) (CutStageEstimates.physicalSublevel h qbig)) :
    PhysicalJets h qbig (A j) := by
  refine ⟨hf, fun m ↦ ⟨C j m, p j m, g j - L m, ?_⟩⟩
  exact fun w hw _ hq ↦ hb j hj m w ⟨hw.1, hw⟩ hq

/-- `PhysicalJets` passes to a field equal to `f` on the physical sublevel. -/
theorem congr (J : PhysicalJets h qbig f) {g : SpaceTime → V}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : EqOn g f (CutStageEstimates.physicalSublevel h qbig)) :
    PhysicalJets h qbig g := by
  refine ⟨J.smooth.congr he, fun m ↦ ?_⟩
  obtain ⟨C, p, e, hb⟩ := J.bound m
  refine ⟨C, p, e, fun w hw ht hq ↦ ?_⟩
  have hloc : g =ᶠ[𝓝 w] f := by
    filter_upwards [(CutStageEstimates.physicalSublevel_open hh hh1 qbig).mem_nhds hw]
      with z hz
    exact he hz
  rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hb w hw ht hq

/-- Finite sums retain derivative bounds without identifying a summand with
any copy-family construction. -/
theorem add (J : PhysicalJets h qbig f) {g : SpaceTime → V}
    (K : PhysicalJets h qbig g) (hh : 0 < h) (hh1 : h < 1 / 2) :
    PhysicalJets h qbig (fun w ↦ f w + g w) := by
  refine ⟨J.smooth.add K.smooth, fun m ↦ ?_⟩
  obtain ⟨C, p, e, hb⟩ := J.bound m
  obtain ⟨D, r, s, hk⟩ := K.bound m
  refine ⟨max C 0 + max D 0, max p r, min e s, fun w hw ht hq ↦ ?_⟩
  have hq0 := PhysicalWaveSum.physicalQ_pos hh hh1 hw.1
  have hl : (1 : ℝ) ≤ 1 + |Real.log (PhysicalWaveSum.physicalQ h w)| := by norm_num
  have hmono (C' p' e' : ℝ) (hp : p' ≤ max p r) (he : min e s ≤ e') :
      C' * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p' *
          PhysicalWaveSum.physicalQ h w ^ e' ≤
        max C' 0 * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ max p r *
          PhysicalWaveSum.physicalQ h w ^ min e s := by
    calc
      _ ≤ max C' 0 * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p' *
          PhysicalWaveSum.physicalQ h w ^ e' := by
        gcongr
        exact le_max_left _ _
      _ ≤ max C' 0 * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ max p r *
          PhysicalWaveSum.physicalQ h w ^ min e s := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hl hp) (le_max_right _ _)
        · exact Real.rpow_le_rpow_of_exponent_ge hq0 hq he
        · exact Real.rpow_nonneg hq0.le _
        · positivity
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f w‖ + ‖iteratedFDeriv ℝ m g w‖ :=
      ResidualStability.norm_jet_add_le
        (CutStageEstimates.physicalSublevel_open hh hh1 qbig) J.smooth K.smooth hw m
    _ ≤ C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p *
          PhysicalWaveSum.physicalQ h w ^ e +
        D * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ r *
          PhysicalWaveSum.physicalQ h w ^ s := add_le_add (hb w hw ht hq) (hk w hw ht hq)
    _ ≤ _ := (add_le_add
      (hmono C p e (le_max_left _ _) (min_le_left _ _))
      (hmono D r s (le_max_right _ _) (min_le_right _ _))).trans_eq (by ring)

/-- A field with `PhysicalJets` has a one-sided smooth extension at each terminal point `(1, x)`
with `x₂ ≠ 0` whose endpoint root lies below `qbig`. -/
private theorem extension [CompleteSpace V] (J : PhysicalJets h qbig f)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : qbig ≤ 1)
    {x : ℝ^3} (hx : x 2 ≠ 0)
    (hqx : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) :=
  OffplaneJetExtensions.extension_of_powerLog_jets hh hh1 hqbig J.smooth J.bound hx hqx

end PhysicalJets

section MeanInputs

/-- The mean field of a mean input satisfies `PhysicalJets`. -/
private theorem mean_field_jets {h degree qbig : ℝ}
    (M : SelectedPhysicalStageBounds.MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) :
    PhysicalJets h qbig M.family.field := by
  apply PhysicalJets.of_power (M.field_smooth hh hh1 hq)
  intro m
  obtain ⟨C, _, hb⟩ := M.field_bound hh hh1 hq m
  exact ⟨C, h * M.alpha - PhysicalMeanJetBounds.loss degree m, fun w hw _ ↦ hb w hw⟩

/-- The angular field of a mean input satisfies `PhysicalJets`. This covers the mean-stream
potentials and the direct angular increments. -/
private theorem mean_angular_jets {h degree qbig : ℝ}
    (M : SelectedPhysicalStageBounds.MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) :
    PhysicalJets h qbig M.family.angularField := by
  apply PhysicalJets.of_power (M.angular_smooth hh hh1 hq)
  intro m
  obtain ⟨C, _, hb⟩ := M.angular_bound hh hh1 hq m
  exact ⟨C, h * M.alpha - PhysicalMeanJetBounds.loss degree m, fun w hw _ ↦ hb w hw⟩

end MeanInputs

section ExistingWaveInputs

variable {h qbig : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {I K : Type*}

/-- The vector field of initial or signed wave data satisfies `PhysicalJets`. -/
private theorem wave_vector_jets (W : PhysicalStageBounds.WaveData h D I K (Fin 3))
    (hh : 0 < h) (hh1 : h < 1 / 2) : PhysicalJets h qbig W.vector := by
  apply PhysicalJets.of_power ((W.vector_smooth hh hh1).mono inter_subset_left)
  intro m
  obtain ⟨C, _, hb⟩ := W.vector_bound hh hh1 m
  exact ⟨C, h * W.alpha - PhysicalClassBounds.physicalLoss h W.shift m,
    fun w hw _ ↦ hb w hw.1⟩

/-- A signed wave pressure satisfies the interior jet bounds. -/
private theorem wave_pressure_jets (W : PhysicalStageBounds.WaveData h D I K Unit)
    (hh : 0 < h) (hh1 : h < 1 / 2) : PhysicalJets h qbig W.pressure := by
  apply PhysicalJets.of_power ((W.pressure_smooth hh hh1).mono inter_subset_left)
  intro m
  obtain ⟨C, _, hb⟩ := W.pressure_bound hh hh1 m
  exact ⟨C, h * W.alpha - PhysicalClassBounds.physicalLoss h W.shift m,
    fun w hw _ ↦ hb w hw.1⟩

end ExistingWaveInputs

section InitialCorrections

open CorrectionInitialization.SelectedPrimary

/-- The potential correction at index zero, the initial wave potential plus the angular field of
the initial stream family, satisfies `PhysicalJets`. The slow-base gauge is not part of it. -/
private theorem initial_potential_jets (B N0 N : ℕ) (hN : 4 ≤ N)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    PhysicalJets h qbig
      (fun w ↦ InitialPhysicalData.potential B N0 w +
        (SelectedMeanPhysicalData.initialStreamFamily B N0 N).angularField w) := by
  have ht := mean_angular_jets
    (SelectedPhysicalStageBounds.initialTemporalInput B N0 N hN)
    outgoing.data.h_pos outgoing.data.h_lt_half hq
  have hr := mean_angular_jets
    (SelectedPhysicalStageBounds.initialRankInput B N0 N hN)
    outgoing.data.h_pos outgoing.data.h_lt_half hq
  apply ((wave_vector_jets (InitialPhysicalData.potentialWaveData B N0) outgoing.data.h_pos
    outgoing.data.h_lt_half).add
    (ht.add hr outgoing.data.h_pos outgoing.data.h_lt_half)
    outgoing.data.h_pos outgoing.data.h_lt_half).congr outgoing.data.h_pos outgoing.data.h_lt_half
  intro w _
  rw [SelectedMeanPhysicalData.initialStream_angularField]
  rfl

/-- The finite initial pressure correction retains the initial
wave pressure and the pressure mean. -/
private theorem initial_pressure_jets (B N0 N : ℕ) (hN : 4 ≤ N)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    PhysicalJets h qbig
      (fun w ↦ InitialPhysicalData.pressure B N0 w +
        (SelectedMeanPhysicalData.initialPressureFamily B N0 N).field w) :=
  (wave_pressure_jets (InitialPhysicalData.pressureWaveData B N0) outgoing.data.h_pos
    outgoing.data.h_lt_half).add
    (mean_field_jets (SelectedPhysicalStageBounds.initialPressureInput B N0 N hN)
      outgoing.data.h_pos outgoing.data.h_lt_half hq)
    outgoing.data.h_pos outgoing.data.h_lt_half

end InitialCorrections

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- `PhysicalJets` for the initialization and for every positive stage give the three endpoint
inputs of the candidate. Stage zero is the base gauge potential plus the initialization, and no
bound on the base gauge is required. -/
private theorem endpoints_of_bounds (upper : ℝ) (bandFloor : ℕ) {qbig : ℝ}
    (hqbig : qbig ≤ 1) {A V : ℕ → VelocityField} {P : ℕ → PressureField}
    {initial : VelocityField} {pInitial : PressureField}
    (hA0 : EqOn (A 0)
      (fun w ↦ TailGaugePotential.entranceAlignedPotential H v upper bandFloor w + initial w)
      (CutStageEstimates.physicalSublevel F.data.h qbig))
    (hP0 : EqOn (P 0)
      (fun w ↦ AnnularSlowBase.pressure H v upper bandFloor w + pInitial w)
      (CutStageEstimates.physicalSublevel F.data.h qbig))
    (Jinitial : PhysicalJets F.data.h qbig initial)
    (JpInitial : PhysicalJets F.data.h qbig pInitial)
    (JA : ∀ j, 1 ≤ j → PhysicalJets F.data.h qbig (A j))
    (JV : ∀ j, PhysicalJets F.data.h qbig (V j))
    (JP : ∀ j, 1 ≤ j → PhysicalJets F.data.h qbig (P j)) :
    SelectedEndpointInputs.EndpointInputs F.data.h qbig A V P := by
  constructor
  · intro x hx hqx j
    cases j with
    | zero =>
        have hx0 : x ≠ 0 := by intro he; exact hx (by simp [he])
        apply OffplaneJetExtensions.extension_of_eqOn_sublevel
          F.data.h_pos F.data.h_lt_half hA0 hx hqx
        exact OffplaneJetExtensions.extension_add
          (TailGaugePotential.entranceAlignedPotential_awayExtensions H v upper bandFloor x hx0)
          (Jinitial.extension F.data.h_pos F.data.h_lt_half hqbig hx hqx)
    | succ j =>
        exact (JA (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).extension
          F.data.h_pos F.data.h_lt_half hqbig hx hqx
  · intro x hx hqx j
    exact (JV j).extension F.data.h_pos F.data.h_lt_half hqbig hx hqx
  · intro x hx hqx j
    cases j with
    | zero =>
        apply OffplaneJetExtensions.extension_of_eqOn_sublevel
          F.data.h_pos F.data.h_lt_half hP0 hx hqx
        exact OffplaneJetExtensions.extension_add
          ⟨SlowBaseEndpoint.finalPressureNonzeroAxial H v upper bandFloor hx⟩
          (JpInitial.extension F.data.h_pos F.data.h_lt_half hqbig hx hqx)
    | succ j =>
        exact (JP (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).extension
          F.data.h_pos F.data.h_lt_half hqbig hx hqx

/-- Fields accepted by `GermCandidateAssembly`.  In particular
`stages j` may be a glued current-particular field plus signed and mean
corrections; there is no copy-family or potential-stage argument. -/
private theorem germ_stage_endpoints (upper : ℝ) (bandFloor : ℕ) {qbig : ℝ}
    (hqbig : qbig ≤ 1) (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData
      (LocalAngularDiagonal.localSlowDomain F.data.h qbig))
    (pInitial : PressureField) (pStages : ℕ → PressureField)
    (Jinitial : PhysicalJets F.data.h qbig initial)
    (Jstages : ∀ j, PhysicalJets F.data.h qbig (stages j))
    (JD : ∀ j, PhysicalJets F.data.h qbig (LocalAngularDiagonal.rawSeries D j))
    (JpInitial : PhysicalJets F.data.h qbig pInitial)
    (JpStages : ∀ j, PhysicalJets F.data.h qbig (pStages j)) :
    SelectedEndpointInputs.EndpointInputs F.data.h qbig
      (GermCandidateAssembly.potentialStages H v upper bandFloor initial stages)
      (LocalAngularDiagonal.rawSeries D)
      (MixedCandidateAssembly.pressureStages H v upper bandFloor pInitial pStages) := by
  apply endpoints_of_bounds H v upper bandFloor hqbig
    (fun _ _ ↦ rfl) (fun _ _ ↦ MixedCandidateAssembly.pressureStages_zero ..)
    Jinitial JpInitial ?_ JD ?_
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact Jstages j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => simpa only [MixedCandidateAssembly.pressureStages_succ] using JpStages j

end Base

section InitialChoice

open CorrectionInitialization.SelectedPrimary

/-- The mixed raw sequence has all endpoint inputs when the initialization agrees with the
initial wave and mean families on the physical sublevel. The positive stages are arbitrary
physical fields with interior jet bounds, such as the glued particular fields. -/
private theorem germ_stage_endpoints_of_initial (B N0 N : ℕ) (hN : 4 ≤ N)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N)
    (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig))
    (pInitial : PressureField) (pStages : ℕ → PressureField)
    (hInitial : EqOn initial
      (fun w ↦ InitialPhysicalData.potential B N0 w +
        (SelectedMeanPhysicalData.initialStreamFamily B N0 N).angularField w)
      (CutStageEstimates.physicalSublevel h qbig))
    (hDirect : EqOn (LocalAngularDiagonal.rawSeries D 0)
      (SelectedMeanPhysicalData.initialAngularFamily B N0 N).angularField
      (CutStageEstimates.physicalSublevel h qbig))
    (hPressure : EqOn pInitial
      (fun w ↦ InitialPhysicalData.pressure B N0 w +
        (SelectedMeanPhysicalData.initialPressureFamily B N0 N).field w)
      (CutStageEstimates.physicalSublevel h qbig))
    (Jstages : ∀ j, PhysicalJets h qbig (stages j))
    (Jdirect : ∀ j, 1 ≤ j → PhysicalJets h qbig (LocalAngularDiagonal.rawSeries D j))
    (JpStages : ∀ j, PhysicalJets h qbig (pStages j)) :
    SelectedEndpointInputs.EndpointInputs h qbig
      (GermCandidateAssembly.potentialStages certificate modulation upper B initial stages)
      (LocalAngularDiagonal.rawSeries D)
      (MixedCandidateAssembly.pressureStages certificate modulation upper B pInitial pStages) := by
  apply germ_stage_endpoints certificate modulation upper B (hq.trans (ChartScales.Q_le_one N))
    initial stages D pInitial pStages
    ((initial_potential_jets B N0 N hN hq).congr
      outgoing.data.h_pos outgoing.data.h_lt_half hInitial)
    Jstages ?_
    ((initial_pressure_jets B N0 N hN hq).congr
      outgoing.data.h_pos outgoing.data.h_lt_half hPressure) JpStages
  intro j
  cases j with
  | zero =>
      exact (mean_angular_jets (SelectedPhysicalStageBounds.initialAngularInput B N0 N hN)
        outgoing.data.h_pos outgoing.data.h_lt_half hq).congr
        outgoing.data.h_pos outgoing.data.h_lt_half hDirect
  | succ j => exact Jdirect (j + 1) (Nat.succ_le_succ (Nat.zero_le j))

/-- The version of `germ_stage_endpoints_of_initial` that takes the positive-stage estimates from
a `StageEstimates` record. -/
theorem germ_stage_endpoints_of_initial_estimates (B N0 N : ℕ) (hN : 4 ≤ N)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N)
    (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig))
    (pInitial : PressureField) (pStages : ℕ → PressureField)
    (E : MixedCandidateAssembly.StageEstimates h qbig
      (GermCandidateAssembly.potentialStages certificate modulation upper B initial stages)
      (LocalAngularDiagonal.rawSeries D)
      (MixedCandidateAssembly.pressureStages certificate modulation upper B pInitial pStages))
    (hInitial : EqOn initial
      (fun w ↦ InitialPhysicalData.potential B N0 w +
        (SelectedMeanPhysicalData.initialStreamFamily B N0 N).angularField w)
      (CutStageEstimates.physicalSublevel h qbig))
    (hDirect : EqOn (LocalAngularDiagonal.rawSeries D 0)
      (SelectedMeanPhysicalData.initialAngularFamily B N0 N).angularField
      (CutStageEstimates.physicalSublevel h qbig))
    (hPressure : EqOn pInitial
      (fun w ↦ InitialPhysicalData.pressure B N0 w +
        (SelectedMeanPhysicalData.initialPressureFamily B N0 N).field w)
      (CutStageEstimates.physicalSublevel h qbig)) :
    SelectedEndpointInputs.EndpointInputs h qbig
      (GermCandidateAssembly.potentialStages certificate modulation upper B initial stages)
      (LocalAngularDiagonal.rawSeries D)
      (MixedCandidateAssembly.pressureStages certificate modulation upper B pInitial pStages) := by
  apply germ_stage_endpoints_of_initial B N0 N hN hq initial stages D pInitial pStages
    hInitial hDirect hPressure
  · intro j
    exact PhysicalJets.of_rawStage (E.raw_bound 0) (Nat.succ_le_succ (Nat.zero_le j))
      ((E.smooth 0) (j + 1))
  · intro j hj
    exact PhysicalJets.of_rawStage (E.raw_bound 1) hj ((E.smooth 1) j)
  · intro j
    have hp := PhysicalJets.of_rawStage (E.raw_bound 2) (Nat.succ_le_succ (Nat.zero_le j))
      (E.smooth 2 (j + 1))
    change PhysicalJets h qbig
      (MixedCandidateAssembly.pressureStages certificate modulation upper B pInitial pStages
        (j + 1)) at hp
    simpa only [MixedCandidateAssembly.pressureStages_succ] using hp

end InitialChoice

end NavierStokes.GermEndpointInputs
