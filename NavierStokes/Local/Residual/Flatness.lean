/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.Candidate.Assembly

/-!
# All quantitative residual orders for one diagonal schedule

The flat residual bound (3.4) of Theorem 3.1(iii) is proved as in Step 4 of
Proposition 9.9 (Section 9.5). The schedule is chosen once from the
finite-stage estimates and keeps the three cut bounds of Lemma 5.4. Those
bounds give, for every derivative order and every power of the physical
scale `q`, a jet rate for the uncut mixed residual at the singular point.
The choice of schedule comes before both quantifiers, so one schedule
serves all orders.

## Main definitions

* `AllResidualJetRates`: jet rates at every order and every power of `q`.
* `selectedEstimates`: the finite-stage estimates used for the choice.

## Main results

* `exists_schedule_all_jetRates`: one schedule has all residual jet rates.
* `selected_schedule`: one schedule with every residual order and no remaining
  assumption.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Steps 2 and 4: the flat residual (9.20) and the bound (3.4);
  Lemma 5.4.
-/

noncomputable section

namespace NavierStokes.LocalResidualFlatness

open Set Filter ProblemStatement DiagonalResidual MixedCandidateAssembly
open scoped Topology ContDiff

/-- All orders of quantitative flatness of the unlocalized mixed
Navier-Stokes residual at the singular spacetime point. -/
def AllResidualJetRates (h : ℝ) (A B : ℕ → VelocityField) (P : ℕ → PressureField)
    (a : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r →
    JetRate (𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3)))
      (PhysicalWaveSum.physicalQ h)
      (MixedDiagonalResidual.residual (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) A B P) m r

/-- The cut-stage bounds with gains `gain j / 2` give all residual jet rates for the schedule. -/
private theorem allResidualJetRates_of_cutBounds {h qbig : ℝ}
    {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : StageEstimates h qbig A B P) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) {a : ℕ → ℕ} (ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop)
    (hb : ∀ c, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (MixedDiagonalSchedule.family A B P c)
      (fun j ↦ E.gain j / 2)
      (MixedDiagonalSchedule.commonLoss (E.loss 0) (E.loss 1) (E.loss 2))
      PhysicalWaveSum.preterminal) : AllResidualJetRates h A B P a := by
  let U := PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig
  have hU : IsOpen U := PhysicalWaveSum.preterminal_open.inter
    (CutStageEstimates.physicalSublevel_open hh hh1 qbig)
  have hUp : U ⊆ PhysicalWaveSum.preterminal := inter_subset_left
  have hqzero := AnnularEndpoint.physicalQ_tendsto_zero hh hh1 (x := (0 : ℝ^3)) rfl
  have hlU : ∀ᶠ z in 𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3)), z ∈ U := by
    filter_upwards [self_mem_nhdsWithin, hqzero.eventually (gt_mem_nhds hqbig)] with z hz hqz
    exact ⟨hz.1, hz.1, hqz⟩
  have hlq : ∀ᶠ z in 𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3)),
      0 < PhysicalWaveSum.physicalQ h z ∧ PhysicalWaveSum.physicalQ h z ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      hqzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with z hz hqz
    exact ⟨PhysicalWaveSum.physicalQ_pos hh hh1 hz.1, hqz.le⟩
  -- Reserving half the gain for the cutoff losses still leaves an increasing,
  -- unbounded exponent for the final residual estimates.
  have hhalfmono : Monotone (fun j ↦ E.gain j / 2) :=
    E.gain_mono.div_const (by norm_num)
  have hhalftop : Tendsto (fun j ↦ E.gain j / 2) atTop atTop :=
    E.gain_top.atTop_div_const (by norm_num)
  have hqpos : ∀ z ∈ U, 0 < PhysicalWaveSum.physicalQ h z :=
    fun z hz ↦ PhysicalWaveSum.physicalQ_pos hh hh1 (hUp hz)
  have hq : ContDiffOn ℝ ∞ (PhysicalWaveSum.physicalQ h) U :=
    fun z hz ↦ (PhysicalWaveSum.physicalQ_smoothAt hh hh1 (hUp hz)).contDiffWithinAt
  have hres (J m : ℕ) :
      JetRate (𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3))) (PhysicalWaveSum.physicalQ h)
        (fun z ↦ navierStokesResidual (MixedDiagonalResidual.uncutVelocity A B J)
          (DiagonalJetBounds.uncutPrefix P (J + 1)) z.1 z.2)
        m (E.gain J / 2 - E.residualLoss m) := by
    have hn : 0 ≤ E.gain J := E.gain_zero.trans (E.gain_mono (Nat.zero_le J))
    exact (E.finite_residual J m).weaken hlq (by linarith)
  intro m r hr
  exact MixedDiagonalResidual.residual_jetRate ha hU hqpos hq
    (fun j ↦ ((E.smooth 0) j).mono inter_subset_right)
    (fun j ↦ ((E.smooth 1) j).mono inter_subset_right)
    (fun j ↦ ((E.smooth 2) j).mono inter_subset_right) hhalfmono hhalftop
    (fun j hj m hm z hz ↦ (hb MixedDiagonalSchedule.Component.potential) j hj m hm z hz.1)
    (fun j hj m hm z hz ↦ (hb MixedDiagonalSchedule.Component.direct) j hj m hm z hz.1)
    (fun j hj m hm z hz ↦ (hb MixedDiagonalSchedule.Component.pressure) j hj m hm z hz.1)
    hlU hqzero E.finite_background hres m r hr

/-- One schedule simultaneously has smooth sums, all three cut bounds,
vanishing endpoint jets, and every quantitative residual rate. -/
private theorem exists_schedule_all_jetRates {h qbig : ℝ}
    {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : StageEstimates h qbig A B P) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) :
    ∃ a : ℕ → ℕ,
      MixedCandidateWitness.SelectedSchedule h qbig A B P a ∧
      (∀ c, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) (MixedDiagonalSchedule.family A B P c)
        (fun j ↦ E.gain j / 2)
        (MixedDiagonalSchedule.commonLoss (E.loss 0) (E.loss 1) (E.loss 2))
        PhysicalWaveSum.preterminal) ∧
      AllResidualJetRates h A B P a := by
  obtain ⟨a, hal, hap, had, ham, hat, hrecip, hb, hs, hz⟩ := E.exists_schedule hh hh1 hqbig 1
  exact ⟨a, ⟨hal, hap, had, ham, hat, hrecip, hs, hz⟩, hb,
    allResidualJetRates_of_cutBounds E hh hh1 hqbig hat hb⟩

/-- The finite-stage estimates with the repository's fixed budget and
geometric threshold, before any schedule information is discarded. -/
def selectedEstimates :=
  SelectedCandidateAssembly.estimates SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry

/-- Closed all-order flatness for one common schedule. No raw-stage,
finite-stage, smoothness, or rate assumption remains. -/
theorem selected_schedule :
    ∃ a : ℕ → ℕ,
      MixedCandidateWitness.SelectedSchedule CorrectionInitialization.SelectedPrimary.h
        SelectedCandidateConstruction.selectedQbig SelectedCandidateAssembly.selectedPotentialStages
        SelectedCandidateAssembly.selectedDirectStages
            SelectedCandidateAssembly.selectedPressureStages a ∧
      (∀ c, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ CorrectionInitialization.SelectedPrimary.h)
        (MixedDiagonalSchedule.family SelectedCandidateAssembly.selectedPotentialStages
          SelectedCandidateAssembly.selectedDirectStages
              SelectedCandidateAssembly.selectedPressureStages c)
        (fun j ↦ selectedEstimates.gain j / 2)
        (MixedDiagonalSchedule.commonLoss (selectedEstimates.loss 0) (selectedEstimates.loss 1)
          (selectedEstimates.loss 2)) PhysicalWaveSum.preterminal) ∧
      AllResidualJetRates CorrectionInitialization.SelectedPrimary.h
        SelectedCandidateAssembly.selectedPotentialStages
            SelectedCandidateAssembly.selectedDirectStages
        SelectedCandidateAssembly.selectedPressureStages a :=
  exists_schedule_all_jetRates selectedEstimates
    CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
    CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
    (SelectedCandidateConstruction.qbig_pos _ _)

end NavierStokes.LocalResidualFlatness
