/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.Candidate.Assembly
import NavierStokes.R3
import NavierStokes.Local.Angular.Growth
import NavierStokes.Local.Residual.PotentialRebundle

/-!
# Endpoint extensions for every admissible diagonal schedule

Every result holds for any schedule accepted by the diagonal selection of
Proposition 9.9 (Section 9.5) and keeps that schedule as a parameter.
They give the one-sided endpoint extensions of Step 3 and the
zero divergence of the summed velocity. Keeping the schedule free lets
`local_theorem` choose one with the extra residual bounds of Step 4 without
losing these conclusions.

## Main definitions

* `Selected`: the schedule obligations for the selected stage fields.

## Main results

* `awayExtensions_of_schedule`, `selected_awayExtensions`: the three endpoint
  extensions for any admissible schedule.
* `mixed_divergence`: the mixed velocity `curl A + B e_θ` is divergence-free
  before time `1`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9: the divergence-free sum (9.21) of Step 2 and the one-sided
  extensions of Step 3.
-/

noncomputable section

namespace NavierStokes.LocalScheduleWitness

open Set Filter ProblemStatement SelectedCandidateAssembly
open CorrectionInitialization.SelectedPrimary
open JointResidualLimits (OneSidedExtension AwayExtensions)
open scoped Topology ContDiff

/-- The standard schedule obligations for the selected stage fields. -/
abbrev Selected (a : ℕ → ℕ) : Prop :=
  MixedCandidateWitness.SelectedSchedule h
    (SelectedCandidateConstruction.qbig SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold)
    selectedPotentialStages selectedDirectStages selectedPressureStages a

/-- Every admissible schedule preserves the three away-from-origin endpoint
extensions; no reselection of the supplied schedule occurs. -/
private theorem awayExtensions_of_schedule (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}
    (ha : MixedCandidateWitness.SelectedSchedule h (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) a) :
    AwayExtensions (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (potentialStages B N0 hN)) ∧
    AwayExtensions (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (directStages B N0 hN)) ∧
    AwayExtensions (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (pressureStages B N0 hN)) := by
  obtain ⟨_, hap, _, ham, hat, hgap, _, _⟩ := ha
  have hqbig := SelectedCandidateConstruction.qbig_pos B N0
  have ha0 : 0 < (a 0 : ℝ) := by exact_mod_cast hap 0
  have hamin (j : ℕ) : (a 0 : ℝ) ≤ (a j : ℝ) := by
    exact_mod_cast ham.monotone (Nat.zero_le j)
  have hA0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 →
      Nonempty (OneSidedExtension (potentialStages B N0 hN 0) x) := by
    intro x hx hxz
    exact MixedDiagonalExtensions.initial_add_extension outgoing.data.h_pos
      outgoing.data.h_lt_half hqbig (initialPotential_support B N0) hx hxz
      (Classical.choice (TailGaugePotential.entranceAlignedPotential_awayExtensions
        certificate modulation upper B x hx))
  have hP0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 →
      Nonempty (OneSidedExtension (pressureStages B N0 hN 0) x) := by
    intro x hx hxz
    exact MixedDiagonalExtensions.initial_add_extension outgoing.data.h_pos
      outgoing.data.h_lt_half hqbig (initialPressure_support B N0) hx hxz
      (Classical.choice ((SlowBaseEndpoint.final_fields_awayExtensions
        certificate modulation upper B).2 x hx))
  have hB0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 →
      Nonempty (OneSidedExtension (directStages B N0 hN 0) x) := by
    intro x hx hxz
    exact MixedDiagonalExtensions.extension_of_eventually_zero
      ((directStages_support B N0 hN 0).eventually_zero outgoing.data.h_pos
        outgoing.data.h_lt_half hqbig hx hxz)
  have hAsupport (j : ℕ) (hj : j ≠ 0) :
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (potentialStages B N0 hN j) := by
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact positivePotential_support B N0 hN j
  have hPsupport (j : ℕ) (hj : j ≠ 0) :
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (pressureStages B N0 hN j) := by
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact positivePressure_support B N0 hN j
  exact ⟨MixedDiagonalExtensions.diagonal_awayExtensions_local outgoing.data.h_pos
      outgoing.data.h_lt_half hqbig hat ha0 hamin (hgap 0) hAsupport hA0
      (endpoints B N0 hN).potential,
    MixedDiagonalExtensions.diagonal_awayExtensions_local outgoing.data.h_pos
      outgoing.data.h_lt_half hqbig hat ha0 hamin (hgap 0)
      (fun j _ ↦ directStages_support B N0 hN j) hB0 (endpoints B N0 hN).direct,
    MixedDiagonalExtensions.diagonal_awayExtensions_local outgoing.data.h_pos
      outgoing.data.h_lt_half hqbig hat ha0 hamin (hgap 0) hPsupport hP0
      (endpoints B N0 hN).pressure⟩

/-- The three endpoint extensions for any schedule of the selected stages. -/
theorem selected_awayExtensions {a : ℕ → ℕ} (ha : Selected a) :
    AwayExtensions (LocalAngularGrowth.selectedPotential a) ∧
      AwayExtensions (LocalAngularGrowth.selectedDirect a) ∧
      AwayExtensions (LocalPotentialRebundle.pressure a) :=
  awayExtensions_of_schedule SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry ha

/-- The direct angular diagonal sum is divergence-free before time `1`. -/
private theorem directSum_divergence {a : ℕ → ℕ} (ha : Selected a)
    {w : SpaceTime} (ht : w.1 < 1) :
    spatialDivergence (LocalAngularGrowth.selectedDirect a) w.1 w.2 = 0 := by
  obtain ⟨_, hap, _, ham, hat, hgap, _, _⟩ := ha
  have ha0 : 0 < (a 0 : ℝ) := by exact_mod_cast hap 0
  have hamin (j : ℕ) : (a 0 : ℝ) ≤ (a j : ℝ) := by
    exact_mod_cast ham.monotone (Nat.zero_le j)
  exact LocalAngularDiagonal.angularSum_divergence outgoing.data.h_pos
    outgoing.data.h_lt_half
    (directData SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
          SelectedCandidateConstruction.selectedThreshold_geometry)
    hat ha0 hamin (hgap 0) ht

/-- The mixed velocity `curl A + B e_θ` is divergence-free before time `1`. -/
theorem mixed_divergence {a : ℕ → ℕ} (ha : Selected a)
    {w : SpaceTime} (ht : w.1 < 1) :
    spatialDivergence
      (fun y ↦ SpatialCurl.spatialCurl (LocalAngularGrowth.selectedPotential a) y +
        LocalAngularGrowth.selectedDirect a y) w.1 w.2 = 0 := by
  have hs := ha.2.2.2.2.2.2.1
  have hA : ContDiffAt ℝ ∞ (LocalAngularGrowth.selectedPotential a) w :=
    (hs MixedDiagonalSchedule.Component.potential).contDiffAt
      (PhysicalWaveSum.preterminal_open.mem_nhds ht)
  have hB : ContDiffAt ℝ ∞ (LocalAngularGrowth.selectedDirect a) w :=
    (hs MixedDiagonalSchedule.Component.direct).contDiffAt
      (PhysicalWaveSum.preterminal_open.mem_nhds ht)
  have hc := SpatialCurl.contDiffAt_spatialCurl hA (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  rw [MixedPeriodicAssembly.spatialDivergence_add
    ((hc.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    ((hB.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)),
    SpatialCurl.spatialDivergence_spatialCurl _ _ _
      ((hA.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)),
    directSum_divergence ha ht, add_zero]

end NavierStokes.LocalScheduleWitness
