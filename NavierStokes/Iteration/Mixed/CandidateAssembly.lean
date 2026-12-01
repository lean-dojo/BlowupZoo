/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Mixed.Diagonal.Residual
import NavierStokes.Iteration.Mixed.Diagonal.Extensions
import NavierStokes.Iteration.Diagonal.LocalAngular

/-!
# Selecting a common schedule from finite-stage estimates

The summation lemma (Lemma 5.4), applied in Proposition 9.9, needs one
sequence of cutoff scales for all fields. That schedule is selected from the
raw increment estimates and the residual estimates of the finite uncut
prefixes, for the potential, the direct velocity and the pressure at once.
The pressure stages start from the final slow base pressure.

## Main definitions

* `StageEstimates`: raw estimates for the three components of the mixed construction.
* `pressureStages`: the base pressure with its initialization, then the stage differences.

## Main results

* `StageEstimates.exists_gapped_schedule`: one schedule with the three cut bounds, smooth sums, a
  residual with vanishing joint jets and `G j (a j) ≤ a (j + 1)` for a prescribed gap function `G`.
* `StageEstimates.exists_schedule`: the same schedule without gaps.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Steps 1 and 2: Lemma 5.4 with one sequence of scales for the
  potential, the azimuthal field and the pressure in (9.21).
-/

noncomputable section

namespace NavierStokes.MixedCandidateAssembly

open Set Filter ProblemStatement
open JointResidualLimits (OneSidedExtension)
open DiagonalResidual (JetRate)
open scoped Topology ContDiff

universe u

/-- Raw estimates for the three components of the mixed construction.
The component index selects both the field and its codomain: pressure is scalar,
whereas the potential and direct velocity are vector-valued. Losses, constants,
and logarithmic powers are separate for each component and the gain is shared.
The background and residual estimates concern finite prefixes. -/
structure StageEstimates (h qbig : ℝ) (A B : ℕ → VelocityField)
    (P : ℕ → PressureField) where
  /-- Every component stage is smooth on the physical sublevel set. -/
  smooth : ∀ c j, ContDiffOn ℝ ∞ (MixedDiagonalSchedule.family A B P c j)
    (CutStageEstimates.physicalSublevel h qbig)
  /-- The gain `g_j` of stage `j`, shared by the three components. -/
  gain : ℕ → ℝ
  /-- The initial stage gain is nonnegative. -/
  gain_zero : 0 ≤ gain 0
  /-- Every positive-index stage gain is positive. -/
  gain_pos : ∀ j, 1 ≤ j → 0 < gain j
  /-- The stage gains are nondecreasing. -/
  gain_mono : Monotone gain
  /-- The stage gains tend to infinity. -/
  gain_top : Tendsto gain atTop atTop
  /-- The derivative loss `ℓ_m` of each component. -/
  loss : MixedDiagonalSchedule.Component → ℕ → ℝ
  /-- The constant of each component at stage `j` and order `m`. -/
  constant : MixedDiagonalSchedule.Component → ℕ → ℕ → ℝ
  /-- The power of `1 + |log q|` of each component at stage `j` and order `m`. -/
  logPower : MixedDiagonalSchedule.Component → ℕ → ℕ → ℝ
  /-- Each component has the raw stage-jet bounds on the preterminal sublevel set. -/
  raw_bound : ∀ c, CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h)
    (MixedDiagonalSchedule.family A B P c) gain (loss c) (constant c) (logPower c)
    (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig)
  /-- The derivative loss of the finite background velocities. -/
  backgroundLoss : ℕ → ℝ
  /-- The derivative loss of the finite prefix residuals. -/
  residualLoss : ℕ → ℝ
  /-- Each finite uncut velocity prefix has endpoint rate `-backgroundLoss m`. -/
  finite_background : ∀ J m,
    JetRate (𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3))) (PhysicalWaveSum.physicalQ h)
      (MixedDiagonalResidual.uncutVelocity A B J) m (-backgroundLoss m)
  /-- The finite uncut residual has endpoint rate `gain J - residualLoss m`. -/
  finite_residual : ∀ J m,
    JetRate (𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3))) (PhysicalWaveSum.physicalQ h)
      (fun z ↦ navierStokesResidual (MixedDiagonalResidual.uncutVelocity A B J)
        (DiagonalJetBounds.uncutPrefix P (J + 1)) z.1 z.2) m (gain J - residualLoss m)

/-- The stage estimates yield one schedule, with first scale `a 0 ≥ lower` for any given `lower`
and with `G j (a j) ≤ a (j + 1)` for any given gap function `G`, with the three cut bounds,
smooth sums on the preterminal set and a residual with vanishing joint jets. -/
theorem StageEstimates.exists_gapped_schedule {h qbig : ℝ}
    {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : StageEstimates h qbig A B P) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ StrictMono a ∧
      Tendsto (fun j ↦ (a j : ℝ)) atTop atTop ∧
      (∀ j, 1 / (a j : ℝ) < qbig) ∧
      (∀ c, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) (MixedDiagonalSchedule.family A B P c)
        (fun j ↦ E.gain j / 2)
        (MixedDiagonalSchedule.commonLoss (E.loss 0) (E.loss 1) (E.loss 2))
        PhysicalWaveSum.preterminal) ∧
      (∀ c, ContDiffOn ℝ ∞
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
          (MixedDiagonalSchedule.family A B P c)) PhysicalWaveSum.preterminal) ∧
      JointResidualLimits.VanishingJointJets
        (MixedDiagonalResidual.residual (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ h) A B P) := by
  have hS : ∀ᶠ z in 𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : ℝ^3)),
      z ∈ PhysicalWaveSum.preterminal := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz.1
  exact MixedDiagonalResidual.exists_gapped_schedule_residual_zero hh hh1 hqbig
    PhysicalWaveSum.preterminal_open (Subset.refl _) hS
    (E.smooth 0) (E.smooth 1) (E.smooth 2)
    E.gain (E.loss 0) (E.loss 1) (E.loss 2) E.backgroundLoss E.residualLoss
    (E.constant 0) (E.constant 1) (E.constant 2)
    (E.logPower 0) (E.logPower 1) (E.logPower 2)
    (E.raw_bound 0) (E.raw_bound 1) (E.raw_bound 2)
    E.gain_zero E.gain_pos E.gain_mono E.gain_top E.finite_background E.finite_residual lower G

/-- The stage estimates yield one schedule, above any given lower index, with the three cut bounds,
smooth sums on the preterminal set and a residual with vanishing joint jets. -/
theorem StageEstimates.exists_schedule {h qbig : ℝ}
    {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : StageEstimates h qbig A B P) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) (lower : ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧ StrictMono a ∧
      Tendsto (fun j ↦ (a j : ℝ)) atTop atTop ∧
      (∀ j, 1 / (a j : ℝ) < qbig) ∧
      (∀ c, DiagonalJetBounds.CutStageBounds (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ h) (MixedDiagonalSchedule.family A B P c)
        (fun j ↦ E.gain j / 2)
        (MixedDiagonalSchedule.commonLoss (E.loss 0) (E.loss 1) (E.loss 2))
        PhysicalWaveSum.preterminal) ∧
      (∀ c, ContDiffOn ℝ ∞
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
          (MixedDiagonalSchedule.family A B P c)) PhysicalWaveSum.preterminal) ∧
      JointResidualLimits.VanishingJointJets
        (MixedDiagonalResidual.residual (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ h) A B P) := by
  obtain ⟨a, hal, hap, had, -, ham, hat, hrecip, hb, hs, hz⟩ :=
    E.exists_gapped_schedule hh hh1 hqbig lower fun _ _ ↦ 0
  exact ⟨a, hal, hap, had, ham, hat, hrecip, hb, hs, hz⟩

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- Pressure is recorded as the base plus its initialization
change, followed by the pressure differences of full correction stages. -/
noncomputable def pressureStages (upper : ℝ) (bandFloor : ℕ)
    (initial : PressureField) (stages : ℕ → PressureField) : ℕ → PressureField :=
  fun j w ↦ if j = 0 then AnnularSlowBase.pressure H v upper bandFloor w + initial w
    else stages (j - 1) w

/-- Stage zero of the pressure stages is the final slow base pressure plus the initial pressure. -/
theorem pressureStages_zero (upper : ℝ) (bandFloor : ℕ)
    (initial : PressureField) (stages : ℕ → PressureField) (w : SpaceTime) :
    pressureStages H v upper bandFloor initial stages 0 w =
      AnnularSlowBase.pressure H v upper bandFloor w + initial w := by rfl

/-- Stage `j + 1` of the pressure stages is the given stage `j`. -/
theorem pressureStages_succ (upper : ℝ) (bandFloor : ℕ)
    (initial : PressureField) (stages : ℕ → PressureField) (j : ℕ) :
    pressureStages H v upper bandFloor initial stages (j + 1) = stages j := by rfl

end Base

end NavierStokes.MixedCandidateAssembly
