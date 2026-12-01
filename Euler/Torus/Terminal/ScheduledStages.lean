/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledStages.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.ScheduledConstruction
public import Euler.Torus.Terminal.StageTimeBounds

/-!
# The stages of a scheduled construction as the truncated fields of its steps

Stage `n + 2` of a scheduled construction is the Fourier cutoff that step `n` builds.
`TorusEuler.ScheduledEulerConstruction.terminalTimeStep_of_selectedCutoffs`: if
`StageTimeBounds q ψ (n + 1)` for the parent gives, for large `n`, the bounds of time order `q + 1`
for the cutoff of step `n` and for its increment, then the stages satisfy `TerminalTimeStep`. The
increment is the mean correction of the step plus the truncation difference, by
`TorusEuler.ScheduledEulerConstruction.selectedStep_increment_eq`.
`Euler.Torus.Terminal.StageFromGraph` proves the two hypotheses from the bounds before the
truncation.

## Motivation

The two lemmas of the auxiliary note on terminal smoothness (Lemmas 1.2 and 1.3) are statements
about the sequence of stages: the velocities `U_j`, their residuals `R_j` and the oscillations
`O_j`. The estimates of one step are proved for the fields that the step builds: the approximate
solution `V`, its mean correction and its Fourier cutoff. How do the two match? This module
identifies the stage with the cutoff of the step that built it, writes the increment
`U_j - U_{j-1} - O_j` as the mean correction plus the truncation difference, as the note does in
its paragraph on the truncation difference in Section 2, and turns estimates for the cutoffs of
the steps into the step of the induction on the time order. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

A scheduled construction keeps, for every step, the fields behind its cutoff, and its sequence of
stages is made of these cutoffs. So the stage `n + 2` is the cutoff of step `n` by construction.
The approximate solution of the step is `V = U_{j-1} + O_j + W̄`, the parent plus the oscillatory
part of the expansion plus the mean correction, and `U_j = S_Λ V` with the Fourier cutoff `S_Λ`.
Hence `U_j - U_{j-1} - O_j = W̄ + (S_Λ V - V)`. The cutoff frequency of a step is stored as a power
of the parent frequency. The recurrence of the schedule, `λ_j = λ_{j-1}^{K_j}`, shows that it is
`Λ_j = λ_j⁵`, and the symbol is the fixed one, so the estimates for the cutoff with these
parameters apply. A property of the stage `n + 2` for all large `n` is a property of all large
stages, by a shift of the index.

## Main results

* **family** `TorusEuler.ScheduledEulerConstruction.selectedStep_increment_eq`: for every
  scheduled construction and every step `n`, the increment of the stage `n + 2` minus its
  oscillation equals the mean correction of the step plus the difference between the cutoff
  velocity and the approximate velocity.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_selectedDyadicCutoff`: the cutoff of
  step `n` is a `TruncatedChildStage` on the slab of the stage `n + 2`, with cutoff frequency
  `λ_{n+2}⁵` and the symbol `dyadicMultiplierCutoff`, of the approximate velocity and residual of
  the step, and it has the velocity and the residual of the stored cutoff.
* **family** `TorusEuler.ScheduledEulerConstruction.terminalTimeStep_of_selectedCutoffs`: assume
  that for all `q` and `ψ` there is `Ψ` such that, for all large `n`, the time bounds
  `StageTimeBounds q ψ (n + 1)` of the parent imply the bounds of time order `q + 1` with exponent
  `Ψ` for the velocity and the residual of the cutoff of step `n`; and that for all `q`, `m`, `ψ`
  and all large `n` the same time bounds imply that the time derivative of order `q + 1` of the
  mean correction plus the truncation difference is at most `λ_{n+2}⁻¹` in `C^{m,1/2}` at every
  time of the slab. Then the sequence of stages satisfies `TerminalTimeStep`.

## Relations

The identities come from `TorusEuler.ScheduledEulerConstruction.stage_velocity_eq`,
`TorusEuler.ScheduledEulerConstruction.stage_residual_eq` and
`TorusEuler.ScheduledEulerConstruction.stage_oscillation_eq`
(`Euler.Torus.Induction.ScheduledConstruction`) and from the splitting of the approximate
velocity, `PhysicalApproximationData.velocity_eq_parent_add_oscillation_add_mean` in
the namespace `TorusEuler.HierarchyTwistedProfile` (`Euler.Torus.Hierarchy.PhysicalApproximation`).
The step of the induction is `TorusEuler.InductiveEulerStages.TerminalTimeStep`
(`Euler.Torus.Terminal.StageTimeBounds`). `exists_selectedDyadicCutoff` and
`terminalTimeStep_of_selectedCutoffs` are used by
`TorusEuler.ScheduledEulerConstruction.exists_terminalCutoffCosts`
(`Euler.Torus.Terminal.StageFromGraph`), which proves the two hypotheses from the bounds before
the truncation. The three identities are used in `Euler.Torus.Terminal.ScheduledNormContinuity`.

## What stays open

Nothing is estimated here. The two hypotheses of `terminalTimeStep_of_selectedCutoffs` are the
analytic content of the induction on the time order, and `exists_terminalCutoffCosts` supplies
them. The identification concerns the stages from the third on: the stationary shear and the
first wave are not cutoffs of later steps.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler.ScheduledEulerConstruction

noncomputable section

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P)

local notation "tower" => c.construction.stages

/-- The velocity of the stage `n + 2` of the sequence of stages is the velocity of the Fourier
cutoff that step `n` of the scheduled construction stores. -/
theorem selectedStep_velocity_eq (n : ℕ) :
    (tower).velocity (n + 2) = (c.selectedStep n).stage.cutoff.velocity :=
  c.stage_velocity_eq n

/-- The residual of the stage `n + 2` of the sequence of stages is the residual of the Fourier
cutoff that step `n` of the scheduled construction stores. -/
theorem selectedStep_residual_eq (n : ℕ) :
    (tower).residual (n + 2) = (c.selectedStep n).stage.cutoff.residual :=
  c.stage_residual_eq n

/-- The correction whose mixed derivatives enter the limit is exactly the
uncut mean plus the cutoff tail from the same step.

For every scheduled construction and every step `n`, at all times and points: the velocity of
the stage `n + 2` minus the velocity of the stage `n + 1` minus the oscillation of the stage
`n + 2` equals the mean correction of the step plus the difference between the velocity of its
Fourier cutoff and its approximate velocity. In the notation of the auxiliary note this is
`U_j - U_{j-1} - O_j = W̄ + v_Λ`.

The bound of Lemma 1.2 of the note is proved for the right side, and this identity carries it to
the stages. The proof uses that the stage is the cutoff and that the approximate velocity is the
parent plus the oscillation plus the mean correction. -/
theorem selectedStep_increment_eq (n : ℕ) :
    (fun t x => (tower).velocity (n + 2) t x - (tower).velocity (n + 1) t x -
      (tower).oscillation (n + 2) t x) =
      (fun t x => (c.selectedStep n).selected.approximation.meanCorrection t x +
        ((c.selectedStep n).stage.cutoff.velocity t x - (c.selectedStep n).selected.approximation.velocity t x)) := by
  rw [c.selectedStep_velocity_eq n, c.stage_oscillation_eq n]
  funext t x
  have h := congrFun (congrFun
    (c.selectedStep n).selected.approximation.velocity_eq_parent_add_oscillation_add_mean t) x
  change (c.selectedStep n).selected.approximation.velocity t x =
    (tower).velocity (n + 1) t x + (c.selectedStep n).selected.approximation.oscillation t x +
      (c.selectedStep n).selected.approximation.meanCorrection t x at h
  rw [h]
  abel

/-- The cutoff of a selected step has the exact symbol and scale used in
the mixed-time cutoff estimates.

For every scheduled construction and every step `n` there is a `TruncatedChildStage` on the time
slab of the stage `n + 2`, with the cutoff frequency `λ_{n+2}⁵` and the symbol
`dyadicMultiplierCutoff`, of the approximate velocity and the approximate residual of the step,
whose velocity and residual are those of the cutoff that the step stores.

The time estimates for a Fourier cutoff are stated for a cutoff with these two parameters, and
this theorem makes them apply to the stages. The step stores its cutoff frequency as the fifth
power of a power of the parent frequency; the proof rewrites it with the recurrence
`λ_{n+2} = λ_{n+1}^{K}` of the schedule and uses that the stored symbol is the fixed one. -/
theorem exists_selectedDyadicCutoff (n : ℕ) :
    let d := c.selectedStep n
    ∃ s : TruncatedChildStage ((tower).slab (n + 2)) (P.frequency (n + 2) ^ 5) dyadicMultiplierCutoff
      d.selected.approximation.velocity d.selected.approximation.residual,
      s.velocity = d.stage.cutoff.velocity ∧ s.residual = d.stage.cutoff.residual := by
  intro d
  let R := (P.frequency (n + 1) ^ frequencyExponent P.exponentParameter (P.order (n + 2))) ^ (5 : ℕ)
  have h (Λ : ℝ) (ψ : Vec3 → ℝ) (hΛ : R = Λ) (hψ : d.stage.symbol = ψ) :
      ∃ s : TruncatedChildStage ((tower).slab (n + 2)) Λ ψ
        d.selected.approximation.velocity d.selected.approximation.residual,
        s.velocity = d.stage.cutoff.velocity ∧ s.residual = d.stage.cutoff.residual := by
    subst Λ
    subst ψ
    exact ⟨d.stage.cutoff, rfl, rfl⟩
  exact h _ _ (congrArg (fun x : ℝ => x ^ (5 : ℕ)) (P.frequency_step (n + 1)).symm) d.cutoff_symbol

private theorem eventually_of_succ {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n + 1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨n₀ + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n => exact hn₀ n (by omega)

/-- A fixed-order auxiliary estimate for the later physical steps gives
the time-order induction on the sequence of actual cutoffs.

Let `c` be a scheduled construction. Assume (`time`) that for all `q` and `ψ` there is `Ψ` such
that for all large `n`: if the stage `n + 1` satisfies `StageTimeBounds q ψ (n + 1)`, then on the
slab of the stage `n + 2` the time derivatives of order at most `q + 1` of the velocity of the
cutoff of step `n` are at most `λ_{n+2}^Ψ`, and those of its residual at most `λ_{n+3}^(-5/2)`.
Assume (`increment`) that for all `q`, `m`, `ψ` and all large `n`, under the same hypothesis on the
stage `n + 1`, the time derivative of order `q + 1` of the mean correction plus the truncation
difference of step `n` is in `C^{m,1/2}` with norm at most `λ_{n+2}⁻¹` at every time of the slab.
Then the sequence of stages satisfies `TerminalTimeStep`.

This is the form in which the estimates of one step enter the induction on the time order of the
auxiliary note. The proof replaces the cutoff by the stage and the sum by the increment of the
stages, and shifts the index by one. -/
theorem terminalTimeStep_of_selectedCutoffs
    (time : ∀ q ψ, ∃ Ψ : ℕ, ∀ᶠ n in atTop, (tower).StageTimeBounds q ψ (n + 1) →
      let s := (c.selectedStep n).stage.cutoff
      ∀ i ≤ q + 1, ∀ t ∈ Icc 0 ((tower).slab (n + 2)), ∀ x,
        ‖slabTimeJet 0 ((tower).slab (n + 2)) i s.velocity t x‖ ≤ P.frequency (n + 2) ^ Ψ ∧
        ‖slabTimeJet 0 ((tower).slab (n + 2)) i s.residual t x‖ ≤
          P.frequency (n + 3) ^ (-(5 / 2) : ℝ))
    (increment : ∀ q m ψ, ∀ᶠ n in atTop, (tower).StageTimeBounds q ψ (n + 1) →
      ∀ t ∈ Icc 0 ((tower).slab (n + 2)),
        let d := c.selectedStep n
        let v := slabTimeJet 0 ((tower).slab (n + 2)) (q + 1)
          (fun r x => d.selected.approximation.meanCorrection r x +
            (d.stage.cutoff.velocity r x - d.selected.approximation.velocity r x)) t
        SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (P.frequency (n + 2))⁻¹) :
    (tower).TerminalTimeStep := by
  constructor
  · intro q ψ
    obtain ⟨Ψ, h⟩ := time q ψ
    refine ⟨Ψ, eventually_of_succ (h.mono fun n hn hp => ?_)⟩
    intro i hi t ht x
    rw [c.selectedStep_velocity_eq n, c.selectedStep_residual_eq n]
    exact hn hp i hi t ht x
  · intro q m ψ
    refine eventually_of_succ ((increment q m ψ).mono fun n hn hp t ht => ?_)
    rw [c.selectedStep_increment_eq n]
    exact hn hp t ht

end

end TorusEuler.ScheduledEulerConstruction
