/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveCutoffBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.PhysicalWaveStageClosure
public import Euler.Torus.Induction.StepNumericalBudgets

/-!
# The frequency cutoff of a step: constants fixed before the schedule

Every step truncates its approximate solution with one bump function, so the same constants serve
all steps. `TorusEuler.exists_inductiveCutoffBudget` gives `C ≥ 0` and `K depth ≥ 0` such that every
expansion of depth at least two with the properties
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties` has, at every `Λ ≥ 1`, a
truncation with cutoff bounds for `C` and `K depth`. The bounds are
`TorusEuler.TruncatedChildStage.CutoffBounds`. `Euler.Torus.Induction.UniformStageEstimates` enters
`K` in the table of costs, and `Euler.Torus.Induction.MeasuredStageReadout` uses
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties.cutoff_error_of_stepBudget` to
bound the truncation error at `Λ = λ^5`.

## Motivation

Proposition 5.11 of the paper cuts the approximate solution `V` of a step off in frequency and
bounds the new velocity, its residual and its pressure, with constants that depend on the depth
`P` of the expansion. The induction of Theorem 7.1 applies it at every step, at a depth that
grows along the schedule. Can the constants be fixed once, before the schedule is chosen? And is
the truncation error then small on the scale of the next frequency, as (7.12) in item 4 of
Subsection 7.2 says? This module answers both for the cutoff `Λ_j = λ_j^5` of (1.14). The answer
is used to build the new velocity `U_j` of every step.

## The idea

The cutoff is one fixed smooth function of the frequency, equal to one on the unit ball and to
zero outside the ball of radius two, dilated by `Λ`. For it the bounds (5.56) of Proposition
5.11 hold with one constant `C` in front of `‖R_V‖_{C^{1,1/2}}`, the same at every depth, and
with a constant `K(P)` in front of the truncation error that depends on the depth alone; it is
the constant `C_{2,P}` of the paper. The first statement chooses these constants and records
that the approximate solution of the finite expansion, over any parent and at any depth at
least two, has a truncation with these bounds.

The schedule enters in the second statement. The truncation error of (5.55) is
`ε_Λ = Λ^{2-P} (1 + ‖V‖_{C^{P,1/2}})²`. With `Λ = λ^5`, the bound
`1 + ‖V‖_{C^{P,1/2}} ≤ 3 λ^{2(P+1)}` of item 4 and a tail constant at most the parent frequency
`μ`, the product of the constant and the error is at most `9 μ λ^{5(2-P) + 4(P+1)}`. The depth
`P = 6 K_{j+1}` of (7.2) makes this at most `λ_{j+1}^{-5}`.

## Main results

* **family** `TorusEuler.exists_inductiveCutoffBudget`: there are `C ≥ 0` and numbers
  `K depth ≥ 0` such that, for every parent geometry, every approximate solution of the finite
  expansion at a depth at least two that has the properties of Lemma 5.8, and every `Λ ≥ 1`,
  there is a truncation at `Λ` with the bounds of Proposition 5.11 with the constants `C` and
  `K depth`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties.cutoff_error_of_stepBudget`:
  for every schedule and every index `i` at which the numerical inequalities of a step hold, if
  `1 + ‖V(t)‖_{C^{P,1/2}} ≤ 3 λ_{i+1}^{2(P+1)}` on `[0, T]` at the depth `P` of the step, then
  the tail constant of the step times the truncation error at `Λ = λ_{i+1}^5` is at most
  `λ_{i+2}^{-5}` on `[0, T]`.

## Relations

The constants come from `TorusEuler.TruncatedChildStage.exists_cutoffBounds`
(`Euler.Torus.Induction.TruncatedChildStage`), applied to the bump function
`TorusEuler.dyadicMultiplierCutoff` (`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`). The
truncation exists by
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties.nonempty_cutoffStage`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`). The second statement is
`TorusEuler.frequencySchedule_truncation_error_budget`
(`Euler.Torus.Fourier.TruncatedParentResidual`) at the frequencies of the schedule, with the
inequalities of `TorusEuler.InductiveEulerParameters.StepNumericalBudget`
(`Euler.Torus.Induction.StepNumericalBudgets`).

`Euler.Torus.Induction.UniformStageEstimates` takes the constants of
`exists_inductiveCutoffBudget` into the table of costs from which the schedule is chosen, and
`Euler.Torus.Induction.MeasuredStageReadout` uses `cutoff_error_of_stepBudget` for the stage of
every step.

## What stays open

The size bound for `V` at the depth of the step is a hypothesis here. It is proved in
`Euler.Torus.Induction.StageVelocityBounds`. The inequalities of the step are hypotheses too:
`TorusEuler.InductiveEulerParameters.stepNumericalBudget_of_threshold` proves them for the
schedule with a large first frequency. The constants `C` and `K depth` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

open HierarchyTwistedProfile

/-- The fixed real dyadic cutoff gives one residual and pressure constant
and depth-dependent tail constants for all physical stages. The statement: there are `C ≥ 0` and
`K depth ≥ 0` such that for every parent geometry on `[0, T]`, every approximate solution `b` of
the finite expansion at a depth at least two with its properties (smooth, periodic, odd,
divergence free, with the approximate equation), and every `Λ ≥ 1`, there is a truncation `s`
of the velocity and the residual of `b` at the frequency `Λ` that satisfies
`s.CutoffBounds (b.potential properties) depth C (K depth)`: the bounds of Proposition 5.11 for
the Fourier tails, the residual and the pressure. The constants are chosen before the schedule
of frequencies, so they can enter the table from which the schedule is built. The proof takes
the constants of `TruncatedChildStage.exists_cutoffBounds` for the fixed bump function, chooses
`K depth` for each depth, and truncates with `nonempty_cutoffStage`. -/
theorem exists_inductiveCutoffBudget :
    ∃ (C : ℝ) (K : ℕ → ℝ), 0 ≤ C ∧ (∀ depth, 0 ≤ K depth) ∧
      ∀ {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {q : Pressure}
        {hT : 0 < T} {d : ParentGeometry hT U X k} {depth : ℕ}
        (b : PhysicalApproximationData d q depth) (properties : PhysicalApproximationProperties b)
        {Λ : ℝ}, 2 ≤ depth → 1 ≤ Λ →
        ∃ s : TruncatedChildStage T Λ dyadicMultiplierCutoff b.velocity b.residual,
          s.CutoffBounds (b.potential properties) depth C (K depth) := by
  classical
  obtain ⟨C, hC, hCutoff⟩ := TruncatedChildStage.exists_cutoffBounds
    (fun ξ h => dyadicMultiplierCutoff_zero ξ h.le) dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit
  let K (depth : ℕ) : ℝ := if h : 2 ≤ depth then (hCutoff depth h).choose else 0
  have hK (depth : ℕ) : 0 ≤ K depth := by
    by_cases h : 2 ≤ depth
    · simp only [K, dite_eq_left h]
      exact (hCutoff depth h).choose_spec.1
    · simp [K, h]
  refine ⟨C, K, hC, hK, ?_⟩
  intro T k U X q hT d depth b properties Λ hDepth hΛ
  obtain ⟨s⟩ := properties.nonempty_cutoffStage dyadicMultiplierCutoff.neg Λ
  refine ⟨s, ?_⟩
  simp only [K, dite_eq_left hDepth]
  exact (hCutoff depth hDepth).choose_spec.2 hT hΛ s (b.potential properties)
    properties.velocity_smooth properties.residual_smooth properties.divergence_free
    properties.momentum_of_potential

namespace HierarchyTwistedProfile.PhysicalApproximationProperties

variable {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {q : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : InductiveEulerParameters} {i : ℕ}
  {b : PhysicalApproximationData d q (P.stepDepth i)}
  {ι : Type*} {cost : InductiveEulerParameters.StepCosts ι} {a p r absolutePower : ℕ} {C : ℝ}
  {ψ : Vec3 → ℝ}

/-- At the scheduled cutoff radius, the physical truncation error is
absorbed by the fifth inverse power of the following frequency. Let the inequalities of step
`i` hold for the schedule `P` and the table `cost`, let `b` be an approximate solution at the
depth `P.stepDepth i` with its properties, and let `s` be a truncation of it at the frequency
`P.frequency (i + 1) ^ 5`. If `1 + ‖V(t)‖` is at most
`3 * P.frequency (i + 1) ^ (2 * (P.stepDepth i + 1))` on `[0, T]`, in the `C^{P,1/2}` norm at the
depth of the step, then on `[0, T]` the tail constant `cost.cutoffTail` of the step times the
truncation error of `s` is at most `P.frequency (i + 2) ^ (-5)`. This is (7.12); it makes the
Fourier tail of the step small enough for the residual, the flow and the increments of the new
velocity. The proof bounds the tail constant by the parent frequency and applies
`frequencySchedule_truncation_error_budget`. -/
theorem cutoff_error_of_stepBudget (properties : PhysicalApproximationProperties b)
    (num : P.StepNumericalBudget i a p r absolutePower C cost)
    (s : TruncatedChildStage T (P.frequency (i + 1) ^ 5) ψ b.velocity b.residual)
    (hSize : ∀ t ∈ Icc 0 T, 1 + spatialHolderHalfNorm (P.stepDepth i) (b.velocity t) ≤
      3 * P.frequency (i + 1) ^ (2 * (P.stepDepth i + 1))) :
    ∀ t ∈ Icc 0 T, cost.cutoffTail (P.stepDepth i) * s.truncationError (P.stepDepth i) t ≤
      P.frequency (i + 2) ^ (-5 : ℝ) := by
  intro t ht
  have hSlice : ContDiff ℝ ∞ (b.velocity t) :=
    contDiffOn_univ.mp (properties.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hV := spatialHolderHalf_of_contDiff_periodic hSlice (properties.periodic t ht).1 (P.stepDepth i)
  have hNorm : 0 ≤ spatialHolderHalfNorm (P.stepDepth i) (b.velocity t) :=
    (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hV (Nat.zero_le _) 0)
  have hf : 0 < P.frequency (i + 1) := zero_lt_two.trans_le num.child_ge_two
  have hErr : 0 ≤ s.truncationError (P.stepDepth i) t := by
    unfold TruncatedChildStage.truncationError
    positivity
  refine (mul_le_mul_of_nonneg_right num.cutoff_tail_le hErr).trans ?_
  have hVsize := hSize t ht
  unfold TruncatedChildStage.truncationError
  rw [P.frequency_step (i + 1), P.frequency_step i]
  rw [P.frequency_step i] at hVsize
  exact frequencySchedule_truncation_error_budget num.parent_ge_two P.exponentParameter_ge hNorm hVsize

end HierarchyTwistedProfile.PhysicalApproximationProperties

end TorusEuler
