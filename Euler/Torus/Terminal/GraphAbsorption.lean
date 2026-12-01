/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalGraphAbsorption.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.StageFromGraph

/-!
# Absorbing the powers of the parent frequency

The time estimates of a step carry a power `μ^B` of the frequency of the parent in front of the
right powers of the new frequency `λ`.
`TorusEuler.ScheduledEulerConstruction.terminalGraphStep_of_parentPowers` absorbs it: if for all `q`
and `A` some `B` gives these bounds at the order `q + 1`, at all large steps whose parent satisfies
`StageTimeBounds q A`, then `TerminalGraphStep` holds. Any fixed power `μ^B` is eventually at most
`λ`, because the exponents of the schedule tend to infinity.
`Euler.Torus.Terminal.AuxiliaryTerminalSmoothness` applies it.

## Motivation

The time estimates for one step bound the approximate solution `V`, its residual `R_V` and the
mean part `W̄` of the correction by the right powers of the new frequency `λ`, but with a factor
`μ^B` in front, where `μ` is the frequency of the parent and `B` depends on the time order. The
auxiliary note calls such a factor an old-parent polynomial and removes it in the bounds (2.4)
and (2.5) of its Section 2, because `λ = μ^K` with exponents `K` that tend to infinity along the
schedule. This module carries out that removal. Its conclusion is the form of (2.4) and (2.5)
that the frequency cutoff needs in the proof of the auxiliary theorem on terminal smoothness.

## The idea

For fixed `B` and `ε > 0`, any constant times `μ^B` is at most `λ^ε` for all large steps,
since `λ = μ^K` and `K → ∞`. With `ε = 1` the factor `μ^B` in the bounds for `V` and `R_V` costs
one more power of `λ`, which is added to the exponent. With `ε = 3/2` and the constant `2`, the
bound `μ^B λ^(-5/2)` for the mean part becomes `λ^(-1) / 2`. So the loss of the mean part is
absorbed by the gap between `λ^(-5/2)` and `λ^(-1)`.

## Main results

* **definition** `ScheduledEulerConstruction.PolynomialApproximationTimeBounds`: at step `n`, for
  all `i ≤ q` and all times of the slab, `‖∂ₜⁱV‖ ≤ μ^B λ^(2(m+1)+2q)` in `C^{m,1/2}` for every `m`
  up to the depth of the step, and `‖∂ₜⁱR_V‖ ≤ μ^B λ^(2(q+2)) λ₊^(-4)` in `C^{1,1/2}`, where `λ₊`
  is the next frequency.
* **definition** `ScheduledEulerConstruction.PolynomialMeanTimeBound`: at step `n`, the time
  derivative of order `q` of the mean part is in `C^{m,1/2}` with norm at most `μ^B λ^(-5/2)`.
* **family** `ScheduledEulerConstruction.terminalGraphStep_of_parentPowers`: for every scheduled
  construction, if for all `q` and `A` there is `B` such that for all large `n` the bounds
  `StageTimeBounds q A` of the parent imply `PolynomialApproximationTimeBounds (q + 1) B n`, and
  the same holds for `PolynomialMeanTimeBound (q + 1) m B n` for every `m`, then the construction
  satisfies `TerminalGraphStep`: the bounds (2.5) of the note at the time order `q + 1` with the
  exponent `2(q+1)+5`, and its bound (2.4), `‖∂ₜ^(q+1) W̄‖ ≤ λ^(-1)/2` in `C^{m,1/2}`.

## Relations

The absorption is `InductiveEulerParameters.eventually_parentPolynomial_le_child_rpow`
(`Euler.Torus.Terminal.ScheduleCosts`). The target `ScheduledEulerConstruction.TerminalGraphStep`
and its two parts `ApproximationTimeBounds` and `MeanTimeBound` are defined in
`Euler.Torus.Terminal.StageFromGraph`, where the frequency cutoff turns them into the step of
the induction on the time order. The two hypotheses are proved by
`ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`
(`Euler.Torus.Terminal.ScheduledGraphFromProfiles`), and the theorem is applied in
`TorusEuler.auxiliaryTerminalSmoothness`.

## What stays open

The bounds with the factor `μ^B` are hypotheses. The conclusion holds for all large steps: the
first index depends on the orders and on `B` and is not computed.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler.ScheduledEulerConstruction

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P)

local notation "slabEnd(" n ")" => c.construction.slab (n + 2)
local notation "parentFreq(" n ")" => P.frequency (n + 1)
local notation "childFreq(" n ")" => P.frequency (n + 2)
local notation "nextFreq(" n ")" => P.frequency (n + 3)
local notation "cutoffDepth(" n ")" => P.stepDepth (n + 1)

/-- The velocity and residual before the cutoff with a single old-parent loss.
The exponent is uniform in spatial order because the fixed-order constants
through the depth have already been bounded by the threshold. In detail, at the step `n` of the
construction `c`, with `μ = P.frequency (n + 1)` the frequency of the parent,
`λ = P.frequency (n + 2)` the new frequency and `P.frequency (n + 3)` the next one: for every
`i ≤ q` and every time of the slab of the new stage, the time derivative of order `i` of the
approximate solution of the step has `C^{m,1/2}` norm at most `μ ^ B * λ ^ (2 * (m + 1) + 2 * q)`
for every `m` up to the depth of the step, and the time derivative of order `i` of its residual
has `C^{1,1/2}` norm at most `μ ^ B * λ ^ (2 * (q + 2))` times the next frequency to the power
`-4`. Time derivatives are taken at fixed points of space. These are the bounds (2.5) of the
auxiliary note before the factor `μ ^ B` is absorbed. -/
def PolynomialApproximationTimeBounds (q B n : ℕ) : Prop :=
  ∀ i ≤ q, ∀ t ∈ Icc 0 (slabEnd(n)),
    (∀ m ≤ cutoffDepth(n), spatialHolderHalfNorm m (slabTimeJet 0 (slabEnd(n)) i (c.selectedStep n).selected.approximation.velocity t) ≤
      parentFreq(n) ^ B * (childFreq(n)) ^ (2 * ((m : ℝ) + 1) + 2 * q)) ∧
    spatialHolderHalfNorm 1 (slabTimeJet 0 (slabEnd(n)) i (c.selectedStep n).selected.approximation.residual t) ≤
      parentFreq(n) ^ B * (childFreq(n)) ^ (2 * ((q : ℝ) + 2)) * (nextFreq(n)) ^ (-4 : ℝ)

/-- Each fixed order of the mean graph carries no positive new-frequency loss. In detail, at the
step `n`, with `μ` the frequency of the parent and `λ` the new frequency: at every time of the
slab of the new stage, the time derivative of order `q` of the mean part of the correction,
taken at fixed points of space, belongs to `C^{m,1/2}` and its norm is at most
`μ ^ B * λ ^ (-5 / 2)`. This is the first inequality of (2.4) of the auxiliary note. -/
def PolynomialMeanTimeBound (q m B n : ℕ) : Prop :=
  ∀ t ∈ Icc 0 (slabEnd(n)), let v := slabTimeJet 0 (slabEnd(n)) q (c.selectedStep n).selected.approximation.meanCorrection t
    SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ parentFreq(n) ^ B * (childFreq(n)) ^ (-(5 / 2) : ℝ)

/-- Absorb the old-parent powers simultaneously in the new frequency.
For the mean row both orders are fixed while the stage index tends to infinity. Let `c` be a
scheduled construction. Suppose that for all `q` and `A` there is `B` such that, for all large
`n`, the bounds `StageTimeBounds q A` for the parent of step `n` imply
`PolynomialApproximationTimeBounds (q + 1) B n`, and that for all `q`, `m` and `A` there is `B`
such that they imply `PolynomialMeanTimeBound (q + 1) m B n`. Then `c.TerminalGraphStep` holds:
for large `n` the approximate solution and its residual satisfy the bounds (2.5) of the
auxiliary note at the time order `q + 1` with the exponent `2 * (q + 1) + 5`, and the mean part
satisfies (2.4) with the bound `λ⁻¹ / 2`. This is the last step before the frequency cutoff in
the proof of `TorusEuler.auxiliaryTerminalSmoothness`. The proof uses that every fixed power of
the frequency of the parent is eventually at most `λ` and, with a factor `2`, at most
`λ ^ (3 / 2)`, since the exponents of the schedule tend to infinity. -/
theorem terminalGraphStep_of_parentPowers
    (approx : ∀ q A, ∃ B : ℕ, ∀ᶠ n in atTop, c.construction.stages.StageTimeBounds q A (n + 1) →
      c.PolynomialApproximationTimeBounds (q + 1) B n)
    (mean : ∀ q m A, ∃ B : ℕ, ∀ᶠ n in atTop, c.construction.stages.StageTimeBounds q A (n + 1) →
      c.PolynomialMeanTimeBound (q + 1) m B n) :
    c.TerminalGraphStep := by
  have hf (n : ℕ) : 1 ≤ childFreq(n) :=
    P.terminal_frequency_zero_gt_one.le.trans (P.terminal_frequency_mono (Nat.zero_le _))
  have hn (n : ℕ) : 0 ≤ (nextFreq(n)) ^ (-4 : ℝ) := by
    exact Real.rpow_nonneg (zero_le_one.trans (hf (n + 1))) _
  constructor
  -- the approximate solution and its residual: `μ ^ B ≤ λ` for large `n`
  · intro q A
    obtain ⟨B, hBounds⟩ := approx q A
    refine ⟨2 * (q + 1) + 5, ?_⟩
    have hRate := (tendsto_add_atTop_nat 1).eventually
      (P.eventually_parentPolynomial_le_child_rpow 1 (B : ℝ) 1 zero_lt_one)
    filter_upwards [hBounds, hRate] with n hN hRate
    intro hOld i hi t ht
    have hμ : parentFreq(n) ^ B ≤ childFreq(n) ^ (1 : ℝ) := by
      simpa only [one_mul, Real.rpow_natCast] using hRate
    have hf0 := zero_lt_one.trans_le (hf n)
    obtain ⟨hv, hr⟩ := hN hOld i hi t ht
    refine ⟨?_, ?_⟩
    · intro m hm
      refine (hv m hm).trans ((mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg hf0.le _)).trans ?_)
      rw [← Real.rpow_add hf0]
      refine Real.rpow_le_rpow_of_exponent_le (hf n) ?_
      push_cast
      linarith
    · refine hr.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hμ
        (Real.rpow_nonneg hf0.le _)).trans_eq ?_) (hn n))
      rw [← Real.rpow_add hf0]
      congr 1
      push_cast
      ring
  -- the mean part: `2 * μ ^ B ≤ λ ^ (3 / 2)` for large `n`, and `λ ^ (3 / 2) * λ ^ (-5 / 2) = λ⁻¹`
  · intro q m A
    obtain ⟨B, hBounds⟩ := mean q m A
    have hRate := (tendsto_add_atTop_nat 1).eventually
      (P.eventually_parentPolynomial_le_child_rpow 2 (B : ℝ) (3 / 2 : ℝ) (by norm_num))
    filter_upwards [hBounds, hRate] with n hN hRate
    intro hOld t ht
    have hf0 := zero_lt_one.trans_le (hf n)
    have hμ : parentFreq(n) ^ B ≤ (1 / 2 : ℝ) * childFreq(n) ^ (3 / 2 : ℝ) := by
      have hr : 2 * parentFreq(n) ^ B ≤ childFreq(n) ^ (3 / 2 : ℝ) := by
        simpa only [Real.rpow_natCast] using hRate
      linarith only [hr]
    obtain ⟨hs, hb⟩ := hN hOld t ht
    refine ⟨hs, hb.trans ((mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg hf0.le _)).trans_eq ?_)⟩
    rw [mul_assoc, ← Real.rpow_add hf0]
    have hsum : (3 / 2 : ℝ) + -(5 / 2) = -1 := by norm_num
    rw [hsum, Real.rpow_neg_one]

end TorusEuler.ScheduledEulerConstruction
