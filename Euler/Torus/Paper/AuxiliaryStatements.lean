/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAuxiliaryStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.AuxiliaryTerminalSmoothness
public import Euler.Torus.Terminal.ScheduledNormContinuity

/-!
# Lemmas 1.2 and 1.3 of the auxiliary note, in the note's form

## Motivation

The auxiliary note on terminal smoothness proves that the solution of Theorem 1.1 can be
chosen so that it extends smoothly in space and time through the singular time away from the
origin. Its proof rests on two estimates for the stages `U_j` of the construction. Lemma 1.2
bounds the time derivatives of the increments: `‖∂ₜ^q (U_j - U_{j-1} - O_j)‖ ≤ λ_j⁻¹` in
`C([0, S_j]; C^{m,1/2})` for all large `j`. Lemma 1.3 bounds the time derivatives of the stages
and of their residuals: `‖∂ₜⁱ U_j‖ ≤ λ_j^ψ` and `‖∂ₜⁱ R_j‖ ≤ λ_{j+1}^(-5/2)` in
`C([0, S_j]; L^∞)` for `i ≤ q` and large `j`. Does the library prove the two lemmas as the note
states them, with norms that are continuous in time? This module states them for the stages
of the scheduled construction. It serves the auxiliary theorem only, and neither main theorem
uses it.

## The idea

The auxiliary theorem of the library is stated for the construction itself, and its statement
already contains both estimates as bounds at each time of the slab of a stage. So the two
lemmas are read off from it. What the note writes in addition is that the fields are
continuous in time with values in the spatial norm; this is true because every stage and
every increment is smooth on its closed slab and periodic, and it is taken from a separate
theorem on the selected steps. The bounds hold from an index on that may depend on the
orders, as in the note.

## Main results

* **family** `TorusEuler.InductiveEulerStages.stageTimeBounds_supNorm`: for every sequence of
  stages, the pointwise bounds `StageTimeBounds q ψ n` give, for `i ≤ q` and every time of the
  slab of the stage `n`, `sup|∂ₜⁱ U_n| ≤ λ_n^ψ` and `sup|∂ₜⁱ R_n| ≤ λ_{n+1}^(-5/2)`.
* **construction** `TorusEuler.auxiliaryLemma12`: Lemma 1.2. There are an exponent parameter, a
  nondecreasing threshold function and a number `N₁` such that, for every first frequency
  `N ≥ N₁`, the schedule with these parameters carries a construction whose stages satisfy
  `HasTerminalMixedIncrementBounds`, and for all `q`, `m` and all large `n` the field
  `∂ₜ^q (U_{n+1} - U_n - O_{n+1})` is continuous on `[0, S_{n+1}]` in the `C^{m,1/2}` norm.
* **construction** `TorusEuler.auxiliaryLemma13`: Lemma 1.3. For the same schedules and
  constructions, for every `q` there is `ψ` such that all large stages `n` satisfy
  `StageTimeBounds q ψ n`, and for `i ≤ q` the fields `∂ₜⁱ U_n` and `∂ₜⁱ R_n` are continuous on
  `[0, S_n]` in the supremum norm.

## Relations

Both lemmas are corollaries of `TorusEuler.auxiliaryTerminalSmoothness`
(`Euler.Torus.Terminal.AuxiliaryTerminalSmoothness`), whose statement
`TorusEuler.AuxiliaryTerminalSmoothness` carries the two estimates. The predicates are
`TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds`
(`Euler.Torus.Terminal.MixedLimits`) and `TorusEuler.InductiveEulerStages.StageTimeBounds`
(`Euler.Torus.Terminal.StageTimeBounds`). The continuity in time is
`TorusEuler.ScheduledEulerConstruction.selectedStep_slabTimeJet_normContinuity`
(`Euler.Torus.Terminal.ScheduledNormContinuity`). The authors' ledger of the paper's results
lists these declarations under the two lemmas of the note. No other module of the library
imports this one.

## What stays open

The statements are about the stages of one construction for each large first frequency; they
give no bound for the index from which the estimates hold and no value for `ψ`. The time
derivatives are taken at a fixed point of space, within the closed slab of the stage. The
smooth extension itself is not in this module; it is the last clause of
`TorusEuler.AuxiliaryTerminalSmoothness`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler

/-- Pointwise stage time estimates are bounds in the actual spatial supremum norm. Let `s` be
a sequence of stages with `s.StageTimeBounds q ψ n`. Then for every `i ≤ q` and every time `t`
of the slab `[0, S_n]` of the stage `n`, the supremum over space of the time derivative of
order `i` of the velocity of the stage is at most `λ_n^ψ`, and that of its residual is at most
`λ_{n+1}^(-5/2)`. These are the two bounds (1.3) of Lemma 1.3 of the auxiliary note at one
stage, in the norm of the note. The supremum of a function that is bounded at every point by
a constant is at most that constant. -/
theorem InductiveEulerStages.stageTimeBounds_supNorm (s : InductiveEulerStages) {q ψ n : ℕ}
    (hBound : s.StageTimeBounds q ψ n) (i : ℕ) (hi : i ≤ q) (t : ℝ) (ht : t ∈ Icc 0 (s.slab n)) :
    spatialSupNorm (slabTimeJet 0 (s.slab n) i (s.velocity n) t) ≤ s.frequency n ^ ψ ∧
      spatialSupNorm (slabTimeJet 0 (s.slab n) i (s.residual n) t) ≤ s.frequency (n + 1) ^ (-(5 / 2) : ℝ) :=
  ⟨ciSup_le fun x => (hBound i hi t ht x).1, ciSup_le fun x => (hBound i hi t ht x).2⟩

/-- Auxiliary Lemma 1.2, on the physical stages of the chosen schedule.
`HasTerminalMixedIncrementBounds` bounds the order-`m` spatial Hölder norm
of each order-`q` Eulerian time derivative by `(s.frequency (n + 1))⁻¹`.

There are an exponent parameter `b`, a nondecreasing threshold function and a number `N₁` such
that, for every `N ≥ N₁`, there are a schedule `P` with these parameters and first frequency
`N` and a construction `c` on it with the following properties of its stages. For all `q` and
`m` and all large `n`, at every time of `[0, S_{n+1}]` the field
`∂ₜ^q (U_{n+1} - U_n - O_{n+1})` is of class `C^{m,1/2}` with norm at most `λ_{n+1}⁻¹`; and this
field is continuous in time on `[0, S_{n+1}]` in the `C^{m,1/2}` norm. Together these are (1.2) of
the auxiliary note in the norm of `C([0, S_j]; C^{m,1/2})`, with `j = n + 1`.

The auxiliary theorem uses the bound to show that the limit of the stages is smooth up to the
singular time away from the origin, where the oscillations `O_j` vanish for large `j`. The
proof takes the bound from `auxiliaryTerminalSmoothness` and the continuity from
`ScheduledEulerConstruction.selectedStep_slabTimeJet_normContinuity`. -/
theorem auxiliaryLemma12 :
    ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ),
      Monotone threshold ∧ ∀ N ≥ N₁,
      ∃ (P : InductiveEulerParameters) (c : ScheduledEulerConstruction P),
        P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧
        let s := c.construction.stages
        s.HasTerminalMixedIncrementBounds ∧ ∀ q m : ℕ, ∀ᶠ n in atTop,
          let T := s.slab (n + 1)
          ContinuousOnSlabInSpatialNorm T (spatialHolderHalfNorm m) (slabTimeJet 0 T q
            (fun r x => s.velocity (n + 1) r x - s.velocity n r x - s.oscillation (n + 1) r x)) := by
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ := auxiliaryTerminalSmoothness
  refine ⟨b, threshold, N₁, hMono, fun N hN => ?_⟩
  obtain ⟨P, c, hb, hThreshold, hFrequency, _, hMixed, _⟩ := hSchedule N hN
  refine ⟨P, c, hb, hThreshold, hFrequency, hMixed, fun q m => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  cases n with
  | zero => omega
  | succ n => exact (c.selectedStep_slabTimeJet_normContinuity n q m).2.2

/-- Auxiliary Lemma 1.3, from the same scheduled construction as Lemma 1.2.
`StageTimeBounds` bounds the velocity by `s.frequency n ^ ψ` and the residual
by `s.frequency (n + 1) ^ (-(5 / 2) : ℝ)` through the given time order.

There are `b`, a nondecreasing threshold function and `N₁` such that, for every `N ≥ N₁`, there
are a schedule with these parameters and first frequency `N` and a construction on it with
the following property of its stages. For every time order `q` there is an exponent `ψ` such
that, for all large `n` and all `i ≤ q`: at every time of `[0, S_n]` and every point,
`|∂ₜⁱ U_n| ≤ λ_n^ψ` and `|∂ₜⁱ R_n| ≤ λ_{n+1}^(-5/2)`; and `∂ₜⁱ U_n` and `∂ₜⁱ R_n` are continuous
in time on `[0, S_n]` in the supremum norm. With `stageTimeBounds_supNorm` these are the bounds
(1.3) of the auxiliary note in the norm of `C([0, S_j]; L^∞)`.

In the note this lemma is the induction hypothesis on the time order: the residual of a
stage at the time order `q` uses the residual of its parent to the order `q - 1` only. The
proof takes the bounds from `auxiliaryTerminalSmoothness` and the continuity from
`ScheduledEulerConstruction.selectedStep_slabTimeJet_normContinuity`. -/
theorem auxiliaryLemma13 :
    ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ),
      Monotone threshold ∧ ∀ N ≥ N₁,
      ∃ (P : InductiveEulerParameters) (c : ScheduledEulerConstruction P),
        P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧
        let s := c.construction.stages
        ∀ q, ∃ ψ : ℕ, ∀ᶠ n in atTop,
          s.StageTimeBounds q ψ n ∧ ∀ i ≤ q,
            let T := s.slab n
            ContinuousOnSlabInSpatialNorm T spatialSupNorm (slabTimeJet 0 T i (s.velocity n)) ∧
              ContinuousOnSlabInSpatialNorm T spatialSupNorm (slabTimeJet 0 T i (s.residual n)) := by
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ := auxiliaryTerminalSmoothness
  refine ⟨b, threshold, N₁, hMono, fun N hN => ?_⟩
  obtain ⟨P, c, hb, hThreshold, hFrequency, hTime, _⟩ := hSchedule N hN
  refine ⟨P, c, hb, hThreshold, hFrequency, fun q => ?_⟩
  obtain ⟨ψ, hψ⟩ := hTime q
  refine ⟨ψ, ?_⟩
  filter_upwards [hψ, eventually_ge_atTop (2 : ℕ)] with n hn h₂
  refine ⟨hn, fun i _ => ?_⟩
  have heq : n - 2 + 2 = n := by omega
  obtain ⟨hV, hR, _⟩ := c.selectedStep_slabTimeJet_normContinuity (n - 2) i 0
  rw [heq] at hV hR
  exact ⟨hV, hR⟩

end TorusEuler
