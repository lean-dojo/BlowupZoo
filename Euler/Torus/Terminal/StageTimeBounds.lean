/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalStageTimeBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MixedLimits
public import Euler.Torus.Terminal.TimeJet

/-!
# The two lemmas of the auxiliary note and their induction on the time order

Induction on the time order `q` bounds the time derivatives of a sequence of stages: the velocity by
a power `λ_n^ψ` of the frequency, the residual by `λ_{n+1}^(-5/2)`, and the increment to the next
stage by `λ_{n+1}⁻¹`. `TorusEuler.InductiveEulerStages.terminalTimeBounds_of_step` derives them for
every `q` at all large stages from the step `TerminalTimeStep`, a hypothesis here. The increment is
taken without its oscillation, in `C^{m,1/2}`, and the theorem also assumes `λ_n ≥ 1` and orders of
the stages that tend to infinity. `Euler.Torus.Terminal.AuxiliaryAssembly` applies it.

## Motivation

The auxiliary note on terminal smoothness rests on two lemmas about the sequence of stages. Lemma
1.3 bounds the time derivatives of each velocity `U_j` by a power of its frequency and those of
its residual `R_j` by `λ_{j+1}^(-5/2)` (bound (1.3)). Lemma 1.2 bounds the time derivatives of the
increments `U_j - U_{j-1} - O_j` by `λ_j⁻¹` in every `C^{m,1/2}` (bound (1.2)). The note proves both
by one induction on the time order `q`, in its Section 2. How is this induction organized? This
module states the two bounds at one stage, states the step of the induction, and proves that
the step implies both lemmas, for any sequence of stages with the properties of Theorem 7.1 of
the paper. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

For the time order zero there is nothing to prove beyond the paper. The bounds (T2) of Theorem
7.1 give `|U_n| ≤ λ_n` and `|R_n| ≤ λ_{n+1}^(-3) ≤ λ_{n+1}^(-5/2)` at every stage, and the second
bound of (7.4) is the bound for the increment at every spatial order `m ≤ q_{n+1}`, where the
orders `q_n` of the schedule tend to infinity.

The step of the induction moves the time order and the stage together: bounds at the time order
`q` for the stage `n` give bounds at the order `q + 1` for the stage `n + 1`, with a new exponent,
and the bound for the increment between the two stages at the order `q + 1`. It is asked only
for all large `n`. This is the form in which the note proves it, because step `j` of the
construction uses the time derivatives of its parent, and of the residual of its parent, one
order lower. An induction on `q` then shows that for every `q` there is an exponent with which
the bounds of Lemma 1.3 hold at all large stages, and the bound for the increments follows at
every time order and every spatial order, again for all large stages. The starting index
depends on the orders.

## Main results

* **definition** `TorusEuler.InductiveEulerStages.StageTimeBounds`: for a time order `q`, an
  exponent `ψ` and a stage `n`: at every time of the slab of the stage and every point, the time
  derivatives of order at most `q` of the velocity are at most `λ_n^ψ`, and those of the residual
  at most `λ_{n+1}^(-5/2)`. The time derivative is taken at a fixed point, within the closed slab.
* **definition** `TorusEuler.InductiveEulerStages.StageMixedIncrementBound`: for `q`, `m` and `n`:
  at every time of the slab of the stage `n + 1`, the time derivative of order `q` of
  `U_{n+1} - U_n - O_{n+1}` is in `C^{m,1/2}` with norm at most `λ_{n+1}⁻¹`.
* **definition** `TorusEuler.InductiveEulerStages.TerminalTimeStep`: the step of the induction.
  For all `q` and `ψ` there is `Ψ` such that for all large `n`, `StageTimeBounds q ψ n` implies
  `StageTimeBounds (q + 1) Ψ (n + 1)`; and for all `q`, `m`, `ψ` and all large `n`,
  `StageTimeBounds q ψ n` implies `StageMixedIncrementBound (q + 1) m n`.
* **family** `TorusEuler.InductiveEulerStages.stageTimeBounds_zero`: for every sequence of stages
  with frequencies at least one, `StageTimeBounds 0 1 n` holds at every stage `n`.
* **family** `TorusEuler.InductiveEulerStages.stageMixedIncrementBound_zero`: for every sequence
  of stages, `StageMixedIncrementBound 0 m n` holds whenever `m` is at most the order of the
  stage `n + 1`.
* **family** `TorusEuler.InductiveEulerStages.terminalTimeBounds_of_step`: for every sequence of
  stages with frequencies at least one and orders tending to infinity, `TerminalTimeStep` implies
  that for every `q` there is `ψ` with `StageTimeBounds q ψ n` for all large `n` (Lemma 1.3), and
  that `HasTerminalMixedIncrementBounds` holds (Lemma 1.2).

## Relations

A sequence of stages is `TorusEuler.InductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`), the record of the fields and bounds of Theorem
7.1 from which the limit theorem is proved. The time derivative at a fixed point is
`TorusEuler.slabTimeJet` (`Euler.Torus.Terminal.TimeJet`), and the statement of Lemma 1.2 is
`TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds`
(`Euler.Torus.Terminal.MixedLimits`).

`TerminalTimeStep` is proved for the stages of a scheduled construction by
`TorusEuler.ScheduledEulerConstruction.terminalTimeStep_of_selectedCutoffs`
(`Euler.Torus.Terminal.ScheduledStages`) and
`TorusEuler.ScheduledEulerConstruction.exists_terminalCutoffCosts`
(`Euler.Torus.Terminal.StageFromGraph`). `terminalTimeBounds_of_step` is used by
`TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep`
(`Euler.Torus.Terminal.AuxiliaryAssembly`), and `StageTimeBounds` is a clause of
`TorusEuler.AuxiliaryTerminalSmoothness`. The folder `Paper` restates the two lemmas with the
norms of the note (`TorusEuler.auxiliaryLemma12`, `TorusEuler.auxiliaryLemma13`).

## What stays open

The step `TerminalTimeStep` is a hypothesis here; it is the analytic content of Section 2 of the
note. The bounds are pointwise, at every time and point. That the norms are continuous in time,
as the spaces `C([0, S_j]; ·)` of the note ask, is proved separately in
`Euler.Torus.Terminal.ScheduledNormContinuity`. The exponents `ψ` and the starting indices are
not computed.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler.InductiveEulerStages

variable (s : InductiveEulerStages)

/-- The velocity and residual estimates at a stage, up to a common
time order, in the auxiliary note's fixed-spatial-point derivatives.

For a sequence of stages `s`, a time order `q`, an exponent `ψ` and a stage `n`: for every
`i ≤ q`, every time `t` of the slab `[0, S_n]` of the stage and every point `x`, the time
derivative of order `i` of the velocity of the stage, taken at the fixed point `x` within the
closed slab, has norm at most `λ_n^ψ`, and that of the residual of the stage has norm at most
`λ_{n+1}^(-5/2)`. These are the two bounds (1.3) of Lemma 1.3 of the auxiliary note at one stage,
as pointwise bounds. The induction on the time order is stated with this predicate, and it is a
clause of the auxiliary theorem. -/
def StageTimeBounds (q ψ n : ℕ) : Prop :=
  ∀ i ≤ q, ∀ t ∈ Icc 0 (s.slab n), ∀ x,
    ‖slabTimeJet 0 (s.slab n) i (s.velocity n) t x‖ ≤ s.frequency n ^ ψ ∧
      ‖slabTimeJet 0 (s.slab n) i (s.residual n) t x‖ ≤ s.frequency (n + 1) ^ (-(5 / 2) : ℝ)

/-- The bounds of Lemma 1.3 of the auxiliary note at the time order zero: for every sequence of
stages whose frequencies are at least one, `StageTimeBounds 0 1 n` holds at every stage `n`. So
the velocity is at most `λ_n` and the residual at most `λ_{n+1}^(-5/2)` on the slab of the stage.

This is the base of the induction on the time order. The proof reads the two bounds from the
record of the stages, which are the bounds (T2) of Theorem 7.1 of the paper: the velocity is at
most `λ_n` in the sup norm and the residual at most `λ_{n+1}^(-3)`, which is below
`λ_{n+1}^(-5/2)`. -/
theorem stageTimeBounds_zero (hfreq : ∀ n, 1 ≤ s.frequency n) (n : ℕ) :
    s.StageTimeBounds 0 1 n := by
  intro i hi t ht x
  obtain rfl := Nat.eq_zero_of_le_zero hi
  simp only [pow_one]
  refine ⟨((s.torusVelocity n t).norm_coe_le_norm _).trans (s.velocity_bound n t ht), ?_⟩
  refine (s.residual_bound n t ht x).trans ?_
  have hf := hfreq (n + 1)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hf)]
  exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)

/-- The exact mixed increment of the same physical stage.

For a sequence of stages `s`, a time order `q`, a spatial order `m` and a stage `n`: at every
time of the slab of the stage `n + 1`, the time derivative of order `q`, taken at a fixed point
within the closed slab, of the velocity of the stage `n + 1` minus the velocity of the stage `n`
minus the oscillation of the stage `n + 1` is a function of class `C^{m,1/2}` in space with norm
at most `λ_{n+1}⁻¹`. This is the bound (1.2) of Lemma 1.2 of the auxiliary note for the single
increment between the stages `n` and `n + 1`. The summability of these bounds makes the limit
smooth up to the final time away from the origin. -/
def StageMixedIncrementBound (q m n : ℕ) : Prop :=
  ∀ t ∈ Icc 0 (s.slab (n + 1)),
    let v := slabTimeJet 0 (s.slab (n + 1)) q
      (fun r x => s.velocity (n + 1) r x - s.velocity n r x - s.oscillation (n + 1) r x) t
    SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (s.frequency (n + 1))⁻¹

/-- The bound of Lemma 1.2 of the auxiliary note at the time order zero: for every sequence of
stages, `StageMixedIncrementBound 0 m n` holds whenever `m` is at most the order of the stage
`n + 1` in the schedule. So the increment between the stages `n` and `n + 1`, without its
oscillation, is at most `λ_{n+1}⁻¹` in `C^{m,1/2}` on the slab.

This is the base of the induction for the increments. The proof reads the bound from the record
of the stages, where it is the second bound of (7.4) of the paper. -/
theorem stageMixedIncrementBound_zero {m n : ℕ} (hm : m ≤ s.order (n + 1)) :
    s.StageMixedIncrementBound 0 m n := by
  intro t ht
  let v := s.velocity (n + 1) t - s.velocity n t - s.oscillation (n + 1) t
  have h : SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (s.frequency (n + 1))⁻¹ :=
    s.correction_bound n m hm t ht
  have hv : v = fun x => s.velocity (n + 1) t x - s.velocity n t x - s.oscillation (n + 1) t x := by
    funext x
    simp only [v, Pi.sub_apply]
  rw [hv] at h
  exact h

/-- A local time step may use all velocity and residual jets through
the preceding time order at the parent.

The structure has two clauses for a sequence of stages. `time`: for every time order `q` and
exponent `ψ` there is an exponent `Ψ` such that for all large `n`, if the stage `n` satisfies
`StageTimeBounds q ψ n`, then the stage `n + 1` satisfies `StageTimeBounds (q + 1) Ψ (n + 1)`.
`increment`: for all `q`, `m`, `ψ` and all large `n`, if the stage `n` satisfies
`StageTimeBounds q ψ n`, then `StageMixedIncrementBound (q + 1) m n` holds. This is the step of the
induction on the time order in Section 2 of the auxiliary note: the next stage at the next time
order from its parent at the present order. `terminalTimeBounds_of_step` derives the two lemmas
of the note from it. -/
structure TerminalTimeStep : Prop where
  time : ∀ q ψ, ∃ Ψ : ℕ, ∀ᶠ n in atTop,
    s.StageTimeBounds q ψ n → s.StageTimeBounds (q + 1) Ψ (n + 1)
  increment : ∀ q m ψ, ∀ᶠ n in atTop,
    s.StageTimeBounds q ψ n → s.StageMixedIncrementBound (q + 1) m n

/-- Successive estimates on a fixed sequence give the two quantified
auxiliary lemmas, with a starting index for each requested pair of orders.

Let `s` be a sequence of stages whose frequencies are at least one and whose orders tend to
infinity, and assume the step `TerminalTimeStep`. Then for every time order `q` there is an
exponent `ψ` such that `StageTimeBounds q ψ n` holds for all large `n`, which is Lemma 1.3 of the
auxiliary note, and `HasTerminalMixedIncrementBounds` holds: for all `q` and `m` the increment
bound `StageMixedIncrementBound q m n` holds for all large `n`, which is Lemma 1.2.

The auxiliary theorem obtains its two lemmas from this theorem. The proof is an induction on
`q`. At `q = 0` the bounds hold at every stage with `ψ = 1`. If they hold with `ψ` at all large
stages, the step gives them with `Ψ` at the order `q + 1` at all large stages, after a shift of
the index. The increments at the order zero are bounded once the order of the stage exceeds
`m`, and at the order `q + 1` by the second clause of the step. -/
theorem terminalTimeBounds_of_step (hfreq : ∀ n, 1 ≤ s.frequency n)
    (horder : Tendsto s.order atTop atTop) (step : s.TerminalTimeStep) :
    (∀ q, ∃ ψ : ℕ, ∀ᶠ n in atTop, s.StageTimeBounds q ψ n) ∧
      s.HasTerminalMixedIncrementBounds := by
  have hTime (q : ℕ) : ∃ ψ : ℕ, ∀ᶠ n in atTop, s.StageTimeBounds q ψ n := by
    induction q with
    | zero =>
      exact ⟨1, Eventually.of_forall (s.stageTimeBounds_zero hfreq)⟩
    | succ q ih =>
      obtain ⟨ψ, hψ⟩ := ih
      obtain ⟨Ψ, hΨ⟩ := step.time q ψ
      have hnext : ∀ᶠ n in atTop, s.StageTimeBounds (q + 1) Ψ (n + 1) :=
        (hΨ.and hψ).mono fun _ h => h.1 h.2
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hnext
      refine ⟨Ψ, eventually_atTop.2 ⟨n₀ + 1, ?_⟩⟩
      intro n hn
      cases n with
      | zero => omega
      | succ j => exact hn₀ j (by omega)
  refine ⟨hTime, ?_⟩
  intro q m
  change ∀ᶠ n in atTop, s.StageMixedIncrementBound q m n
  cases q with
  | zero =>
    have h : ∀ᶠ n in atTop, m ≤ s.order (n + 1) :=
      (horder.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop m)
    exact h.mono fun _ hn => s.stageMixedIncrementBound_zero hn
  | succ q =>
    obtain ⟨ψ, hψ⟩ := hTime q
    exact ((step.increment q m ψ).and hψ).mono fun _ h => h.1 h.2

end TorusEuler.InductiveEulerStages
