/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalGraphSchedule.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.StageFromGraph

/-!
# One schedule for the estimates before the cutoff and for the cutoff

The constants of the estimates before the frequency cutoff depend on an exponent `A` that is not
known when the schedule is fixed, so we sum them over all `q, A ≤ s`.
`TorusEuler.auxiliaryTerminalSmoothness_of_graphStep`: if every scheduled construction whose
schedule satisfies `TorusEuler.TerminalGraphCostBounds` satisfies `TerminalGraphStep`, then
`AuxiliaryTerminalSmoothness` holds. The constructions may be restricted to a first frequency and a
radius exponent above given floors and to the strength constant `18 * Real.exp 3`.
`Euler.Torus.Terminal.AuxiliaryTerminalSmoothness` applies it.

## Motivation

Section 1 of the auxiliary note chooses the threshold function `B` of the schedule so that
`B(s)` also bounds the constants of the estimates for time derivatives, at all orders and
depths up to `7K(s)`, and it chooses `B` before the first frequency. In the Lean proof the
constants of the estimates before the frequency cutoff depend on one more number: the exponent
`A` in the bound `|∂ₜⁱU| ≤ μ^A` that the induction on the time order has given for the parent.
Can one threshold function bound these constants and those of the cutoff? This module shows
that it can, and reduces the auxiliary theorem on terminal smoothness to the estimates before
the cutoff.

## The idea

The exponent `A` is produced by the induction, so it is not known when the schedule is fixed.
But it is a natural number, and a constant at the time order `q` with the exponent `A` is
needed only at steps where the order of the schedule is large compared with `q` and `A`. So
the constants are summed in absolute value over all pairs `(q, A)` with `q, A ≤ s`. This gives
a table indexed by one number `s` in place of the time order, of the kind that the schedule
already bounds, and each constant is at most the entry at `s = max q A`. The two rows of
constants of the frequency cutoff are added to the table. On a schedule that bounds the table,
the estimates before the cutoff give the step of the induction on the time order, and the
auxiliary theorem follows.

## Main results

* **definition** `TorusEuler.terminalGraphCostEnvelope`: the sum of `|cost row q A m d|` over
  `q, A ≤ s`; **lemma** `TorusEuler.abs_terminalGraphCost_le_envelope`: each term is at most
  the envelope at `s = max q A`.
* **definition** `TorusEuler.TerminalGraphCostBounds`: on the schedule `P`, for every `i`,
  `|cost row q A m d| ≤ λ_i` whenever `q`, `A` and `d` are at most `S = 7K(q_{i+2})` and
  `m ≤ S + reserve (max q A) d`.
* **family** `TorusEuler.TerminalGraphCostBounds.eventually_le_at_depth`: for every schedule
  with these bounds and all fixed `q`, `A`, `m₀`, for all large `i` the constants at the depth
  of the step over the parent of frequency `λ_i`, and at every spatial order up to
  `max m₀ (depth + q + 2)`, are at most `λ_i`.
* **construction** `TorusEuler.auxiliaryTerminalSmoothness_of_graphStep`: let a table `cost` with
  finitely many rows be given. If every scheduled construction above given floors for the first
  frequency and the radius exponent, with the strength constant `18 e³` and with
  `TerminalGraphCostBounds` for `cost`, satisfies `ScheduledEulerConstruction.TerminalGraphStep`,
  then `AuxiliaryTerminalSmoothness` holds.

## Relations

The reduction applies `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep`
(`Euler.Torus.Terminal.AuxiliaryAssembly`) to the table that consists of the envelope of `cost`
and of the constants of `ScheduledEulerConstruction.exists_terminalCutoffCosts`
(`Euler.Torus.Terminal.StageFromGraph`), which turns `TerminalGraphStep` into the step
`InductiveEulerStages.TerminalTimeStep`. The eventual bound uses
`InductiveEulerParameters.eventually_terminalDerivativeReserve`
(`Euler.Torus.Terminal.ScheduleCosts`). `TorusEuler.auxiliaryTerminalSmoothness` applies the
reduction and uses the eventual bound.

## What stays open

The estimates before the cutoff, `TerminalGraphStep`, are a hypothesis. They are proved in
`Euler.Torus.Terminal.AuxiliaryTerminalSmoothness` from the modules that it imports. The eventual
bound gives no explicit first index.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace TorusEuler

/-- A cost may depend on the exponent in the parent velocity estimate.
For each time order the threshold includes all such exponents through that order. Here
`cost row q A m d` is a constant at the time order `q`, for the exponent `A` of the bound for
the parent, at the spatial order `m` and the depth `d`. The envelope at `s` is the sum of
`|cost row q A m d|` over all `q ≤ s` and `A ≤ s`. It is a table with one index `s` in place of
the pair `(q, A)`, so the schedule can bound it as it bounds the other tables of constants. -/
noncomputable def terminalGraphCostEnvelope {κ : Type*}
    (cost : κ → ℕ → ℕ → ℕ → ℕ → ℝ) (row : κ) (s m d : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (s + 1), ∑ A ∈ Finset.range (s + 1), |cost row q A m d|

/-- Each constant is at most the envelope at the larger of its two indices:
`|cost row q A m d| ≤ terminalGraphCostEnvelope cost row (max q A) m d`. So a schedule that
bounds the envelope bounds every constant. The proof keeps one term of each of the two sums. -/
theorem abs_terminalGraphCost_le_envelope {κ : Type*}
    (cost : κ → ℕ → ℕ → ℕ → ℕ → ℝ) (row : κ) (q A m d : ℕ) :
    |cost row q A m d| ≤ terminalGraphCostEnvelope cost row (max q A) m d := by
  unfold terminalGraphCostEnvelope
  let s := Finset.range (max q A + 1)
  have hq : q ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
  have hA : A ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  calc
    _ ≤ ∑ u ∈ s, |cost row q u m d| :=
      Finset.single_le_sum (f := fun u => |cost row q u m d|) (fun _ _ => abs_nonneg _) hA
    _ ≤ ∑ v ∈ s, ∑ u ∈ s, |cost row v u m d| :=
      Finset.single_le_sum (f := fun v => ∑ u ∈ s, |cost row v u m d|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hq

/-- The fixed-order graph costs are recovered from the common threshold,
including any fixed exponent in the prior velocity bound. `TerminalGraphCostBounds P cost reserve`
says that for every step `i`, with `S` seven times the frequency exponent of the order
`P.order (i + 2)`, one has `|cost row q A m d| ≤ P.frequency i` whenever `q ≤ S`, `A ≤ S`,
`d ≤ S` and `m ≤ S + reserve (max q A) d`. It is the form of inequality (1.1) of the auxiliary
note for the constants of the estimates before the frequency cutoff, which depend on the
exponent `A` of the bound for the parent. It is the hypothesis on the schedule in
`TorusEuler.auxiliaryTerminalSmoothness_of_graphStep`. -/
def TerminalGraphCostBounds {κ : Type*} (P : InductiveEulerParameters)
    (cost : κ → ℕ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ) : Prop :=
  ∀ i row q A m d, let S := 7 * frequencyExponent P.exponentParameter (P.order (i + 2))
    q ≤ S → A ≤ S → m ≤ S + reserve (max q A) d → d ≤ S → |cost row q A m d| ≤ P.frequency i

/-- The cutoff depth and the graph orders eventually fit the threshold
at any fixed time order and fixed exponent in the parent velocity bound. Let the schedule `P`
satisfy `TerminalGraphCostBounds P cost reserve`, and fix `q`, `A` and `m₀`. Then for all large
`i`, every row `j` and every spatial order `n ≤ max m₀ (P.stepDepth i + q + 2)` satisfy
`|cost j q A n (P.stepDepth i)| ≤ P.frequency i`. So at each large step the constants of the
time estimates, taken at the depth of that step, are below the frequency of the parent, as the
proof of `TorusEuler.auxiliaryTerminalSmoothness` requires. The proof uses that the exponents
of the schedule tend to infinity, so that `q`, `A`, `m₀` and the depth plus `q + 2` are
eventually at most seven times the frequency exponent. -/
theorem TerminalGraphCostBounds.eventually_le_at_depth {κ : Type*}
    {P : InductiveEulerParameters} {cost : κ → ℕ → ℕ → ℕ → ℕ → ℝ} {reserve : ℕ → ℕ → ℕ}
    (hCost : TerminalGraphCostBounds P cost reserve) (q A m₀ : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ j n, n ≤ max m₀ (P.stepDepth i + q + 2) →
      |cost j q A n (P.stepDepth i)| ≤ P.frequency i := by
  filter_upwards [P.eventually_terminalDerivativeReserve m₀ (max q A)] with i hi
  intro j n hn
  let S := 7 * frequencyExponent P.exponentParameter (P.order (i + 2))
  have hDeep : P.stepDepth i + max q A + 2 ≤ S := hi.2.2
  have hd : P.stepDepth i ≤ S := by omega
  have hMax : max m₀ (P.stepDepth i + q + 2) ≤ S := by
    apply max_le hi.1
    exact (Nat.add_le_add_right (Nat.add_le_add_left (le_max_left q A) _) _).trans hDeep
  exact hCost i j q A n (P.stepDepth i) ((le_max_left _ _).trans hi.2.1)
    ((le_max_right _ _).trans hi.2.1) (hn.trans (hMax.trans (Nat.le_add_right _ _))) hd

/-- The mixed graph estimates and the fixed cutoff costs can be imposed
by one nondecreasing schedule chosen before the initial frequency. Let `cost` be a table of
constants with finitely many rows, which may depend on the radius exponent, and let `reserve`,
a frequency floor `Naux` and a floor `radiusFloor` be given. Suppose that every scheduled
construction `c` with `Naux ≤ P.frequency 0`, `radiusFloor ≤ c.radiusExponent`, strength
constant `18 * Real.exp 3` and `TerminalGraphCostBounds P (cost c.radiusExponent) reserve`
satisfies `c.TerminalGraphStep`, the bounds (2.4) and (2.5) of the auxiliary note for the
approximate solution of each large step. Then `AuxiliaryTerminalSmoothness` holds.
`TorusEuler.auxiliaryTerminalSmoothness` is this theorem applied to the table of its constants.

The proof applies `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep` to the table made of
the envelope of `cost` and of the two rows of constants of the frequency cutoff. On a schedule
that bounds this table, `ScheduledEulerConstruction.exists_terminalCutoffCosts` turns the
estimates before the cutoff into the step of the induction on the time order. -/
theorem auxiliaryTerminalSmoothness_of_graphStep
    {κ : Type*} [Finite κ] (cost : ℕ → κ → ℕ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ)
    (Naux : ℝ) (radiusFloor : ℕ)
    (graph : ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P),
      Naux ≤ P.frequency 0 → radiusFloor ≤ c.radiusExponent → P.strengthConstant = 18 * Real.exp 3 →
      TerminalGraphCostBounds P (cost c.radiusExponent) reserve → c.TerminalGraphStep) :
    AuxiliaryTerminalSmoothness := by
  obtain ⟨cutoffCost, hCutoff⟩ := ScheduledEulerConstruction.exists_terminalCutoffCosts
  let fullCost (a : ℕ) : κ ⊕ Bool → ℕ → ℕ → ℕ → ℝ :=
    Sum.elim (terminalGraphCostEnvelope (cost a)) cutoffCost
  apply auxiliaryTerminalSmoothness_of_localTimeStep fullCost reserve Naux radiusFloor
  intro P c hN ha hC hCost
  apply hCutoff c reserve
  · intro i row q m d S hq hm hd
    exact hCost i (.inr row) q m d hq hm hd
  · apply graph c hN ha hC
    intro i row q A m d S hq hA hm hd
    exact (abs_terminalGraphCost_le_envelope (cost c.radiusExponent) row q A m d).trans
      ((le_abs_self _).trans (hCost i (.inl row) (max q A) m d (max_le hq hA) hm hd))

end TorusEuler
