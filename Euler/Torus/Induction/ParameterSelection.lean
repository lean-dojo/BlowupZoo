/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveParameterSelection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Schedule.ThresholdSelection

/-!
# One schedule of frequencies and orders for a given table of constants

For a finite family of tables of constants we choose the frequencies `λ_i` and the orders `q_i` so
that `λ_i` bounds the entries that step `i` uses.
`TorusEuler.InductiveEulerParameters.exists_of_fixedOrderCosts` says: for `b ≥ 1`, `C₀ ≥ 240` and
`C ≥ 2` there is `N₁` such that every `N ≥ N₁` is the first frequency of such parameters. They
satisfy the lifetime bounds, and `|cost j m p| ≤ λ_i` when `m` and `p` are at most seven times the
frequency exponent of `q_{i+2}`. `Euler.Torus.Induction.StepNumericalBudgets` applies it to a step's
costs.

## Motivation

Subsection 1.5 of the paper chooses a function `𝓑` that bounds the constants of all estimates
at the orders and depths up to `7 K(s)`, and defines the frequencies `λ_j` and the orders `q_j`
by (1.14) from a first frequency `N ≥ 𝓑(1)`. Given a finite table of constants, indexed by an
order and a depth, is there such a schedule for every large `N`, and does it bound the entries
of the table that each step uses? This module answers this in the form that the induction of
Theorem 7.1 needs: the record of the parameters, the inequalities (7.7) for the lengths of the
time intervals, and the bound of the entries by the frequency `λ_i` at step `i`. The last one
is the inequality `𝓑(q_{j+1}) ≤ μ` of Subsection 7.1, from which (7.8) follows.

## The idea

The function `𝓑` is explicit. `𝓑(s)` is the larger of `exp(4 K(s+1)³)`, which gives the lower
bound (1.13), and the sum of the absolute values of all entries of the table whose order and
depth are at most `7 K(s)`. For `N ≥ 𝓑(1)` the recursion (1.14) defines the orders and the
frequencies; this is the schedule of Appendix C. By (1.14) the order `q_{i+2}` is the largest
`s ≤ q_{i+1} + 1` with `𝓑(s) ≤ λ_i`. So `𝓑(q_{i+2}) ≤ λ_i`, and every entry of the table with
order and depth at most `7 K(q_{i+2})` is at most `λ_i` in absolute value. Taking `N` also above
the threshold for (7.7) and above a given number `N₀` gives the other clauses. The constant
`C ≥ 2` of (7.3) and the constant `C₀ ≥ 240` of the smallness condition (2.5), in the numbering
of the frozen manuscript, are stored in the record as given.

## Main results

* **construction** `TorusEuler.InductiveEulerParameters.exists_of_fixedOrderCosts`: for every
  `b ≥ 1`, `C₀ ≥ 240`, `C ≥ 2`, every real `N₀` and every finite table `cost` there is `N₁` such
  that for every `N ≥ N₁` there are parameters `P` with exponent parameter `b`, the constants
  `C₀` and `C`, the threshold function `𝓑` of the table, `λ_0 = N ≥ N₀`, the inequalities (7.7),
  and `|cost j m p| ≤ λ_i` for all `i`, `j` and all `m, p ≤ 7 K(q_{i+2})`.

## Relations

The schedule is `TorusEuler.exists_frequencySchedule_with_fixedOrderCosts` and the function
`𝓑` is `TorusEuler.fixedOrderThreshold` (`Euler.Torus.Schedule.ThresholdSelection`). The
inequalities (7.7) are `TorusEuler.InductiveEulerParameters.exists_lifetime_threshold`
(`Euler.Torus.Induction.StageConstruction`), where the record
`TorusEuler.InductiveEulerParameters` is defined.

`TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`
(`Euler.Torus.Induction.StepNumericalBudgets`) applies the theorem to the table of the costs of
a step and adds the numerical inequalities that a step needs.

## What stays open

The table is arbitrary here. That the constants of the estimates of a step form one finite
table, chosen before the schedule, is proved in `Euler.Torus.Induction.UniformStageEstimates`.
The threshold `N₁` is not computed: it is the largest of `𝓑(1)`, the threshold for (7.7) and
`N₀`. The statement does not repeat the other conclusions of Lemma 1.3, the growth of the
orders and the inequality (1.15); they are in the folder `Schedule`.
-/

@[expose] public section

namespace TorusEuler

namespace InductiveEulerParameters

/-- The threshold for the construction can include all fixed-order costs and
any finite list of absolute initial-frequency constraints. The statement: let `b ≥ 1`,
`C₀ ≥ 240`, `C ≥ 2`, let `N₀` be a real number and `cost` a finite family of tables of real
numbers indexed by an order and a depth. Then there is `N₁` such that for every `N ≥ N₁` there
are parameters `P` of the induction with: exponent parameter `b`; comparison constant `C₀` and
strength constant `C`; threshold function `fixedOrderThreshold b cost`; first frequency
`P.frequency 0 = N`, which is at least `N₀`; the inequalities (7.7) for the lengths of the time
intervals; and `|cost j m p| ≤ P.frequency i` for every `i`, every table `j` and all orders and
depths `m, p ≤ 7 * frequencyExponent b (P.order (i + 2))`. The record `P` contains the recursion
(1.14) for its frequencies and orders and the lower bound (1.13) for its threshold function.

This is the choice of the schedule in Subsection 1.5 for a given table of constants; the
schedule of the main theorem is obtained from it with the table of the costs of a step. The
proof takes the schedule of `exists_frequencySchedule_with_fixedOrderCosts` for `N` above the
threshold function at `1`, above the threshold of `exists_lifetime_threshold` and above `N₀`. -/
theorem exists_of_fixedOrderCosts {ι : Type*} [Fintype ι]
    (b C₀ : ℕ) (C N₀ : ℝ) (cost : ι → ℕ → ℕ → ℝ)
    (hb : 1 ≤ b) (hC₀ : 240 ≤ C₀) (hC : 2 ≤ C) :
    ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ P : InductiveEulerParameters,
      P.exponentParameter = b ∧ P.comparisonConstant = C₀ ∧ P.strengthConstant = C ∧
      P.threshold = fixedOrderThreshold b cost ∧ P.frequency 0 = N ∧ N₀ ≤ P.frequency 0 ∧
      P.LifetimeBounds ∧ ∀ i j m p, m ≤ 7 * frequencyExponent b (P.order (i + 2)) →
        p ≤ 7 * frequencyExponent b (P.order (i + 2)) → |cost j m p| ≤ P.frequency i := by
  obtain ⟨NT, hNT⟩ := exists_lifetime_threshold
  refine ⟨max (fixedOrderThreshold b cost 1) (max NT N₀), ?_⟩
  intro N hN
  have hB : fixedOrderThreshold b cost 1 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨q, f, hq, hf, hstep, horder, _, _, _, _, hcost⟩ :=
    exists_frequencySchedule_with_fixedOrderCosts b cost N hb hB
  let P : InductiveEulerParameters :=
    { exponentParameter := b
      threshold := fixedOrderThreshold b cost
      order := q
      frequency := f
      exponentParameter_ge := hb
      initial_order := hq
      initial_threshold := hf.symm ▸ hB
      frequency_step := hstep
      order_maximum := horder
      threshold_pos := fun s _ => fixedOrderThreshold_pos b cost s
      threshold_floor := fun s _ => fixedOrderThreshold_log_floor b cost s
      strengthConstant := C
      strengthConstant_ge := hC
      comparisonConstant := C₀
      comparisonConstant_ge := hC₀ }
  refine ⟨P, rfl, rfl, rfl, rfl, hf, ?_, hNT P ?_, hcost⟩
  · exact (le_max_right NT N₀).trans ((le_max_right _ _).trans (hN.trans hf.ge))
  · exact (le_max_left NT N₀).trans ((le_max_right _ _).trans (hN.trans hf.ge))

end InductiveEulerParameters

end TorusEuler
