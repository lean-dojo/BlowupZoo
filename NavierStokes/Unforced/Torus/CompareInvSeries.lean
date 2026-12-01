/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The inverse of one minus a weighted shift on bounded sequences, entry by entry

For a weighted shift `S` on bounded sequences with `‖S‖ < 1`, the entries of `(1 - S)⁻¹` are finite
sums of products of shift steps. By `Breakdown.Periodic.invSeriesEntry`, if `‖seqShift B‖ < 1` and
`seqShift B` acts as the weighted shift, the `n`-th entry of `(1 - seqShift B)⁻¹ g` is
`∑_{m ≤ n} shiftChain B m n (g m)`. `Breakdown.Periodic.shiftChainNorm` gives
`‖shiftChain B m n‖ ≤ C^(n - m)` when every `‖B n‖ ≤ C`. `NavierStokes.Unforced.Torus.CompareFinal`
passes the first to `Breakdown.Periodic.lambdaComparison` and the seed formulas, the second to
`Breakdown.Periodic.tailBound`.

## Motivation

The comparison of the linearized problems in the torus chain (question `unforced`) needs the
operator `(1 - S)⁻¹` for a weighted shift `S` on bounded sequences in explicit form. What are
its entries? This module gives them as products of the shift steps, the propositions
`Breakdown.Periodic.InvSeriesEntry` and `Breakdown.Periodic.ShiftChainNorm`. It serves the
comparison step.

## The idea

A weighted shift `S` sends a bounded sequence `g` to the sequence with `(S g)₀ = 0` and
`(S g)ₙ = Bₙ₋₁ gₙ₋₁`. If `‖S‖ < 1`, then `x = (1 - S)⁻¹ g` solves `xₙ = gₙ + Bₙ₋₁ xₙ₋₁`, and
by induction on `n` it is `xₙ = ∑_{m ≤ n} Bₙ₋₁ ⋯ B_m g_m`. The product `Bₙ₋₁ ⋯ B_m` is
`shiftChain B m n`. If every `‖Bᵢ‖ ≤ C`, its norm is at most `C^(n - m)`.

## Main results

* **general lemma** `Breakdown.Periodic.invSeriesEntry`: for bounded operators `Bₙ` on a Banach
  space, if `‖seqShift B‖ < 1` and `seqShift B` acts as the weighted shift, then the `n`-th entry of
  `(1 - seqShift B)⁻¹ g` is `∑_{m ≤ n} shiftChain B m n (g m)`.
* **general lemma** `Breakdown.Periodic.shiftChainNorm`: if `C ≥ 0` and `‖Bₙ‖ ≤ C` for all `n`, then
  `‖shiftChain B m n‖ ≤ C^(n - m)` for `m ≤ n`.
* and 2 further lemmas on `shiftChain`.

## Relations

`Breakdown.Periodic.shiftChain` and the two propositions are defined in
`NavierStokes.Unforced.Torus.CompareStatements`, `Breakdown.Periodic.seqShift` in
`NavierStokes.Unforced.Torus.SeqDefs`. `NavierStokes.Unforced.Torus.CompareFinal` passes the
results to `Breakdown.Periodic.lambdaComparison`, `Breakdown.Periodic.tailBound`,
`Breakdown.Periodic.r3SeedEntry` and `Breakdown.Periodic.torusSeedEntry`.

The module uses the shared lemma `PDE.Analysis.inverse_one_sub_apply_sub_apply_inverse` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace CompareInvSeries.Internal

theorem shiftChain_succ_of_ne {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℕ → X →L[ℝ] X) (m n : ℕ) (h : m ≠ n + 1) :
    shiftChain B m (n + 1) = (B n).comp (shiftChain B m n) := by
  simp [shiftChain, h]

end CompareInvSeries.Internal

open CompareInvSeries.Internal

/-- The entries of the Neumann series of a weighted shift: the `n`-th entry of
`(1 - seqShift B)⁻¹ g` is `∑_{m ≤ n} shiftChain B m n (g m)`. Here the `B n` are bounded operators
on a Banach space, `‖seqShift B‖ < 1`, and `seqShift B` acts as the weighted shift, with the entry
`0` at `n = 0` and `B (n - 1) (g (n - 1))` at `n > 0`. This is the proposition `InvSeriesEntry`. -/
theorem invSeriesEntry : InvSeriesEntry := by
  intro X _ _ _ B hB hS g n
  set x := Ring.inverse (1 - seqShift B) g with hx
  have hfix : x - seqShift B x = g := inverse_one_sub_apply_sub_apply_inverse (seqShift B) hB g
  have hpt : ∀ k, x k = g k + seqShift B x k := by
    intro k
    have h := congrArg (fun v : lp (fun _ : ℕ => X) ∞ => (v : ℕ → X) k) hfix
    simp only [lp.coeFn_sub, Pi.sub_apply] at h
    rw [← h]
    abel
  induction n with
  | zero =>
    rw [hpt 0, hS x 0]
    simp [shiftChain_self]
  | succ n ih =>
    rw [hpt (n + 1), hS x (n + 1), Finset.sum_range_succ, shiftChain_self]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ih, map_sum,
      ContinuousLinearMap.id_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [shiftChain_succ_of_ne B m n (by
      have := Finset.mem_range.mp hm
      omega)]
    rfl

/-- If `C ≥ 0` and `‖Bₙ‖ ≤ C` for all `n`, then `‖shiftChain B m n‖ ≤ C^(n - m)` for `m ≤ n`. -/
theorem shiftChainNorm : ShiftChainNorm := by
  intro X _ _ B C hC hB m n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [shiftChain_self, Nat.sub_self, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n hmn ih =>
    rw [shiftChain_succ_of_ne B m n (by omega), Nat.succ_sub hmn, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hB n) ih (norm_nonneg _) hC)

end Breakdown.Periodic
