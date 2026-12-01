/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyConcreteRecurrence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.TwistedSourceCancellation

/-!
# From bounds for single terms to the recurrence between the norms of the levels

Bounds for the solvers and for each term of the two sources give the recurrence that the induction
over the levels needs. `TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_from_terms` says
that if the solves are bounded and `TorusEuler.HierarchySourceTermBounds` holds, the norms of the
constructed profiles satisfy `TorusEuler.HierarchyNormRecurrence`. The bounds asked of the solves
are for the leading wave, the mean solver, the completion and the oscillation of each level.
`Euler.Torus.Hierarchy.SelectedRecurrence` applies it to the expansion over a parent.

## Motivation

Which inequalities about the solvers and about the single terms of the sources are enough for
the induction over the levels of Theorem 5.6 of the paper (Section 5.5)? The induction itself is
proved in `Euler.Torus.Hierarchy.LevelBounds` for a table of norms that satisfies a recurrence.
This module shows that the profiles built by the ordered recursion satisfy that recurrence: it
proves the exact source inequalities and the inequalities for the selected solves of the measured
recursion, from a bound for the leading wave, bounds for the mean solve and for the completion,
a bound for the transverse solve, and one bound for each term of the two sources. The bounds of
the levels that follow give the residual estimate of each step of the construction of
Theorem 1.1.

## The idea

The source of the mean equation of level `p` is `-⟨H_p⟩`, with the residual of the parent
subtracted at `p = 2`. After the integration by parts (5.42), the average `⟨H_p⟩` is a sum over
the pairs `i + j = p` of three terms: `⟨(Y_i·d)Y_j⟩`, `⟨(d·V_i)Y_j⟩` and `(B_i·d)B_j`. This is the
display for `-f̄_p` in the proof of Theorem 5.6. If each term is bounded by a product of two norms
of lower levels, the triangle inequality bounds the source. The mean `B_p` is by construction the
output of the mean solver on exactly this source, so a bound for the solver gives the bound for
`B_p`. The source of the transverse equation is treated in the same way: its terms are the
linear term, the centered label advections and the two advections of the phase, and only the
last two carry the factor `freq^{3/2}`.

## Main results

* **definition** `TorusEuler.HierarchySourceTermBounds`: the bounds for the single terms: the
  formula for `⟨H_p⟩` as a sum of the three kinds of term, the zero mean of the linear term, a
  bound for each of the three mean terms, for the residual of the parent, for the linear term,
  for each centered label advection and for each of the two phase advections, at the orders
  `n + 1 ≤ H` and the levels `2 ≤ p ≤ P`.
* **lemma** `TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_from_terms`: for all
  operators and solvers on real vector spaces and all seminorms `U n`, `W n` and pressure
  seminorms: if the leading wave satisfies `W n V_1 + freq · ‖𝗽_1‖_n ≤ K L freq^{-5/4}` for
  `n ≤ H`, the mean solver loses one order with the factor `K L`, the completion loses one order
  with the factor `K L freq^{-1}`, the measured oscillation of each level is at most `K L` times
  its measured source, and `HierarchySourceTermBounds` holds, then the table of the norms of the
  constructed profiles satisfies `TorusEuler.HierarchyNormRecurrence`.
* **lemma**
  `TorusEuler.HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq_withResidualLoss`:
  the bound for the measured source of the mean equation of level `p` from the formula for
  `⟨H_p⟩` and the three term bounds, with a residual of the parent that may carry its own loss.
* **lemma** `TorusEuler.FiniteHierarchySolvers.construct_meanSolve_bound`: if the mean solver
  satisfies `U n B ≤ L · U (n + 1) f` on every admissible source `f`, then the measured mean of
  level `p` is at most `L` times the measured mean source of order `n + 1`.
* **lemma** `TorusEuler.FiniteHierarchySolvers.construct_measured_seedZeros`: in the table of the
  constructed profiles the entries of level one for the two sources and for the mean, and the
  entry of level zero for the completion, are zero.

## Relations

The table is `TorusEuler.HierarchyMeasuredLevels.ofProfiles` and the recurrence is
`TorusEuler.HierarchyNormRecurrence`, both of `Euler.Torus.Hierarchy.LevelBounds`. The bound for
the source of the transverse equation is
`TorusEuler.HierarchyMeasuredLevels.ofProfiles_oscForcing` (`Euler.Torus.Hierarchy.SourceAssembly`).
The identification of each profile with the output of a solver on its source is
`TorusEuler.FiniteHierarchySolvers.construct_mean_selected` and
`TorusEuler.FiniteHierarchySolvers.construct_transverse_selected`
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`).
`TorusEuler.HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq` is the corollary of
the lemma with residual loss for a residual without loss.

`construct_normRecurrence_from_terms` is applied to the expansion over a parent in
`Euler.Torus.Hierarchy.SelectedRecurrence`
(`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`). The term
bounds for the norms of Appendix D are proved in `Euler.Torus.Hierarchy.PhysicalSourceTerms`.
The variant with a loss in the residual is used for the time derivatives in
`Euler.Torus.Terminal.HierarchyTime`.

## What stays open

All analytic estimates are hypotheses: the bound for the leading wave (5.22), the mean inverse
(5.12), the completion bound (5.31), the transverse inverse (5.21) in the form "oscillation at
most `K L` times its source", and the term bounds, which contain the product estimates (5.39) and
the relay bound (5.32). The module is linear algebra with seminorms. It gives the recurrence and
not yet the bounds of the levels; those follow in `Euler.Torus.Hierarchy.LevelBounds` under
`L^6 freq^{-1/12} ≤ 1`.
-/

@[expose] public section

open Set

namespace TorusEuler

section Algebra

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- Use the actual averaged source decomposition before applying the three
termwise slow bounds and the level-two residual bound.

Statement: let `2 ≤ p ≤ P` and let `⟨H_p⟩` be the sum over the pairs `i + j = p` of
`⟨(Y_i·d)Y_j⟩ + ⟨divProduct i j⟩ + (B_i·d)B_j`. If in the seminorm `U n` each first term is at
most `K L` times the product of the entries `Y` of the two levels, each second term at most
`K L` times the entry `osc` of level `i` times the entry `Y` of level `j`, each third term at most
`K L` times the product of the two entries `mean`, all entries at the order `n + 1`, and at
`p = 2` the residual of the parent is at most its constant times `freq^{-5/2}`, then the entry
`meanSource n p` of the table satisfies the inequality `meanForcing` of
`HierarchyNormRecurrence`. The proof is the triangle inequality for the seminorm over the finite
sum. -/
theorem HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq_withResidualLoss
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    {P p : ℕ} (hp : p ∈ Finset.Icc 2 P) (n : ℕ) (completionSwitch residual : E)
    {freq L K : ℝ} (hf : 0 ≤ freq) (meanResidualLoss : Option ℝ)
    (U W : ℕ → Seminorm ℝ E) (pressureNorm : ℕ → Seminorm ℝ Q) (divProduct : ℕ → ℕ → E)
    (hAverage : A.average (A.sourceBeforeMean u P completionSwitch p) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p,
        (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) + A.average (divProduct ij.1 ij.2) +
          A.labelAdv (u.B ij.1) (u.B ij.2))) :
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf
      (fun j => U j) (fun j => W j) (fun j => pressureNorm j)
      (fun j => apply_nonneg (U j)) (fun j => apply_nonneg (W j)) (fun j => apply_nonneg (pressureNorm j))
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2))) ≤
        K * L * (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.average (divProduct ij.1 ij.2)) ≤
        K * L * (s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.labelAdv (u.B ij.1) (u.B ij.2)) ≤
        K * L * (s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)) →
    (p = 2 → U n residual ≤ hierarchyParentResidualConstant K meanResidualLoss * freq ^ hierarchyMeanExponent 2) →
    s.meanSource n p ≤ K * L *
      (∑ ij ∈ hierarchyLevelPairs P 0 p,
        (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)) +
      (if p = 2 then hierarchyParentResidualConstant K meanResidualLoss * freq ^ hierarchyMeanExponent 2 else 0) := by
  classical
  intro s hYY hdiv hBB hR
  let N := U n
  let a (ij : ℕ × ℕ) := A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2))
  let b (ij : ℕ × ℕ) := A.average (divProduct ij.1 ij.2)
  let c (ij : ℕ × ℕ) := A.labelAdv (u.B ij.1) (u.B ij.2)
  let Pairs := hierarchyLevelPairs P 0 p
  have hp₁ : p ≠ 1 := by have := (Finset.mem_Icc.mp hp).1; omega
  have hSum : N (∑ ij ∈ Pairs, (a ij + b ij + c ij)) ≤ ∑ ij ∈ Pairs, N (a ij + b ij + c ij) := by
    let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
    exact norm_sum_le Pairs (fun ij => a ij + b ij + c ij)
  change (if p = 1 then 0 else N (-A.average (A.sourceBeforeMean u P completionSwitch p) -
    (if p = 2 then residual else 0))) ≤ _
  rw [ite_eq_right hp₁, hAverage, sub_eq_add_neg, ← neg_add, map_neg_eq_map]
  apply (map_add_le_add N _ _).trans
  apply add_le_add
  · rw [Finset.mul_sum]
    refine hSum.trans (Finset.sum_le_sum fun ij hij => ?_)
    calc
      _ ≤ N (a ij) + N (b ij) + N (c ij) :=
        (map_add_le_add N _ _).trans (add_le_add (map_add_le_add N _ _) le_rfl)
      _ ≤ _ := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (hYY ij hij) (hdiv ij hij)) (hBB ij hij)
  · by_cases h : p = 2
    · simpa [h] using hR h
    · simp [h]

/-- The spatial source estimate retains a unit parent-residual loss. -/
theorem HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    {P p : ℕ} (hp : p ∈ Finset.Icc 2 P) (n : ℕ) (completionSwitch residual : E)
    {freq L K : ℝ} (hf : 0 ≤ freq)
    (U W : ℕ → Seminorm ℝ E) (pressureNorm : ℕ → Seminorm ℝ Q) (divProduct : ℕ → ℕ → E)
    (hAverage : A.average (A.sourceBeforeMean u P completionSwitch p) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p,
        (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) + A.average (divProduct ij.1 ij.2) +
          A.labelAdv (u.B ij.1) (u.B ij.2))) :
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf
      (fun j => U j) (fun j => W j) (fun j => pressureNorm j)
      (fun j => apply_nonneg (U j)) (fun j => apply_nonneg (W j)) (fun j => apply_nonneg (pressureNorm j))
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2))) ≤
        K * L * (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.average (divProduct ij.1 ij.2)) ≤
        K * L * (s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      U n (A.labelAdv (u.B ij.1) (u.B ij.2)) ≤
        K * L * (s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)) →
    (p = 2 → U n residual ≤ K * freq ^ hierarchyMeanExponent 2) →
    s.meanSource n p ≤ K * L *
      (∑ ij ∈ hierarchyLevelPairs P 0 p,
        (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)) +
      (if p = 2 then K * freq ^ hierarchyMeanExponent 2 else 0) :=
  HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq_withResidualLoss
    A u hp n completionSwitch residual hf none U W pressureNorm divProduct hAverage

/-- Extract the exact selected mean solution and its forcing norm.

Statement: let `2 ≤ p ≤ P`. If the mean solver satisfies `U n B ≤ L · U (n + 1) f` for every
admissible source `f` with output `B`, then in the table of the constructed profiles
`mean n p ≤ L · meanSource (n + 1) p`. This is the inequality `meanSolve` of the recurrence, the
form of the mean estimate (5.12) with its loss of one derivative. The proof uses that `B_p` is
the output of the solver on the source `-⟨H_p⟩`, minus the residual at `p = 2`
(`construct_mean_selected`). -/
theorem FiniteHierarchySolvers.construct_meanSolve_bound {A : HierarchyOperators E Q}
    (S : FiniteHierarchySolvers A) {P p : ℕ} (hp : p ∈ Finset.Icc 2 P)
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq L : ℝ} (hf : 0 ≤ freq)
    (U W : ℕ → Seminorm ℝ E) (pressureNorm : ℕ → Seminorm ℝ Q) (n : ℕ)
    (hSolve : ∀ f hf, U n (S.solveMean f hf).val.B ≤ L * U (n + 1) f) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf
      (fun j => U j) (fun j => W j) (fun j => pressureNorm j)
      (fun j => apply_nonneg (U j)) (fun j => apply_nonneg (W j)) (fun j => apply_nonneg (pressureNorm j))
    s.mean n p ≤ L * s.meanSource (n + 1) p := by
  intro u s
  let H := A.sourceBeforeMean u P completionSwitch p
  let f := -A.average H - (if p = 2 then residual else 0)
  obtain ⟨hf', heq, _⟩ := S.construct_mean_selected hp completionSwitch residual hR leading
  change u.B p = (S.solveMean f hf').val.B at heq
  have hp₁ : p ≠ 1 := by have := (Finset.mem_Icc.mp hp).1; omega
  change U n (u.B p) ≤ L * (if p = 1 then 0 else U (n + 1) f)
  rw [heq, ite_eq_right hp₁]
  exact hSolve f hf'

/-- The two seed-zero conditions are exact for the selected finite recursion.

Statement: for `P ≥ 1`, in the table of the constructed profiles the entries `oscSource n 1`,
`meanSource n 1`, `mean n 1` and `completion n 0` are zero. This is the clause `seedZeros` of the
recurrence: level one has no sources and no mean, and there is no correction of level zero. The
proof reads `B_1 = 0` and `C_0 = 0` from the construction. -/
theorem FiniteHierarchySolvers.construct_measured_seedZeros {A : HierarchyOperators E Q}
    (S : FiniteHierarchySolvers A) {P : ℕ} (hP : 1 ≤ P)
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq : ℝ} (hf : 0 ≤ freq)
    (U W : ℕ → Seminorm ℝ E) (pressureNorm : ℕ → Seminorm ℝ Q) (n : ℕ) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf
      (fun j => U j) (fun j => W j) (fun j => pressureNorm j)
      (fun j => apply_nonneg (U j)) (fun j => apply_nonneg (W j)) (fun j => apply_nonneg (pressureNorm j))
    s.oscSource n 1 = 0 ∧ s.meanSource n 1 = 0 ∧ s.mean n 1 = 0 ∧ s.completion n 0 = 0 := by
  intro u s
  obtain ⟨_, _, hB, _⟩ := S.construct_leading P completionSwitch residual hR leading
  obtain ⟨_, hC, _, _, _⟩ := S.construct_eq_zero_of_index hP (.inl rfl)
    completionSwitch residual hR leading
  change u.B 1 = 0 at hB
  change u.C 0 = 0 at hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [s, HierarchyMeasuredLevels.ofProfiles]
  · simp [s, HierarchyMeasuredLevels.ofProfiles]
  · change U n (u.B 1) = 0
    rw [hB, map_zero]
  · change W n (u.C 0) = 0
    rw [hC, map_zero]

/-- Individual retained source estimates, with the same parent power for
all derivative orders and levels.

The fields are, for the levels `2 ≤ p ≤ P` and the orders `n + 1 ≤ H`: `mean_exact`, the formula
for `⟨H_p⟩` as the sum over `i + j = p` of `⟨(Y_i·d)Y_j⟩ + ⟨divProduct i j⟩ + (B_i·d)B_j`;
`relay_centered`, the zero mean of the linear term; `mean_YY`, `mean_divY` and `mean_BB`, the
bounds of the three mean terms in the seminorm `U n`; `residual_bound` for the residual of the
parent; `relay_bound` for the linear term, with the factor `freq^{-1}`; `slow_centered` for the
centered label advections; `fast_completion` and `fast_mean` for the two phase advections, with
the factor `freq^{3/2}`, in the seminorm `W n`. Each bound has the constant `K L` and a product of
two entries of the table `s`. These are the estimates that the proof of Theorem 5.6 makes term by
term; `construct_normRecurrence_from_terms` turns them into the recurrence. -/
structure HierarchySourceTermBounds (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    (completionSwitch residual : E) (divProduct : ℕ → ℕ → E)
    (U W : ℕ → Seminorm ℝ E) (s : HierarchyMeasuredLevels) (freq L K : ℝ) (P H : ℕ)
    (meanResidualLoss : Option ℝ := none) : Prop where
  mean_exact : ∀ p ∈ Finset.Icc 2 P, A.average (A.sourceBeforeMean u P completionSwitch p) =
    ∑ ij ∈ hierarchyLevelPairs P 0 p,
      (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) + A.average (divProduct ij.1 ij.2) +
        A.labelAdv (u.B ij.1) (u.B ij.2))
  relay_centered : ∀ p ∈ Finset.Icc 2 P, A.average (A.relayAtLevel u completionSwitch p) = 0
  mean_YY : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 0 p,
    U n (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2))) ≤ K * L *
      (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2)
  mean_divY : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 0 p,
    U n (A.average (divProduct ij.1 ij.2)) ≤ K * L * (s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2)
  mean_BB : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 0 p,
    U n (A.labelAdv (u.B ij.1) (u.B ij.2)) ≤ K * L * (s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)
  residual_bound : ∀ n, n + 1 ≤ H → U n residual ≤
    hierarchyParentResidualConstant K meanResidualLoss * freq ^ hierarchyMeanExponent 2
  relay_bound : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
    W n (A.relayAtLevel u completionSwitch p) ≤ K * L *
      (freq ^ (-1 : ℝ) * (s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)))
  slow_centered : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 0 p,
    W n (A.labelProduct u ij - A.average (A.labelProduct u ij)) ≤
      K * L * (s.Z (n + 1) ij.1 * s.Z (n + 1) ij.2)
  fast_completion : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 1 p,
    W n (A.completionPhaseProduct u ij - A.average (A.completionPhaseProduct u ij)) ≤
      (K * L * freq ^ (3 / 2 : ℝ)) * (s.completion n (ij.1 - 1) * s.Y (n + 1) ij.2)
  fast_mean : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P, ∀ ij ∈ hierarchyLevelPairs P 1 p,
    W n (A.meanPhaseProduct u ij) ≤
      (K * L * freq ^ (3 / 2 : ℝ)) * (s.mean n ij.1 * s.Y (n + 1) ij.2)

set_option maxHeartbeats 2600000 in
/-- The selected construction satisfies the quantitative recurrence from
its linear solves and the individual source bounds.

Statement: let `P ≥ 1`, `freq, L, K ≥ 0`, and let `U n`, `W n` be seminorms on the velocity
profiles and `pressureNorm n` seminorms on the pressures. Assume, for the profiles `u` of the
ordered construction and their table `s`: the leading wave satisfies
`W n V_1 + freq · pressureNorm n 𝗽_1 ≤ K L freq^{-5/4}` for `n ≤ H`; the mean solver satisfies
`U n B ≤ K L · U (n + 1) f` and the completion `W n (C[v]) ≤ K L freq^{-1} · W (n + 1) v` on
profiles `v` of zero mean, for `n + 1 ≤ H`; `s.osc n p ≤ K L · s.oscSource n p` for `n ≤ H` and
`2 ≤ p ≤ P`; and `HierarchySourceTermBounds` holds. Then `HierarchyNormRecurrence s freq L K P H`
holds.

The induction over the levels (`hierarchy_level_bounds`) needs exactly this recurrence, so this
theorem is the bridge between the estimates of single terms and Theorem 5.6. The proof checks the
nine clauses of the recurrence one by one: each profile of the construction is the output of a
solver on its source, and the two sources are bounded by the term bounds. -/
theorem FiniteHierarchySolvers.construct_normRecurrence_from_terms {A : HierarchyOperators E Q}
    (S : FiniteHierarchySolvers A) {P H : ℕ} (hP : 1 ≤ P)
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq L K : ℝ} (hf : 0 ≤ freq) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (U W : ℕ → Seminorm ℝ E) (pressureNorm : ℕ → Seminorm ℝ Q)
    (divProduct : ℕ → ℕ → E)
    (hSeed : ∀ n ≤ H, W n leading.V + freq * pressureNorm n leading.p ≤
      K * L * freq ^ hierarchyOscExponent 1)
    (hMean : ∀ n, n + 1 ≤ H → ∀ f hf, U n (S.solveMean f hf).val.B ≤ K * L * U (n + 1) f)
    (hComplete : ∀ n, n + 1 ≤ H → ∀ v, A.average v = 0 →
      W n (S.complete v) ≤ K * L * freq ^ (-1 : ℝ) * W (n + 1) v) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf
      (fun j => U j) (fun j => W j) (fun j => pressureNorm j)
      (fun j => apply_nonneg (U j)) (fun j => apply_nonneg (W j)) (fun j => apply_nonneg (pressureNorm j))
    (∀ n ≤ H, ∀ p ∈ Finset.Icc 2 P, s.osc n p ≤ K * L * s.oscSource n p) →
    HierarchySourceTermBounds A u completionSwitch residual divProduct U W s freq L K P H →
    HierarchyNormRecurrence s freq L K P H := by
  intro u s hOsc hTerms
  obtain ⟨hV, hp, _, _⟩ := S.construct_leading P completionSwitch residual hR leading
  change u.V 1 = leading.V at hV
  change u.p 1 = leading.p at hp
  -- the mean of each level is the output of the mean solver on its measured source
  have hChosenMean : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
      s.mean n p ≤ K * L * s.meanSource (n + 1) p := by
    intro n hn p hpm
    exact S.construct_meanSolve_bound hpm completionSwitch residual hR leading hf U W pressureNorm n (hMean n hn)
  -- every oscillation has zero phase mean, so the completion bound applies to it
  have htransverse (p : ℕ) (hpm : p ∈ Finset.Icc 1 P) : A.average (u.V p) = 0 := by
    by_cases h₁ : p = 1
    · subst p
      rw [hV]
      exact leading.average_V
    · have hpy : p ∈ Finset.Icc 2 P := by
        obtain ⟨hp₁, hpP⟩ := Finset.mem_Icc.mp hpm
        exact Finset.mem_Icc.mpr ⟨by omega, hpP⟩
      obtain ⟨hs, hv, _⟩ := S.construct_transverse_selected hpy completionSwitch residual hR leading
      change u.V p = _ at hv
      rw [hv]
      exact (S.solveTransverse _ hs).val.average_V
  -- the clauses of the recurrence: seed, mean source, oscillatory source, completion, `Y`, `Z`
  refine ⟨?_, S.construct_measured_seedZeros hP completionSwitch residual hR leading hf U W pressureNorm,
    ?_, hChosenMean, ?_, hOsc, ?_, ?_, ?_⟩
  · intro n hn
    change W n (u.V 1) + freq * pressureNorm n (u.p 1) ≤ _
    rw [hV, hp]
    exact hSeed n hn
  · intro n hn p hpm
    exact HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq A u hpm n completionSwitch residual
      hf U W pressureNorm divProduct (hTerms.mean_exact p hpm) (hTerms.mean_YY n hn p hpm)
      (hTerms.mean_divY n hn p hpm) (hTerms.mean_BB n hn p hpm) (fun _ => hTerms.residual_bound n hn)
  · intro n hn p hpm
    exact HierarchyMeasuredLevels.ofProfiles_oscForcing A u hpm n completionSwitch residual hf U W
      (fun j => pressureNorm j) (fun j => apply_nonneg (pressureNorm j)) (hTerms.relay_centered p hpm)
      (hTerms.relay_bound n hn p hpm) (hTerms.slow_centered n hn p hpm) (hTerms.fast_completion n hn p hpm)
      (hTerms.fast_mean n hn p hpm)
  · intro n hn p hpm
    have hc := S.construct_completion hpm completionSwitch residual hR leading
    change u.C p = S.complete (u.V p) at hc
    change W n (u.C p) ≤ K * L * freq ^ (-1 : ℝ) * (W (n + 1) (u.V p) + freq * pressureNorm (n+1) (u.p p))
    rw [hc]
    exact (hComplete n hn _ (htransverse p hpm)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg _ _))) (by positivity))
  · intro n _ p _
    change W n (u.V p + u.C (p - 1)) ≤ W n (u.V p) + freq * pressureNorm n (u.p p) + W n (u.C (p - 1))
    exact (map_add_le_add (W n) _ _).trans
      (add_le_add (le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg _ _))) le_rfl)
  · intros
    rfl

end Algebra

end TorusEuler
