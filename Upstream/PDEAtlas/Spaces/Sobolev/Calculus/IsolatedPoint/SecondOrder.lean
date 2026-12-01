/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
public import PDE.Spaces.Sobolev.Calculus.Slicing.HigherOrder
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Spaces.Sobolev.GraphSpace.Local.Definitions
public import PDE.FDeriv.Calculus

/-!
# A point is removable for `W^{2,p}_loc`

## Motivation

A numerical profile is smooth away from the origin and only Lipschitz there. A paper may still
ask for `H²_loc`. When does a function that is `C²` off one point belong to `W^{2,p}_loc`?

## The idea

In dimension at least two, when the function and its classical first and second partial
derivatives are in `Lᵖ` on bounded sets. Almost every coordinate line misses the point, so a
function that is `C¹` off the point has its classical partial derivatives as weak derivatives
as soon as both are locally integrable. Apply this to the function and to each of its first
partial derivatives. On a bounded open set this gives an element of `W^{1,p}` for the function
and one for each first derivative, and the two fit: the bundles of the first derivatives
assemble to an element of `W^{2,p}`.

## Main results

* `SobolevSpace.locallyIntegrableOn_univ_of_memLp` (scope: all functions, `p ≥ 1`): a function
  in `Lᵖ` on every open set with compact closure is locally integrable.
* `SobolevSpace.isLocallyWkpOn_two_of_contDiffAt_off_zero` (scope: all functions on `ℝⁿ⁺¹`,
  `n ≥ 1`, that are `C²` off the origin, `p ≥ 1`): the function is in `W^{2,p}_loc`.

## Relations

The weak derivatives are `hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero`, the two
first-order elements are `GraphSpace.exists_of_weakDerivative_coordinates`, and the assembly is
`GraphSpace.exists_succOrder_of_firstDerivatives`. It belongs next to
`PDE/Spaces/Sobolev/Calculus/IsolatedPoint.lean`.

## What stays open

Orders above two, by the same assembly, and a point other than the origin.
-/

@[expose] public noncomputable section

namespace SobolevSpace

open MeasureTheory Set GraphSpace
open scoped ENNReal Sobolev

/-- A function that is in `Lᵖ`, `p ≥ 1`, on every open set with compact closure is locally
integrable. -/
theorem locallyIntegrableOn_univ_of_memLp {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℝ^n → ℝ}
    (h : ∀ V : Set (ℝ^n), IsOpen V → IsCompact (closure V) → MemLp g p (domainMeasure n V)) :
    LocallyIntegrableOn g univ volume := by
  rw [locallyIntegrableOn_univ]
  intro x
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self one_pos
  have hV := memLp_locallyIntegrableOn_domain (h (Metric.ball x 1) Metric.isOpen_ball
    ((isCompact_closedBall x 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall)) hp x hx
  rwa [Metric.isOpen_ball.nhdsWithin_eq hx] at hV

/-- **A point is removable for `W^{2,p}_loc`.** A function on `ℝⁿ⁺¹`, `n ≥ 1`, that is `C²` away
from the origin, with the function and its classical first and second partial derivatives in
`Lᵖ` on every open set with compact closure, is in `W^{2,p}_loc(ℝⁿ⁺¹)`. Nothing is assumed at
the origin. -/
theorem isLocallyWkpOn_two_of_contDiffAt_off_zero {n : ℕ} [NeZero n] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ^(n + 1) → ℝ} (hf : ∀ x : ℝ^(n + 1), x ≠ 0 → ContDiffAt ℝ 2 f x)
    (h0 : ∀ V : Set (ℝ^(n + 1)), IsOpen V → IsCompact (closure V) →
      MemLp f p (domainMeasure (n + 1) V))
    (h1 : ∀ i, ∀ V : Set (ℝ^(n + 1)), IsOpen V → IsCompact (closure V) →
      MemLp (PDE.partialDeriv i f) p (domainMeasure (n + 1) V))
    (h2 : ∀ i j, ∀ V : Set (ℝ^(n + 1)), IsOpen V → IsCompact (closure V) →
      MemLp (PDE.partialDeriv j (PDE.partialDeriv i f)) p (domainMeasure (n + 1) V)) :
    IsLocallyWkpOn 2 p univ f := by
  intro V hV hcompact _
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hw1 (i : Fin (n + 1)) : HasWeakDerivativeOn V [i] f (PDE.partialDeriv i f) :=
    (hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero
      (fun x hx ↦ (hf x hx).of_le (by norm_num)) (locallyIntegrableOn_univ_of_memLp hp h0) i
      (locallyIntegrableOn_univ_of_memLp hp (h1 i))).mono hV.measurableSet (subset_univ V)
  have hw2 (i j : Fin (n + 1)) : HasWeakDerivativeOn V [j] (PDE.partialDeriv i f)
      (PDE.partialDeriv j (PDE.partialDeriv i f)) :=
    (hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero
      (fun x hx ↦ PDE.contDiffAt_partialDeriv 1 (by exact_mod_cast hf x hx) i)
      (locallyIntegrableOn_univ_of_memLp hp (h1 i)) j
      (locallyIntegrableOn_univ_of_memLp hp (h2 i j))).mono hV.measurableSet (subset_univ V)
  obtain ⟨U, hU0, hU1⟩ := exists_of_weakDerivative_coordinates
    ((h0 V hV hcompact).toLp f) (fun i ↦ (h1 i V hV hcompact).toLp _)
    (fun i ↦ (hw1 i).congr_ae (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm)
  have hY (i : Fin (n + 1)) := exists_of_weakDerivative_coordinates
    ((h1 i V hV hcompact).toLp _) (fun j ↦ (h2 i j V hV hcompact).toLp _)
    (fun j ↦ (hw2 i j).congr_ae (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm)
  choose Y hY0 _ using hY
  obtain ⟨W, hW⟩ := exists_succOrder_of_firstDerivatives (by norm_num : 0 < 1) U Y
    (fun i ↦ by rw [firstDerivIndex_one]; exact (hY0 i).trans (hU1 i).symm)
  refine ⟨W, hW.trans ?_⟩
  rw [show ((U : WkpAmbientOn (n + 1) 1 p V) (baseIndex (n + 1) 1) : DerivLp (n + 1) p V) =
    (h0 V hV hcompact).toLp f from hU0]
  exact MemLp.coeFn_toLp _

end SobolevSpace
