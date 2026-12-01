/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Program

/-!
# The row check of the eigenpair residual on the rows of the program

## Motivation

`eigenRowCheck` takes the 53 node variables as a function of the node and of the index. The
kernel forms each factor row once, because it caches reductions by term. Compiled code does
not: it would form a factor row again at every node. Which form of the check serves both?

## The idea

`eigenProgramRowCheck` takes the 39 factor rows and the ten numbers of column 0 as functions of
their index and is `eigenRowCheck` on `eigenNodeVars` by definition. For compiled code it is
replaced by `eigenProgramRowCheckFast`, which first stores the 39 rows and the ten numbers in
two arrays. `eigenFactorRows` is the function of the 39 rows of the program: the ten rows of
the profile, then the 29 rows of the stored odd field.

## Main results

All for every size, all tables and all rows (scope: all).

* `eigenFactorRows`: the 39 factor rows of a `β` row.
* `eigenProgramRowCheck`, `eigenProgramRowCheck_eq`: the check, and its form as
  `eigenRowCheck` on `eigenProgramVars`.
* `eigenProgramRowCheckFast`, `eigenProgramRowCheck_eq_eigenProgramRowCheckFast`: the form that
  compiled code runs.

## Relations

This is the twin of `Exact.Residual.rowCheckFast` and `rowCheck_eq_rowCheckFast` of the (4.65)
certificate. `eigenRowCheck`, `eigenNodeVars` are those of `EigenResidual.RowCheck`;
`eigenProgramVars`, `eigenRow`, `firstScalar`, `profileFactor` those of
`EigenResidual.Program`. `EigenResidual.RowBounds` states the check of a row with it.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ}

/-- The 39 factor rows of the `β` row `j`: for `t < 10` the row `profileFactor t` of the
profile's program, for `10 ≤ t < 39` the row `t - 10` of the stored odd field. -/
def eigenFactorRows (T : ThetaTables Lp P) (O : OddTables L) (N Mp M lit : ℕ)
    (pRad pPol pSw pPr radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  cond (Nat.blt t 10) (T.programRow N Mp lit pRad pPol pSw pPr j (profileFactor t))
    (eigenRow T O N M lit radRow polRow swRow prRow j (t - 10))

/-- The row check on the words `sb`, `cb` of the `β` node, the words `st`, `ct` of the `θ`
nodes, the 39 factor rows `F` and the ten numbers `c0` of column 0. -/
def eigenProgramRowCheck (P : ℕ) (weight : ℕ → ℕ) (sb cb : ℕ) (st ct F c0 : ℕ → ℕ)
    (stored tol : ℕ → ℕ) : Bool :=
  eigenRowCheck P weight (eigenNodeVars sb cb st ct F c0) stored tol

/-- The check on the rows of the program is `eigenRowCheck` on `eigenProgramVars`, for all
tables, sizes, rows and stored numbers. -/
theorem eigenProgramRowCheck_eq (T : ThetaTables Lp P) (O : OddTables L) (N Mp M lit : ℕ)
    (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ) (j : ℕ)
    (stored tol : ℕ → ℕ) :
    eigenProgramRowCheck P T.weight (betaWord N lit 1 1 j) (betaWord N lit 0 1 j)
        (betaWord P T.lit 1 1) (betaWord P T.lit 0 1)
        (eigenFactorRows T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow j)
        (firstScalar N M lit a0Row b0Row j) stored tol =
      eigenRowCheck P T.weight
        (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow a0Row
          b0Row j) stored tol :=
  rfl

/-- `eigenProgramRowCheck` with the 39 factor rows and the ten numbers of column 0 computed
once, for compiled code: a compiled call evaluates the two functions again at every node. -/
def eigenProgramRowCheckFast (P : ℕ) (weight : ℕ → ℕ) (sb cb : ℕ) (st ct F c0 : ℕ → ℕ)
    (stored tol : ℕ → ℕ) : Bool :=
  let a := Array.ofFn (n := 39) fun t ↦ F t
  let c := Array.ofFn (n := 10) fun i ↦ c0 i
  eigenProgramRowCheck P weight sb cb st ct (fun t ↦ if h : t < a.size then a[t] else F t)
    (fun i ↦ if h : i < c.size then c[i] else c0 i) stored tol

/-- Compiled code evaluates `eigenProgramRowCheck` as `eigenProgramRowCheckFast`; proofs and
kernel checks are unchanged. -/
@[csimp] theorem eigenProgramRowCheck_eq_eigenProgramRowCheckFast :
    @eigenProgramRowCheck = @eigenProgramRowCheckFast := by
  funext P weight sb cb st ct F c0 stored tol
  unfold eigenProgramRowCheckFast
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
