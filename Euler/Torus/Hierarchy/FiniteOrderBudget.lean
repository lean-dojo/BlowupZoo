/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyFiniteOrderBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.DepthAssembly
public import Euler.Torus.Schedule.ThresholdSelection

/-!
# One order budget and one constant for all levels up to the depth

The induction over the levels loses three derivative orders per level.
`TorusEuler.hierarchy_level_bounds_through_depth`: if a table of norms satisfies
`TorusEuler.HierarchyNormRecurrence` through the order `m + 3P`, with `freq, L, K ≥ 1` and
`L^6 freq^{-1/12} ≤ 1`, then every level `1 ≤ p ≤ P` satisfies `TorusEuler.HierarchyLevelBound` at
every order `n ≤ m`, with one constant. The constant is `TorusEuler.hierarchyLevelConstant` at the
last level `P`, since the constants increase with the level. `Euler.Torus.Induction.ProfileBounds`
and `Euler.Torus.Paper.HierarchyDepthGeneral` use it.

## Motivation

How many derivative orders of the analytic estimates does the expansion of depth `P` use, and
can all its levels be bounded with one constant? Theorem 5.6 of the paper (Section 5.5) bounds
every level at every order, and each level uses estimates of the lower levels at higher orders.
This module states the uniform derivative-order and parent-loss budget for the solved depth: the
bounds (5.34) to (5.36) at all orders up to `m` and all levels up to `P` follow from the
recurrence between the norms known through the order `m + 3P`. The estimates of a step of the
construction of Theorem 1.1 use the bounds in this form.

## The idea

The induction over the levels loses three derivative orders per level: one for the source of the
mean, one for the mean solve, and one for the divergence correction of the new oscillation. Level
`p` at the order `n` therefore needs the recurrence through the order `n + 3(p - 1) + 1`, which is
at most `m + 3P` for `n ≤ m` and `p ≤ P`. The constants of the levels increase with the level, so
the constant of level `P` serves for all of them.

## Main results

* **lemma** `TorusEuler.hierarchy_level_bounds_through_depth`: for every table of norms that
  satisfies `TorusEuler.HierarchyNormRecurrence` through the order `m + 3P`, with `freq ≥ 1`,
  `L ≥ 1`, `K ≥ 1` and `L^6 freq^{-1/12} ≤ 1`: every level `1 ≤ p ≤ P` satisfies
  `TorusEuler.HierarchyLevelBound` at every order `n ≤ m`, with the one constant
  `hierarchyLevelConstant P K P`.

## Relations

The theorem is a corollary of `TorusEuler.hierarchy_level_bounds`
(`Euler.Torus.Hierarchy.LevelBounds`) and of the monotonicity of the constants
(`TorusEuler.hierarchyLevelConstant_monotone`). It is used in `Euler.Torus.Induction.ProfileBounds`
for the stages of the construction and in `Euler.Torus.Paper.HierarchyDepthGeneral` for the
statement of Theorem 5.6.

## What stays open

The recurrence is a hypothesis; `Euler.Torus.Hierarchy.ConcreteRecurrence` and
`Euler.Torus.Hierarchy.SelectedRecurrence` supply it. The statement is for a finite range of
orders. The paper's "every order" is obtained by applying it for each `m`, with constants that
depend on `m` and on `P`.
-/

@[expose] public section

namespace TorusEuler

/-- A single finite order budget controls every requested order through the
retained depth. The internal derivative reserve is included in the order
argument of the analytic cost table.

Statement: let the table `s` satisfy `HierarchyNormRecurrence s freq L K P (m + 3P)`, with
`freq ≥ 1`, `L ≥ 1`, `K ≥ 1` and `L^6 freq^{-1/12} ≤ 1`. Then for every order `n ≤ m` and every
level `1 ≤ p ≤ P` the bounds `HierarchyLevelBound s freq L (hierarchyLevelConstant P K P) n p`
hold: the oscillation, the mean, the divergence correction and the two sources of level `p` have
the sizes (5.34) to (5.36), with a constant that depends on `P` and `K` only. The estimates of a
step use it with `m` the number of orders that they need. It is `hierarchy_level_bounds`, whose
order condition `n + 3(p - 1) + 1 ≤ m + 3P` holds here, followed by the monotonicity of the
constant in the level. -/
theorem hierarchy_level_bounds_through_depth {s : HierarchyMeasuredLevels} {freq L K : ℝ}
    {P m : ℕ} (rec : HierarchyNormRecurrence s freq L K P (m + 3 * P))
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    ∀ n ≤ m, ∀ p ∈ Finset.Icc 1 P,
      HierarchyLevelBound s freq L (hierarchyLevelConstant P K P) n p := by
  intro n hn p hp
  obtain ⟨hp₁,hpP⟩ := Finset.mem_Icc.mp hp
  exact (hierarchy_level_bounds rec hf hL hK hsmall p hp₁ hpP n (by omega)).mono hf hL
    (hierarchyLevelConstant_monotone (zero_le_one.trans hK) hpP)

end TorusEuler
