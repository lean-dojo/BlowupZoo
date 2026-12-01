/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Moments
public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifferenceMeanValue
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Differences

/-!
# Derivatives of every order of a table from differences at the nodes of a grid

## Motivation

A table `TrigPoly2 Mβ Mθ` is known at the nodes of a grid. How large can its derivative of order
`m` in one variable and its mixed derivatives be, on the plane and on one cell, and how far can
such a derivative be from a given constant on one cell?

## The idea

The centred difference of order `m` of a section at a node is its derivative of order `m` there,
up to `m h² / 24` times the derivative of order `m + 2`. Between the nodes the cell estimate
costs `h² / 8` times the same derivative along the section and `h'² / 8` times a second
derivative across it. The module pays for these higher derivatives in three ways.

By frequencies. Bernstein's inequality bounds a derivative two orders up by the square of the
frequency times the derivative itself. If the differences at all nodes of the quarter period are
at most `S`, the derivative of order `m` is at most `S / (1 - ρ)` on the plane, with
`ρ = ((m + 3) / 24) (M h)² + (M' h')² / 8`. A table with a parity about `0` and about `π/2` in
each variable gives every derivative table such parities, so the nodes of the quarter period
are enough. With a bound `Γ` of the derivative on the plane the same steps give `S + ρ Γ` on one
cell, from the differences at its four corners.

By explicit bounds, against a constant. Apply the two steps to the function `∂^m p - b` for a
number `b`. If the four differences at the corners of a cell are within `ν` of `b`, then on the
cell `|∂^m p - b| ≤ ν + ((m + 3) / 24) h² Γ₀ + (h'² / 8) Γ₁`, where `Γ₀` bounds the derivative of
order `m + 2` along the section and `Γ₁` the second derivative of `∂^m p` across it. No
frequency enters. On a fine grid the bound is small where the derivative is close to `b`, also
where the derivative itself is large.

For mixed derivatives. The difference of order `n` in `θ` of the sections of `p`, at a fixed
centre, is a trigonometric sum in `β` of the degree of `p`. Its derivative of order `m` in `β`
is the same difference of the table `∂_β^m p`, and this is a value of `∂_θ^n ∂_β^m p` by the
mean value theorem for differences. So the mixed difference `D_β^m D_θ^n p` at a node is the
difference `D_θ^n (∂_β^m p)` up to `(m hβ² / 24) Mβ² G`, for every bound `G` of the mixed
derivative. The first way then applies to the table `∂_β^m p` and gives
`|∂_θ^n ∂_β^m p| ≤ S / (1 - ρ)` with
`ρ = ((n + 3) / 24) (Mθ hθ)² + (Mβ hβ)² / 8 + (m / 24) (Mβ hβ)²`.

## Main results

* `Approximation.centralDiff_mem_trigSums` (all functions whose sections are trigonometric
  sums, all orders): a centred difference of sections is a trigonometric sum in the other
  variable.
* `Approximation.hasDerivAt_centralDiff_of_hasDerivAt` (all functions, all orders): a centred
  difference commutes with a derivative in a parameter.
* `Approximation.centralDiff_four`, `Approximation.centralDiff_two_centralDiff_two` (all
  functions, all steps): the centred fourth difference as five values and the mixed second
  difference as nine values.
* `TrigPoly2.dβ_dθ_comm`, `TrigPoly2.iterate_dβ_iterate_dθ_comm` (all tables over a field, all
  orders): the derivatives in `β` and in `θ` commute. `TrigPoly2.dβ_dβ_dθ_dθ_comm` is the case
  of the orders `(2, 2)`, written out.
* `TrigPoly2.ParityAtβ.iterate_dβ`, `TrigPoly2.ParityAtθ.iterate_dβ`,
  `TrigPoly2.ParityAtθ.iterate_dθ`, `TrigPoly2.ParityAtβ.iterate_dθ` (all tables, all orders):
  the parities of the iterated derivative tables.
* `TrigPoly2.hasDerivAt_eval_iterate_dβ`, `TrigPoly2.hasDerivAt_eval_iterate_dθ`,
  `TrigPoly2.iteratedDeriv_centralDiff_eval_β` (all tables, all orders): the chain of the
  derivative tables, and differences in `θ` under derivatives in `β`.
* `TrigPoly2.abs_eval_iterate_dβ_le_div_of_quadrant_differences`,
  `TrigPoly2.abs_eval_iterate_dθ_le_div_of_quadrant_differences` (all tables with parities at
  `0` and `π/2`, all orders `m`): `|∂^m p| ≤ S / (1 - ρ)` on the plane from the differences at
  the nodes of the quarter period.
* `TrigPoly2.abs_eval_iterate_dβ_le_add_of_cell_differences`,
  `TrigPoly2.abs_eval_iterate_dθ_le_add_of_cell_differences` (all tables, all orders, all
  cells): `|∂^m p| ≤ S + ρ Γ` on a cell.
* `TrigPoly2.abs_eval_iterate_dβ_sub_le_of_cell_differences`,
  `TrigPoly2.abs_eval_iterate_dθ_sub_le_of_cell_differences` (all tables, all orders, all
  cells, all constants `b`): the derivative of order `m` against a constant on a cell.
  `TrigPoly2.abs_eval_dβ_dβ_sub_le_of_cell_differences` and
  `TrigPoly2.abs_eval_dθ_dθ_sub_le_of_cell_differences` are the case of order two, with the
  constant `5/24` and the same mixed table `dθ (dθ (dβ (dβ p)))` in both.
* `TrigPoly2.abs_centralDiff_centralDiff_sub_centralDiff_iterate_dβ_le` (all tables, all orders
  `(m, n)`, all points): a mixed difference against the difference of the derivative table.
* `TrigPoly2.abs_eval_iterate_dθ_iterate_dβ_le_add_of_cell_differences` (all tables, all
  orders, all cells) and
  `TrigPoly2.abs_eval_iterate_dθ_iterate_dβ_le_div_of_quadrant_differences` (all tables with
  parities at `0` and `π/2`, all orders): the mixed derivative on a cell and on the plane.
  `TrigPoly2.abs_eval_dθ_dθ_dβ_dβ_le_div_of_quadrant_differences` is the case `(2, 2)`.

## Relations

The bounds on the plane are `Approximation.abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums`
with the domain condition from `TrigPoly2.exists_quadrant_abs_eval_eq`, and the bounds on a cell
are `Approximation.abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums`. The module
`TrigPoly2Differences` has the case `m = 2` of both, and the `example`s after the theorems prove
its four statements from the ones here. The derivative tables are identified by
`TrigPoly2.iteratedDeriv_eval_β` and `TrigPoly2.iteratedDeriv_eval_θ`. The estimate against a
constant is `Approximation.abs_le_of_abs_corner_le` for `∂^m p - b` with the stencil error
`Approximation.abs_centralDiff_sub_le`. The mixed estimate uses `Approximation.abs_centralDiff_le`
(the mean value theorem for differences), `abs_iteratedDeriv_add_two_le_of_mem_trigSums`
(Bernstein's inequality) and the closure step `Approximation.abs_le_div_one_sub_of_forall_bound`.

This is the closure of Section 7.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) at order
`m`, in the form of the module `FrequencyClosure`. The paper prints the case of order zero,
(7.2). We do not know a printed source for the estimate against a constant or for the mixed
derivative.

`centralDiff_mem_trigSums` belongs in `FrequencyClosure` and
`hasDerivAt_centralDiff_of_hasDerivAt` in `FiniteDifference`. The lemmas on `dβ` and `dθ` belong
in `TrigPoly2Calculus` and `TrigPoly2Moments` of PDEAtlas.

The users are in BlowupZoo's certificate of the bound (4.71) of Hou, Wang and Yang inside the
ball: `November.Strain.abs_dβ_four_le`, `abs_dθ_four_le`, `abs_dθ_dθ_dβ_dβ_le` (the closures at
order four and the mixed closure), `November.Strain.le_form_add_of_cellModel` (the two theorems
against a constant at order two), and `November.Strain.abs_centralDiff_four_beta_le`,
`abs_centralDiff_mixed_le` (`centralDiff_four`, `centralDiff_two_centralDiff_two`).
`abs_eval_iterate_dβ_le_add_of_cell_differences` has no user. Its twin in `θ` and the mixed bound
on a cell are steps of the mixed closure.

## What stays open

For odd `m` the samples of a centred difference at a node lie half a step beside the nodes. The
theorems hold for every `m`, but values at the nodes alone give their hypotheses for even `m`
only. The estimate against a constant is not stated for mixed derivatives. The mixed estimates
take the difference in `θ` first and the difference in `β` of the result. The twin with the two
variables exchanged is not stated. The parity lemmas for a derivative in its own variable give
the existence of a parity and not its sign.
-/

@[expose] public section

open Set Real

namespace PDE.Analysis

namespace Approximation

/-- **A centred difference of sections is a trigonometric sum in the other variable.** If every
section `x ↦ f x y` is a trigonometric sum with frequencies at most `σ`, then so is
`x ↦ D_h^m f(x, ·)(c)`, the centred difference of order `m` in the second variable at the centre
`c`. The difference is a finite combination of the sections at the samples of the stencil. -/
theorem centralDiff_mem_trigSums {σ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ y, (fun x ↦ f x y) ∈ trigSums σ ℝ) (h : ℝ) (m : ℕ) (c : ℝ) :
    (fun x ↦ centralDiff h m (fun y ↦ f x y) c) ∈ trigSums σ ℝ := by
  have e : (fun x ↦ centralDiff h m (fun y ↦ f x y) c) =
      (h ^ m)⁻¹ • ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) •
          fun x ↦ f x (c + ((j : ℝ) - (m : ℝ) / 2) * h) := by
    funext x
    -- after this `simp only` the goal is `(∑ ..) / h ^ m = (h ^ m)⁻¹ * ∑ ..` with the same sum on
    -- both sides
    simp only [centralDiff, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf _))

/-- **A centred difference commutes with a derivative in a parameter.** If every section
`z ↦ f z y` has the derivative `f' y` at `x`, then `z ↦ D_h^m f(z, ·)(c)` has the derivative
`D_h^m f'(c)` at `x`. The difference is a finite combination of sections, and the derivative is
linear. -/
theorem hasDerivAt_centralDiff_of_hasDerivAt {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ y, HasDerivAt (fun z ↦ f z y) (f' y) x) (h : ℝ) (m : ℕ) (c : ℝ) :
    HasDerivAt (fun z ↦ centralDiff h m (fun y ↦ f z y) c) (centralDiff h m f' c) x := by
  have key : HasDerivAt
      (fun z ↦ ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f z (c + ((j : ℝ) - (m : ℝ) / 2) * h))
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f' (c + ((j : ℝ) - (m : ℝ) / 2) * h)) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hf (c + ((j : ℝ) - (m : ℝ) / 2) * h)).const_mul
      ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
  -- `exact` unfolds `centralDiff` on both sides of the goal (definitional unfolding)
  exact key.div_const (h ^ m)

/-- The centred fourth difference with step `h` at `c` is
`(f(c - 2h) - 4 f(c - h) + 6 f(c) - 4 f(c + h) + f(c + 2h)) / h⁴`. The five terms of the sum
that defines `centralDiff` are written out. -/
theorem centralDiff_four (h : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    centralDiff h 4 f c =
      (f (c - 2 * h) - 4 * f (c - h) + 6 * f c - 4 * f (c + h) + f (c + 2 * h)) / h ^ 4 := by
  have e0 : c + ((0 : ℕ) - (4 : ℕ) / 2 : ℝ) * h = c - 2 * h := by push_cast; ring
  have e1 : c + ((1 : ℕ) - (4 : ℕ) / 2 : ℝ) * h = c - h := by push_cast; ring
  have e2 : c + ((2 : ℕ) - (4 : ℕ) / 2 : ℝ) * h = c := by push_cast; ring
  have e3 : c + ((3 : ℕ) - (4 : ℕ) / 2 : ℝ) * h = c + h := by push_cast; ring
  have e4 : c + ((4 : ℕ) - (4 : ℕ) / 2 : ℝ) * h = c + 2 * h := by push_cast; ring
  have c0 : Nat.choose 4 0 = 1 := by decide
  have c1 : Nat.choose 4 1 = 4 := by decide
  have c2 : Nat.choose 4 2 = 6 := by decide
  have c3 : Nat.choose 4 3 = 4 := by decide
  have c4 : Nat.choose 4 4 = 1 := by decide
  simp only [centralDiff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e0, e1, e2, e3, e4, c0, c1, c2, c3, c4]
  -- as in `centralDiff_two`, `norm_num` evaluates the signs and the casts and leaves an identity of
  -- the two numerators for `ring`.
  norm_num
  ring

/-- **The mixed difference as nine values.** The centred second difference with step `h` in the
first variable of the centred second difference with step `k` in the second variable is the
combination of the nine values of `f` at `(a + p h, c + q k)`, `p, q ∈ {-1, 0, 1}`, with the
products of the weights `1, -2, 1`, over `h² k²`. Both differences are written out with
`centralDiff_two`. -/
theorem centralDiff_two_centralDiff_two (h k : ℝ) (f : ℝ → ℝ → ℝ) (a c : ℝ) :
    centralDiff h 2 (fun z ↦ centralDiff k 2 (fun y ↦ f z y) c) a =
      ((f (a - h) (c - k) - 2 * f (a - h) c + f (a - h) (c + k)) -
          2 * (f a (c - k) - 2 * f a c + f a (c + k)) +
          (f (a + h) (c - k) - 2 * f (a + h) c + f (a + h) (c + k))) / (h ^ 2 * k ^ 2) := by
  -- the outer difference, then the three inner ones
  rw [centralDiff_two, centralDiff_two, centralDiff_two, centralDiff_two]
  ring

end Approximation

namespace TrigPoly2

open Approximation

variable {Mβ Mθ : ℕ} {R : Type} [Field R]

/-! ### The two derivatives of a table commute -/

/-- The derivatives in `β` and in `θ` of a table commute: `dβ (dθ p) = dθ (dβ p)`. On both
sides the coefficient at the frequencies `(k, l)` is `k l` times the coefficient of `p` in the
block with both modes exchanged, with the same sign. -/
theorem dβ_dθ_comm (p : TrigPoly2 Mβ Mθ R) : dβ (dθ p) = dθ (dβ p) := by
  ext i j k l
  simp only [dβ, dθ]
  split_ifs <;> ring

/-- The iterated derivatives in `β` and in `θ` of a table commute, for all orders `a`, `b`:
`dβ^[a] (dθ^[b] p) = dθ^[b] (dβ^[a] p)`. It is `dβ_dθ_comm`, iterated by
`Function.Commute.iterate_iterate`. -/
theorem iterate_dβ_iterate_dθ_comm (p : TrigPoly2 Mβ Mθ R) (a b : ℕ) :
    dβ^[a] (dθ^[b] p) = dθ^[b] (dβ^[a] p) := by
  -- `Function.Commute dβ dθ` unfolds to `∀ q, dβ (dθ q) = dθ (dβ q)` for this `have` and for the
  -- application to `p` in the next line
  have h : Function.Commute (dβ : TrigPoly2 Mβ Mθ R → TrigPoly2 Mβ Mθ R) dθ := dβ_dθ_comm
  exact h.iterate_iterate a b p

/-- The mixed derivative of order `(2, 2)` does not depend on the order of the derivatives:
`dβ (dβ (dθ (dθ p))) = dθ (dθ (dβ (dβ p)))`. Four uses of `dβ_dθ_comm`. -/
theorem dβ_dβ_dθ_dθ_comm (p : TrigPoly2 Mβ Mθ R) :
    dβ (dβ (dθ (dθ p))) = dθ (dθ (dβ (dβ p))) := by
  rw [dβ_dθ_comm (dθ p), dβ_dθ_comm p, dβ_dθ_comm (dθ (dβ p)), dβ_dθ_comm (dβ p)]

variable [Algebra R ℝ]

/-! ### Parities of the iterated derivative tables -/

-- Inside a declaration `ParityAtβ.foo` the namespace `ParityAtβ` is open and the bare name `dβ`
-- is the theorem `ParityAtβ.dβ` (read in `Lean.Elab.Declaration` and `Lean.ResolveName` of the
-- toolchain), so the four statements below write `TrigPoly2.dβ` and `TrigPoly2.dθ`.

/-- Every iterated derivative in `β` of a table with a parity in `β` about `a` has a parity in
`β` about `a`. Each derivative exchanges even and odd (`ParityAtβ.dβ`); the statement keeps the
existence of the parity only. Induction on the order. -/
theorem ParityAtβ.iterate_dβ {a : ℝ} {e : Bool} {p : TrigPoly2 Mβ Mθ R} (hp : ParityAtβ a e p)
    (m : ℕ) : ∃ g, ParityAtβ a g (TrigPoly2.dβ^[m] p) := by
  induction m with
  -- `dβ^[0] p` unfolds to `p` (here and in the three lemmas below)
  | zero => exact ⟨e, hp⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨!g, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hg.dβ rfl

/-- Every iterated derivative in `β` of a table with the parity `e` in `θ` about `a` has the
parity `e` in `θ` about `a`. Induction on the order with `ParityAtθ.dβ`. -/
theorem ParityAtθ.iterate_dβ {a : ℝ} {e : Bool} {p : TrigPoly2 Mβ Mθ R} (hp : ParityAtθ a e p)
    (m : ℕ) : ParityAtθ a e (TrigPoly2.dβ^[m] p) := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dβ

/-- Every iterated derivative in `θ` of a table with a parity in `θ` about `a` has a parity in
`θ` about `a`. Each derivative exchanges even and odd (`ParityAtθ.dθ`); the statement keeps the
existence of the parity only. Induction on the order. -/
theorem ParityAtθ.iterate_dθ {a : ℝ} {e : Bool} {p : TrigPoly2 Mβ Mθ R} (hp : ParityAtθ a e p)
    (m : ℕ) : ∃ g, ParityAtθ a g (TrigPoly2.dθ^[m] p) := by
  induction m with
  | zero => exact ⟨e, hp⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨!g, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hg.dθ rfl

/-- Every iterated derivative in `θ` of a table with the parity `e` in `β` about `a` has the
parity `e` in `β` about `a`. Induction on the order with `ParityAtβ.dθ`. -/
theorem ParityAtβ.iterate_dθ {a : ℝ} {e : Bool} {p : TrigPoly2 Mβ Mθ R} (hp : ParityAtβ a e p)
    (m : ℕ) : ParityAtβ a e (TrigPoly2.dθ^[m] p) := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dθ

/-! ### The chain of the derivative tables -/

/-- The section `t ↦ (dβ^[k] p).eval t θ` has the derivative `(dβ^[k + 1] p).eval β θ` at `β`:
the tables `dβ^[k] p` are a chain of derivatives in `β`, in the form that
`Approximation.abs_centralDiff_sub_le` asks for. -/
theorem hasDerivAt_eval_iterate_dβ (p : TrigPoly2 Mβ Mθ R) (k : ℕ) (β θ : ℝ) :
    HasDerivAt (fun t ↦ (dβ^[k] p).eval t θ) ((dβ^[k + 1] p).eval β θ) β := by
  rw [Function.iterate_succ_apply']
  exact hasDerivAt_eval_β (dβ^[k] p) β θ

/-- The section `t ↦ (dθ^[k] p).eval β t` has the derivative `(dθ^[k + 1] p).eval β θ` at `θ`:
the tables `dθ^[k] p` are a chain of derivatives in `θ`. -/
theorem hasDerivAt_eval_iterate_dθ (p : TrigPoly2 Mβ Mθ R) (k : ℕ) (β θ : ℝ) :
    HasDerivAt (fun t ↦ (dθ^[k] p).eval β t) ((dθ^[k + 1] p).eval β θ) θ := by
  rw [Function.iterate_succ_apply']
  exact hasDerivAt_eval_θ (dθ^[k] p) β θ

/-- The derivative of order `m` in `β` of the value at a point is the value of `dβ^[m] p`. This
is `iteratedDeriv_eval_β` at a point, the form that `rw` uses. -/
theorem iteratedDeriv_eval_β_apply (p : TrigPoly2 Mβ Mθ R) (m : ℕ) (β θ : ℝ) :
    iteratedDeriv m (fun t ↦ p.eval t θ) β = (dβ^[m] p).eval β θ :=
  congrFun (iteratedDeriv_eval_β p m θ) β

/-- The derivative of order `m` in `θ` of the value at a point is the value of `dθ^[m] p`. This
is `iteratedDeriv_eval_θ` at a point. -/
theorem iteratedDeriv_eval_θ_apply (p : TrigPoly2 Mβ Mθ R) (m : ℕ) (β θ : ℝ) :
    iteratedDeriv m (fun u ↦ p.eval β u) θ = (dθ^[m] p).eval β θ :=
  congrFun (iteratedDeriv_eval_θ p m β) θ

/-- **Differences in `θ` commute with derivatives in `β`.** The derivative of order `k` in `β`
of the centred difference of order `m` in `θ` of the sections of `p` is the same difference of
the sections of `dβ^[k] p`. Induction on `k` with
`Approximation.hasDerivAt_centralDiff_of_hasDerivAt`. -/
theorem iteratedDeriv_centralDiff_eval_β (p : TrigPoly2 Mβ Mθ R) (k : ℕ) (h : ℝ) (m : ℕ)
    (c : ℝ) :
    iteratedDeriv k (fun z ↦ centralDiff h m (fun y ↦ p.eval z y) c) =
      fun z ↦ centralDiff h m (fun y ↦ (dβ^[k] p).eval z y) c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Function.iterate_succ_apply']
    exact (hasDerivAt_centralDiff_of_hasDerivAt (f := fun t y ↦ (dβ^[k] p).eval t y)
      (f' := fun y ↦ (dβ (dβ^[k] p)).eval z y)
      (fun y ↦ hasDerivAt_eval_β (dβ^[k] p) z y) h m c).deriv

/-! ### The closure at every order -/

/-- **The derivative of order `m` in `β` from differences on the quarter period.** Let `p` be a
table of degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable, and let the
centred differences of order `m` in `β`, with the step `hβ = π/(2Nβ)`, of the sections at
`θ = j hθ`, `hθ = π/(2Nθ)`, be at most `S` in absolute value at the nodes `i hβ`, `i ≤ Nβ`,
`j ≤ Nθ`. If `ρ = ((m + 3)/24) (Mβ hβ)² + (Mθ hθ)² / 8 < 1`, then `|dβ^[m] p| ≤ S / (1 - ρ)` at
every point. The table `dβ^[m] p` has a parity about `0` and about `π/2` in each variable, so
the quarter period carries every absolute value of it, and the closure at order `m` applies. -/
theorem abs_eval_iterate_dβ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nβ) m
      (fun z ↦ p.eval z (j * (π / 2 / Nθ))) (i * (π / 2 / Nβ))| ≤ S)
    (hden : (m + 3) / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2 / 8 < 1) (β θ : ℝ) :
    |(dβ^[m] p).eval β θ| ≤
      S / (1 - ((m + 3) / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2 / 8)) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  obtain ⟨g₀, hg₀⟩ := hβ0.iterate_dβ m
  obtain ⟨g₁, hg₁⟩ := hβπ.iterate_dβ m
  have key := abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums (f := p.eval) (m := m)
    (M₀ := Mβ) (M₁ := Mθ) (h₀ := π / 2 / Nβ) (h₁ := π / 2 / Nθ) (S := S) (Nat.cast_nonneg Mβ)
    (Nat.cast_nonneg Mθ) (div_pos pi_div_two_pos hNβ') p.eval_mem_trigSums_β
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv m (fun z ↦ p.eval z y) x) = (dβ^[m] p).eval x :=
        funext fun y ↦ iteratedDeriv_eval_β_apply p m x y
      rw [e]
      exact (dβ^[m] p).eval_mem_trigSums_θ x)
    ⟨p.l1Norm, p.abs_eval_le_l1Norm⟩
    (fun x y ↦ by
      obtain ⟨x', hx', y', hy', h⟩ := exists_quadrant_abs_eval_eq hg₀ hg₁
        (hθ0.iterate_dβ m) (hθπ.iterate_dβ m) x y
      obtain ⟨i, hi, hxi⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nβ) (x := x') hNβ
        (div_pos pi_div_two_pos hNβ') (by rwa [eβ])
      obtain ⟨j, hj, hyj⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nθ) (x := y') hNθ
        (div_pos pi_div_two_pos hNθ') (by rwa [eθ])
      refine ⟨i * (π / 2 / Nβ), j * (π / 2 / Nθ), x', y', ⟨by linarith [hxi.1], by
        linarith [hxi.2]⟩, ⟨by linarith [hyj.1], by linarith [hyj.2]⟩, ?_, fun u hu v hv ↦ ?_⟩
      · rw [iteratedDeriv_eval_β_apply, iteratedDeriv_eval_β_apply]
        exact h.le
      · have hv' : ∃ j' ≤ Nθ, v = j' * (π / 2 / Nθ) := by
          rcases hv with rfl | rfl
          · exact ⟨j, hj.le, rfl⟩
          · exact ⟨j + 1, hj, by push_cast; ring⟩
        have hu' : ∃ i' ≤ Nβ, u = i' * (π / 2 / Nβ) := by
          rcases hu with rfl | rfl
          · exact ⟨i, hi.le, rfl⟩
          · exact ⟨i + 1, hi, by push_cast; ring⟩
        obtain ⟨j', hj', rfl⟩ := hv'
        obtain ⟨i', hi', rfl⟩ := hu'
        exact hS i' hi' j' hj')
    hden β θ
  rwa [iteratedDeriv_eval_β_apply] at key

/-- **The derivative of order `m` in `θ` from differences on the quarter period.** Let `p` be a
table of degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable, and let the
centred differences of order `m` in `θ`, with the step `hθ = π/(2Nθ)`, of the sections at
`β = i hβ`, `hβ = π/(2Nβ)`, be at most `S` in absolute value at the nodes `j hθ`, `i ≤ Nβ`,
`j ≤ Nθ`. If `ρ = ((m + 3)/24) (Mθ hθ)² + (Mβ hβ)² / 8 < 1`, then `|dθ^[m] p| ≤ S / (1 - ρ)` at
every point. The table `dθ^[m] p` has a parity about `0` and about `π/2` in each variable, so
the quarter period carries every absolute value of it, and the closure at order `m` applies. -/
theorem abs_eval_iterate_dθ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nθ) m
      (p.eval (i * (π / 2 / Nβ))) (j * (π / 2 / Nθ))| ≤ S)
    (hden : (m + 3) / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 < 1) (β θ : ℝ) :
    |(dθ^[m] p).eval β θ| ≤
      S / (1 - ((m + 3) / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8)) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  obtain ⟨g₂, hg₂⟩ := hθ0.iterate_dθ m
  obtain ⟨g₃, hg₃⟩ := hθπ.iterate_dθ m
  have key := abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums (f := fun x y ↦ p.eval y x)
    (m := m) (M₀ := Mθ) (M₁ := Mβ) (h₀ := π / 2 / Nθ) (h₁ := π / 2 / Nβ) (S := S)
    (Nat.cast_nonneg Mθ) (Nat.cast_nonneg Mβ) (div_pos pi_div_two_pos hNθ') p.eval_mem_trigSums_θ
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv m (fun z ↦ p.eval y z) x) = fun y ↦ (dθ^[m] p).eval y x :=
        funext fun y ↦ iteratedDeriv_eval_θ_apply p m y x
      rw [e]
      exact (dθ^[m] p).eval_mem_trigSums_β x)
    ⟨p.l1Norm, fun x y ↦ p.abs_eval_le_l1Norm y x⟩
    (fun x y ↦ by
      obtain ⟨y', hy', x', hx', h⟩ := exists_quadrant_abs_eval_eq (hβ0.iterate_dθ m)
        (hβπ.iterate_dθ m) hg₂ hg₃ y x
      obtain ⟨i, hi, hyi⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nβ) (x := y') hNβ
        (div_pos pi_div_two_pos hNβ') (by rwa [eβ])
      obtain ⟨j, hj, hxj⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nθ) (x := x') hNθ
        (div_pos pi_div_two_pos hNθ') (by rwa [eθ])
      refine ⟨j * (π / 2 / Nθ), i * (π / 2 / Nβ), x', y', ⟨by linarith [hxj.1], by
        linarith [hxj.2]⟩, ⟨by linarith [hyi.1], by linarith [hyi.2]⟩, ?_, fun u hu v hv ↦ ?_⟩
      · rw [iteratedDeriv_eval_θ_apply, iteratedDeriv_eval_θ_apply]
        exact h.le
      · have hv' : ∃ i' ≤ Nβ, v = i' * (π / 2 / Nβ) := by
          rcases hv with rfl | rfl
          · exact ⟨i, hi.le, rfl⟩
          · exact ⟨i + 1, hi, by push_cast; ring⟩
        have hu' : ∃ j' ≤ Nθ, u = j' * (π / 2 / Nθ) := by
          rcases hu with rfl | rfl
          · exact ⟨j, hj.le, rfl⟩
          · exact ⟨j + 1, hj, by push_cast; ring⟩
        obtain ⟨i', hi', rfl⟩ := hv'
        obtain ⟨j', hj', rfl⟩ := hu'
        exact hS i' hi' j' hj')
    hden θ β
  rwa [iteratedDeriv_eval_θ_apply] at key

/-! ### On one cell, at every order, for a known bound on the plane -/

/-- **The derivative of order `m` in `β` on a cell from differences at its corners.** Let
`|dβ^[m] p| ≤ Γ` on the plane. If the centred differences of order `m` in `β` with the step
`hβ`, at the four corners of the cell `[a, a + hβ] × [c, c + hθ]`, are at most `S` in absolute
value, then on the cell `|dβ^[m] p| ≤ S + (((m + 3)/24) (Mβ hβ)² + (Mθ hθ)² / 8) Γ`. No parity
is needed. It is `Approximation.abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums`
for the sections of the table. -/
theorem abs_eval_iterate_dβ_le_add_of_cell_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {a c hβ hθ S Γ : ℝ} (hhβ : 0 < hβ) (hΓ : ∀ β θ, |(dβ^[m] p).eval β θ| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hβ m (fun z ↦ p.eval z v) u| ≤ S)
    {β θ : ℝ} (hβ' : β ∈ Icc a (a + hβ)) (hθ' : θ ∈ Icc c (c + hθ)) :
    |(dβ^[m] p).eval β θ| ≤ S + ((m + 3) / 24 * (Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2 / 8) * Γ := by
  have key := abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums (f := p.eval) (m := m)
    (M₀ := Mβ) (M₁ := Mθ) (Nat.cast_nonneg Mβ) (Nat.cast_nonneg Mθ) hhβ p.eval_mem_trigSums_β
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv m (fun z ↦ p.eval z y) x) = (dβ^[m] p).eval x :=
        funext fun y ↦ iteratedDeriv_eval_β_apply p m x y
      rw [e]
      exact (dβ^[m] p).eval_mem_trigSums_θ x)
    (fun x y ↦ by rw [iteratedDeriv_eval_β_apply]; exact hΓ x y) hS hβ' hθ'
  rwa [iteratedDeriv_eval_β_apply] at key

/-- **The derivative of order `m` in `θ` on a cell from differences at its corners.** Let
`|dθ^[m] p| ≤ Γ` on the plane. If the centred differences of order `m` in `θ` with the step
`hθ`, at the four corners of the cell `[a, a + hβ] × [c, c + hθ]`, are at most `S` in absolute
value, then on the cell `|dθ^[m] p| ≤ S + (((m + 3)/24) (Mθ hθ)² + (Mβ hβ)² / 8) Γ`. No parity
is needed. -/
theorem abs_eval_iterate_dθ_le_add_of_cell_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {a c hβ hθ S Γ : ℝ} (hhθ : 0 < hθ) (hΓ : ∀ β θ, |(dθ^[m] p).eval β θ| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hθ m (p.eval u) v| ≤ S)
    {β θ : ℝ} (hβ' : β ∈ Icc a (a + hβ)) (hθ' : θ ∈ Icc c (c + hθ)) :
    |(dθ^[m] p).eval β θ| ≤ S + ((m + 3) / 24 * (Mθ * hθ) ^ 2 + (Mβ * hβ) ^ 2 / 8) * Γ := by
  have key := abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums
    (f := fun x y ↦ p.eval y x) (m := m) (M₀ := Mθ) (M₁ := Mβ) (Nat.cast_nonneg Mθ)
    (Nat.cast_nonneg Mβ) hhθ p.eval_mem_trigSums_θ
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv m (fun z ↦ p.eval y z) x) = fun y ↦ (dθ^[m] p).eval y x :=
        funext fun y ↦ iteratedDeriv_eval_θ_apply p m y x
      rw [e]
      exact (dθ^[m] p).eval_mem_trigSums_β x)
    (fun x y ↦ by rw [iteratedDeriv_eval_θ_apply]; exact hΓ y x)
    (fun u hu v hv ↦ hS v hv u hu) hθ' hβ'
  rwa [iteratedDeriv_eval_θ_apply] at key

/-! ### The theorems of `TrigPoly2Differences` are the case of order two

Each `example` proves the statement of an older theorem from the theorem of every order. The
table `dβ^[2] p` is `dβ (dβ p)` by definition, and `(2 + 3) / 24 = 5 / 24`. -/

/-- `iteratedDeriv_two_eval_β` of `TrigPoly2Interpolation` is `iteratedDeriv_eval_β_apply` at
order two. -/
example : type_of% @iteratedDeriv_two_eval_β := by
  intro Mβ Mθ p β θ
  -- `dβ^[2] p` unfolds to `dβ (dβ p)` (here and in the five examples below)
  exact iteratedDeriv_eval_β_apply p 2 β θ

/-- `iteratedDeriv_two_eval_θ` of `TrigPoly2Interpolation` is `iteratedDeriv_eval_θ_apply` at
order two. -/
example : type_of% @iteratedDeriv_two_eval_θ := by
  intro Mβ Mθ p β θ
  exact iteratedDeriv_eval_θ_apply p 2 β θ

/-- `abs_eval_dβ_dβ_le_div_of_quadrant_differences` is
`abs_eval_iterate_dβ_le_div_of_quadrant_differences` at order two. -/
example : type_of% @abs_eval_dβ_dβ_le_div_of_quadrant_differences := by
  intro Mβ Mθ p e₀ e₁ e₂ e₃ hβ0 hβπ hθ0 hθπ Nβ Nθ hNβ hNθ S hS hden β θ
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have h := abs_eval_iterate_dβ_le_div_of_quadrant_differences p 2 hβ0 hβπ hθ0 hθπ hNβ hNθ hS
    (by rwa [e5]) β θ
  rw [e5] at h
  exact h

/-- `abs_eval_dθ_dθ_le_div_of_quadrant_differences` is
`abs_eval_iterate_dθ_le_div_of_quadrant_differences` at order two. -/
example : type_of% @abs_eval_dθ_dθ_le_div_of_quadrant_differences := by
  intro Mβ Mθ p e₀ e₁ e₂ e₃ hβ0 hβπ hθ0 hθπ Nβ Nθ hNβ hNθ S hS hden β θ
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have h := abs_eval_iterate_dθ_le_div_of_quadrant_differences p 2 hβ0 hβπ hθ0 hθπ hNβ hNθ hS
    (by rwa [e5]) β θ
  rw [e5] at h
  exact h

/-- `abs_eval_dβ_dβ_le_add_of_cell_differences` is
`abs_eval_iterate_dβ_le_add_of_cell_differences` at order two. -/
example : type_of% @abs_eval_dβ_dβ_le_add_of_cell_differences := by
  intro Mβ Mθ p a c hβ hθ S Γ hhβ hΓ hS β θ hβ' hθ'
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have h := abs_eval_iterate_dβ_le_add_of_cell_differences p 2 hhβ hΓ hS hβ' hθ'
  rw [e5] at h
  exact h

/-- `abs_eval_dθ_dθ_le_add_of_cell_differences` is
`abs_eval_iterate_dθ_le_add_of_cell_differences` at order two. -/
example : type_of% @abs_eval_dθ_dθ_le_add_of_cell_differences := by
  intro Mβ Mθ p a c hβ hθ S Γ hhθ hΓ hS β θ hβ' hθ'
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have h := abs_eval_iterate_dθ_le_add_of_cell_differences p 2 hhθ hΓ hS hβ' hθ'
  rw [e5] at h
  exact h

/-! ### On one cell, against a constant -/

/-- **The derivative of order `m` in `β` on a cell against a constant.** Let
`|dβ^[m + 2] p| ≤ Γ₀` and `|dθ (dθ (dβ^[m] p))| ≤ Γ₁` on the plane, and let `b` be a number. If
the centred differences of order `m` in `β` with the step `hβ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are within `ν` of `b`, then on the cell
`|dβ^[m] p - b| ≤ ν + ((m + 3)/24) hβ² Γ₀ + (hθ² / 8) Γ₁`.

At a corner the derivative is within `(m hβ² / 24) Γ₀` of the difference, by
`Approximation.abs_centralDiff_sub_le`. The cell estimate
`Approximation.abs_le_of_abs_corner_le` for the function `dβ^[m] p - b`, whose second
derivatives are those of `dβ^[m] p`, adds `(hβ² / 8) Γ₀ + (hθ² / 8) Γ₁`. No frequency and no
parity is used. -/
theorem abs_eval_iterate_dβ_sub_le_of_cell_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {a c hβ hθ b ν Γ₀ Γ₁ : ℝ} (hhβ : 0 < hβ)
    (hΓ₀ : ∀ x y, |(dβ^[m + 2] p).eval x y| ≤ Γ₀)
    (hΓ₁ : ∀ x y, |(dθ (dθ (dβ^[m] p))).eval x y| ≤ Γ₁)
    (hν : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hβ m (fun z ↦ p.eval z v) u - b| ≤ ν)
    {x y : ℝ} (hx : x ∈ Icc a (a + hβ)) (hy : y ∈ Icc c (c + hθ)) :
    |(dβ^[m] p).eval x y - b| ≤ ν + ((m + 3) / 24 * hβ ^ 2 * Γ₀ + hθ ^ 2 / 8 * Γ₁) := by
  -- at a corner the derivative is the difference up to the stencil error
  have hcorner : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |(dβ^[m] p).eval u v - b| ≤ ν + (m : ℝ) * hβ ^ 2 / 24 * Γ₀ := by
    intro u hu v hv
    -- `dβ^[0] p` unfolds to `p` when this type is checked against the lemma
    have hst : |centralDiff hβ m (fun z ↦ p.eval z v) u - (dβ^[m] p).eval u v| ≤
        (m : ℝ) * hβ ^ 2 / 24 * Γ₀ :=
      abs_centralDiff_sub_le (F := fun k z ↦ (dβ^[k] p).eval z v) (c := u) (B := Γ₀) m hhβ
        (fun k _ z _ ↦ hasDerivAt_eval_iterate_dβ p k z v) (fun z _ ↦ hΓ₀ z v)
    have hs := abs_le.mp hst
    have hd := abs_le.mp (hν u hu v hv)
    exact abs_le.mpr ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩
  -- the derivatives of `dβ^[m] p - b` in the two variables
  have hfx (u v : ℝ) : HasDerivAt (fun z ↦ (dβ^[m] p).eval z v - b)
      ((dβ^[m + 1] p).eval u v) u := (hasDerivAt_eval_iterate_dβ p m u v).sub_const b
  have hfxx (u v : ℝ) : HasDerivAt (fun z ↦ (dβ^[m + 1] p).eval z v)
      ((dβ^[m + 2] p).eval u v) u := hasDerivAt_eval_iterate_dβ p (m + 1) u v
  have hfy (u v : ℝ) : HasDerivAt (fun z ↦ (dβ^[m] p).eval u z - b)
      ((dθ (dβ^[m] p)).eval u v) v := (hasDerivAt_eval_θ (dβ^[m] p) u v).sub_const b
  have key := abs_le_of_abs_corner_le (f := fun u v ↦ (dβ^[m] p).eval u v - b)
    (fx := fun u v ↦ (dβ^[m + 1] p).eval u v) (fxx := fun u v ↦ (dβ^[m + 2] p).eval u v)
    (fy := fun u v ↦ (dθ (dβ^[m] p)).eval u v)
    (fyy := fun u v ↦ (dθ (dθ (dβ^[m] p))).eval u v)
    (a := a) (b := a + hβ) (c := c) (d := c + hθ) (Mx := Γ₀) (My := Γ₁)
    (B := ν + (m : ℝ) * hβ ^ 2 / 24 * Γ₀)
    (fun v _ ↦ (continuous_iff_continuousAt.2 fun u ↦ (hfx u v).continuousAt).continuousOn)
    (fun v _ u _ ↦ hfx u v) (fun v _ u _ ↦ hfxx u v) (fun v _ u _ ↦ hΓ₀ u v)
    (fun u _ ↦ (continuous_iff_continuousAt.2 fun v ↦ (hfy u v).continuousAt).continuousOn)
    (fun u _ v _ ↦ hfy u v) (fun u _ v _ ↦ hasDerivAt_eval_θ (dθ (dβ^[m] p)) u v)
    (fun u _ v _ ↦ hΓ₁ u v)
    (hcorner a (by simp) c (by simp)) (hcorner a (by simp) (c + hθ) (by simp))
    (hcorner (a + hβ) (by simp) c (by simp)) (hcorner (a + hβ) (by simp) (c + hθ) (by simp))
    hx hy
  exact key.trans_eq (by ring)

/-- **The derivative of order `m` in `θ` on a cell against a constant.** Let
`|dθ^[m + 2] p| ≤ Γ₀` and `|dβ (dβ (dθ^[m] p))| ≤ Γ₁` on the plane, and let `b` be a number. If
the centred differences of order `m` in `θ` with the step `hθ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are within `ν` of `b`, then on the cell
`|dθ^[m] p - b| ≤ ν + ((m + 3)/24) hθ² Γ₀ + (hβ² / 8) Γ₁`.

The proof is that of `abs_eval_iterate_dβ_sub_le_of_cell_differences` with the two variables
exchanged. -/
theorem abs_eval_iterate_dθ_sub_le_of_cell_differences (p : TrigPoly2 Mβ Mθ R) (m : ℕ)
    {a c hβ hθ b ν Γ₀ Γ₁ : ℝ} (hhθ : 0 < hθ)
    (hΓ₀ : ∀ x y, |(dθ^[m + 2] p).eval x y| ≤ Γ₀)
    (hΓ₁ : ∀ x y, |(dβ (dβ (dθ^[m] p))).eval x y| ≤ Γ₁)
    (hν : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hθ m (fun z ↦ p.eval u z) v - b| ≤ ν)
    {x y : ℝ} (hx : x ∈ Icc a (a + hβ)) (hy : y ∈ Icc c (c + hθ)) :
    |(dθ^[m] p).eval x y - b| ≤ ν + ((m + 3) / 24 * hθ ^ 2 * Γ₀ + hβ ^ 2 / 8 * Γ₁) := by
  -- at a corner the derivative is the difference up to the stencil error
  have hcorner : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |(dθ^[m] p).eval u v - b| ≤ ν + (m : ℝ) * hθ ^ 2 / 24 * Γ₀ := by
    intro u hu v hv
    -- `dθ^[0] p` unfolds to `p` when this type is checked against the lemma
    have hst : |centralDiff hθ m (fun z ↦ p.eval u z) v - (dθ^[m] p).eval u v| ≤
        (m : ℝ) * hθ ^ 2 / 24 * Γ₀ :=
      abs_centralDiff_sub_le (F := fun k z ↦ (dθ^[k] p).eval u z) (c := v) (B := Γ₀) m hhθ
        (fun k _ z _ ↦ hasDerivAt_eval_iterate_dθ p k u z) (fun z _ ↦ hΓ₀ u z)
    have hs := abs_le.mp hst
    have hd := abs_le.mp (hν u hu v hv)
    exact abs_le.mpr ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩
  -- the derivatives of `dθ^[m] p - b` in the two variables
  have hfx (u v : ℝ) : HasDerivAt (fun z ↦ (dθ^[m] p).eval z v - b)
      ((dβ (dθ^[m] p)).eval u v) u := (hasDerivAt_eval_β (dθ^[m] p) u v).sub_const b
  have hfy (u v : ℝ) : HasDerivAt (fun z ↦ (dθ^[m] p).eval u z - b)
      ((dθ^[m + 1] p).eval u v) v := (hasDerivAt_eval_iterate_dθ p m u v).sub_const b
  have hfyy (u v : ℝ) : HasDerivAt (fun z ↦ (dθ^[m + 1] p).eval u z)
      ((dθ^[m + 2] p).eval u v) v := hasDerivAt_eval_iterate_dθ p (m + 1) u v
  have key := abs_le_of_abs_corner_le (f := fun u v ↦ (dθ^[m] p).eval u v - b)
    (fx := fun u v ↦ (dβ (dθ^[m] p)).eval u v)
    (fxx := fun u v ↦ (dβ (dβ (dθ^[m] p))).eval u v)
    (fy := fun u v ↦ (dθ^[m + 1] p).eval u v) (fyy := fun u v ↦ (dθ^[m + 2] p).eval u v)
    (a := a) (b := a + hβ) (c := c) (d := c + hθ) (Mx := Γ₁) (My := Γ₀)
    (B := ν + (m : ℝ) * hθ ^ 2 / 24 * Γ₀)
    (fun v _ ↦ (continuous_iff_continuousAt.2 fun u ↦ (hfx u v).continuousAt).continuousOn)
    (fun v _ u _ ↦ hfx u v) (fun v _ u _ ↦ hasDerivAt_eval_β (dβ (dθ^[m] p)) u v)
    (fun v _ u _ ↦ hΓ₁ u v)
    (fun u _ ↦ (continuous_iff_continuousAt.2 fun v ↦ (hfy u v).continuousAt).continuousOn)
    (fun u _ v _ ↦ hfy u v) (fun u _ v _ ↦ hfyy u v) (fun u _ v _ ↦ hΓ₀ u v)
    (hcorner a (by simp) c (by simp)) (hcorner a (by simp) (c + hθ) (by simp))
    (hcorner (a + hβ) (by simp) c (by simp)) (hcorner (a + hβ) (by simp) (c + hθ) (by simp))
    hx hy
  exact key.trans_eq (by ring)

/-- **The second derivative in `β` on a cell against a constant.** Let `|dβ^[4] p| ≤ Γ₄` and
`|dθ (dθ (dβ (dβ p)))| ≤ Γ₂₂` on the plane, and let `b` be a number. If the centred second
differences in `β` with the step `hβ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are within `ν` of `b`, then on the cell
`|dβ (dβ p) - b| ≤ ν + (5/24) hβ² Γ₄ + (hθ² / 8) Γ₂₂`. This is
`abs_eval_iterate_dβ_sub_le_of_cell_differences` at order two, and `1/12 + 1/8 = 5/24`. -/
theorem abs_eval_dβ_dβ_sub_le_of_cell_differences (p : TrigPoly2 Mβ Mθ R)
    {a c hβ hθ b ν Γ₄ Γ₂₂ : ℝ} (hhβ : 0 < hβ)
    (hΓ₄ : ∀ x y, |(dβ^[4] p).eval x y| ≤ Γ₄)
    (hΓ₂₂ : ∀ x y, |(dθ (dθ (dβ (dβ p)))).eval x y| ≤ Γ₂₂)
    (hν : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hβ 2 (fun z ↦ p.eval z v) u - b| ≤ ν)
    {x y : ℝ} (hx : x ∈ Icc a (a + hβ)) (hy : y ∈ Icc c (c + hθ)) :
    |(dβ (dβ p)).eval x y - b| ≤ ν + (5 / 24 * hβ ^ 2 * Γ₄ + hθ ^ 2 / 8 * Γ₂₂) := by
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  -- `dβ^[2] p` unfolds to `dβ (dβ p)` and `dβ^[2 + 2] p` is `dβ^[4] p` in this `have`
  have key : |(dβ (dβ p)).eval x y - b| ≤
      ν + ((((2 : ℕ) : ℝ) + 3) / 24 * hβ ^ 2 * Γ₄ + hθ ^ 2 / 8 * Γ₂₂) :=
    abs_eval_iterate_dβ_sub_le_of_cell_differences p 2 hhβ hΓ₄ hΓ₂₂ hν hx hy
  rwa [e5] at key

/-- **The second derivative in `θ` on a cell against a constant.** Let `|dθ^[4] p| ≤ Γ₄` and
`|dθ (dθ (dβ (dβ p)))| ≤ Γ₂₂` on the plane, and let `b` be a number. If the centred second
differences in `θ` with the step `hθ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are within `ν` of `b`, then on the cell
`|dθ (dθ p) - b| ≤ ν + (5/24) hθ² Γ₄ + (hβ² / 8) Γ₂₂`. This is
`abs_eval_iterate_dθ_sub_le_of_cell_differences` at order two. The mixed derivative that it
asks for is `dβ (dβ (dθ (dθ p)))`, the same table by `dβ_dβ_dθ_dθ_comm`. -/
theorem abs_eval_dθ_dθ_sub_le_of_cell_differences (p : TrigPoly2 Mβ Mθ R)
    {a c hβ hθ b ν Γ₄ Γ₂₂ : ℝ} (hhθ : 0 < hθ)
    (hΓ₄ : ∀ x y, |(dθ^[4] p).eval x y| ≤ Γ₄)
    (hΓ₂₂ : ∀ x y, |(dθ (dθ (dβ (dβ p)))).eval x y| ≤ Γ₂₂)
    (hν : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hθ 2 (fun z ↦ p.eval u z) v - b| ≤ ν)
    {x y : ℝ} (hx : x ∈ Icc a (a + hβ)) (hy : y ∈ Icc c (c + hθ)) :
    |(dθ (dθ p)).eval x y - b| ≤ ν + (5 / 24 * hθ ^ 2 * Γ₄ + hβ ^ 2 / 8 * Γ₂₂) := by
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have hΓ' : ∀ x y, |(dβ (dβ (dθ (dθ p)))).eval x y| ≤ Γ₂₂ := fun x y ↦ by
    rw [dβ_dβ_dθ_dθ_comm]
    exact hΓ₂₂ x y
  -- `dθ^[2] p` unfolds to `dθ (dθ p)` and `dθ^[2 + 2] p` is `dθ^[4] p` in this `have`
  have key : |(dθ (dθ p)).eval x y - b| ≤
      ν + ((((2 : ℕ) : ℝ) + 3) / 24 * hθ ^ 2 * Γ₄ + hβ ^ 2 / 8 * Γ₂₂) :=
    abs_eval_iterate_dθ_sub_le_of_cell_differences p 2 hhθ hΓ₄ hΓ' hν hx hy
  rwa [e5] at key

/-! ### Mixed derivatives from mixed differences -/

/-- **A mixed difference against the difference of the derivative table.** Let
`|dθ^[n] (dβ^[m] p)| ≤ G` on the plane. Then at every point `(u, v)` the centred difference of
order `m` in `β` of the centred differences of order `n` in `θ` of `p` is the centred difference
of order `n` in `θ` of `dβ^[m] p`, up to `(m hβ² / 24) Mβ² G`.

The difference `w(z) = D_θ^n p(z, ·)(v)` is a trigonometric sum in `z` with frequencies at most
`Mβ` (`Approximation.centralDiff_mem_trigSums`). Its derivative of order `k` is the difference
of `dβ^[k] p` (`iteratedDeriv_centralDiff_eval_β`). For `k = m` this is a value of
`dθ^[n] (dβ^[m] p)`, by the mean value theorem for differences
(`Approximation.abs_centralDiff_le`), so `|w⁽ᵐ⁾| ≤ G` and, by Bernstein's inequality,
`|w⁽ᵐ⁺²⁾| ≤ Mβ² G`. The stencil error `Approximation.abs_centralDiff_sub_le` for `w` is the
claim. -/
theorem abs_centralDiff_centralDiff_sub_centralDiff_iterate_dβ_le (p : TrigPoly2 Mβ Mθ R)
    (m n : ℕ) {hβ hθ G : ℝ} (hhβ : 0 < hβ) (hhθ : 0 < hθ)
    (hG : ∀ x y, |(dθ^[n] (dβ^[m] p)).eval x y| ≤ G) (u v : ℝ) :
    |centralDiff hβ m (fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) u -
      centralDiff hθ n (fun y ↦ (dβ^[m] p).eval u y) v| ≤
      (m : ℝ) * hβ ^ 2 / 24 * ((Mβ : ℝ) ^ 2 * G) := by
  -- the difference in `θ` is a trigonometric sum in `β`
  have hw : (fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) ∈ trigSums (Mβ : ℝ) ℝ :=
    centralDiff_mem_trigSums (f := p.eval) p.eval_mem_trigSums_β hθ n v
  -- its derivative of order `k` in `β` is the difference of the derivative table
  have hder : ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) t =
        centralDiff hθ n (fun y ↦ (dβ^[k] p).eval t y) v := fun k t ↦
    congrFun (iteratedDeriv_centralDiff_eval_β p k hθ n v) t
  -- a difference of order `n` in `θ` is a value of the derivative of order `n` in `θ`
  have hwm : ∀ t, |iteratedDeriv m (fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) t| ≤ G := by
    intro t
    rw [hder m t]
    -- `dθ^[0] (dβ^[m] p)` unfolds to `dβ^[m] p` when the goal is checked
    exact abs_centralDiff_le (F := fun k y ↦ (dθ^[k] (dβ^[m] p)).eval t y) (c := v) (B := G) n
      hhθ (fun k _ y _ ↦ hasDerivAt_eval_iterate_dθ (dβ^[m] p) k t y) (fun y _ ↦ hG t y)
  -- the stencil error in `β`, with Bernstein's inequality for the derivative of order `m + 2`
  have hst := abs_centralDiff_sub_le
    (F := fun k ↦ iteratedDeriv k fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) (c := u)
    (B := (Mβ : ℝ) ^ 2 * G) m hhβ
    (fun k _ t _ ↦ hasDerivAt_iteratedDeriv_of_mem_trigSums hw k t)
    (fun t _ ↦ abs_iteratedDeriv_add_two_le_of_mem_trigSums
      (Nat.cast_nonneg Mβ : (0 : ℝ) ≤ (Mβ : ℝ)) hw m hwm t)
  simp only [iteratedDeriv_zero] at hst
  rw [hder m u] at hst
  exact hst

/-- **A mixed derivative on a cell from mixed differences at its corners.** Let
`|dθ^[n] (dβ^[m] p)| ≤ Γ` on the plane. If the mixed centred differences, of order `m` in `β`
with the step `hβ` of the differences of order `n` in `θ` with the step `hθ`, at the four
corners of the cell `[a, a + hβ] × [c, c + hθ]`, are at most `S` in absolute value, then on the
cell
`|dθ^[n] (dβ^[m] p)| ≤ S + (((n + 3)/24) (Mθ hθ)² + (Mβ hβ)² / 8 + (m/24) (Mβ hβ)²) Γ`.

The differences of order `n` in `θ` of the table `dβ^[m] p` at the corners are at most
`S + (m/24) (Mβ hβ)² Γ`, by `abs_centralDiff_centralDiff_sub_centralDiff_iterate_dβ_le`, and
`abs_eval_iterate_dθ_le_add_of_cell_differences` for that table is the rest. -/
theorem abs_eval_iterate_dθ_iterate_dβ_le_add_of_cell_differences (p : TrigPoly2 Mβ Mθ R)
    (m n : ℕ) {a c hβ hθ S Γ : ℝ} (hhβ : 0 < hβ) (hhθ : 0 < hθ)
    (hΓ : ∀ β θ, |(dθ^[n] (dβ^[m] p)).eval β θ| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hβ m (fun z ↦ centralDiff hθ n (fun y ↦ p.eval z y) v) u| ≤ S)
    {β θ : ℝ} (hβ' : β ∈ Icc a (a + hβ)) (hθ' : θ ∈ Icc c (c + hθ)) :
    |(dθ^[n] (dβ^[m] p)).eval β θ| ≤
      S + ((n + 3) / 24 * (Mθ * hθ) ^ 2 + (Mβ * hβ) ^ 2 / 8 +
        m / 24 * (Mβ * hβ) ^ 2) * Γ := by
  -- the differences in `θ` of the table `dβ^[m] p` at the corners
  have hcorner : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hθ n (fun y ↦ (dβ^[m] p).eval u y) v| ≤
        S + (m : ℝ) * hβ ^ 2 / 24 * ((Mβ : ℝ) ^ 2 * Γ) := by
    intro u hu v hv
    have hs := abs_le.mp
      (abs_centralDiff_centralDiff_sub_centralDiff_iterate_dβ_le p m n hhβ hhθ hΓ u v)
    have hd := abs_le.mp (hS u hu v hv)
    exact abs_le.mpr ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩
  have key := abs_eval_iterate_dθ_le_add_of_cell_differences (dβ^[m] p) n (a := a) (c := c)
    (hβ := hβ) (hθ := hθ) hhθ hΓ hcorner hβ' hθ'
  exact key.trans_eq (by ring)

/-- **A mixed derivative from mixed differences on the quarter period.** Let `p` be a table of
degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable, and let the mixed
centred differences, of order `m` in `β` with the step `hβ = π/(2Nβ)` of the differences of
order `n` in `θ` with the step `hθ = π/(2Nθ)`, be at most `S` in absolute value at the nodes
`(i hβ, j hθ)`, `i ≤ Nβ`, `j ≤ Nθ`. If
`ρ = ((n + 3)/24) (Mθ hθ)² + (Mβ hβ)² / 8 + (m/24) (Mβ hβ)² < 1`, then
`|dθ^[n] (dβ^[m] p)| ≤ S / (1 - ρ)` at every point.

Every bound `G` of the mixed derivative on the plane can be replaced by `S + ρ G`: the table
`dθ^[n] (dβ^[m] p)` has a parity about `0` and about `π/2` in each variable, so a point can be
moved to a cell of the grid on the quarter period, where
`abs_eval_iterate_dθ_iterate_dβ_le_add_of_cell_differences` applies. The closure step
`Approximation.abs_le_div_one_sub_of_forall_bound` finishes. -/
theorem abs_eval_iterate_dθ_iterate_dβ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ R)
    (m n : ℕ) {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nβ) m
      (fun z ↦ centralDiff (π / 2 / Nθ) n (fun y ↦ p.eval z y) (j * (π / 2 / Nθ)))
      (i * (π / 2 / Nβ))| ≤ S)
    (hden : (n + 3) / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 +
      m / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 < 1) (β θ : ℝ) :
    |(dθ^[n] (dβ^[m] p)).eval β θ| ≤
      S / (1 - ((n + 3) / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 +
        m / 24 * (Mβ * (π / 2 / Nβ)) ^ 2)) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  -- the parities of the mixed derivative table
  obtain ⟨g₀, hg₀⟩ := hβ0.iterate_dβ m
  obtain ⟨g₁, hg₁⟩ := hβπ.iterate_dβ m
  obtain ⟨g₂, hg₂⟩ := (hθ0.iterate_dβ m).iterate_dθ n
  obtain ⟨g₃, hg₃⟩ := (hθπ.iterate_dβ m).iterate_dθ n
  refine abs_le_div_one_sub_of_forall_bound (D := Set.univ)
    (g := fun z : ℝ × ℝ ↦ (dθ^[n] (dβ^[m] p)).eval z.1 z.2) hden
    ⟨(dθ^[n] (dβ^[m] p)).l1Norm, fun z _ ↦ (dθ^[n] (dβ^[m] p)).abs_eval_le_l1Norm z.1 z.2⟩
    (fun G hG z _ ↦ ?_) (β, θ) (Set.mem_univ _)
  have hG' : ∀ x y, |(dθ^[n] (dβ^[m] p)).eval x y| ≤ G := fun x y ↦ hG (x, y) (Set.mem_univ _)
  -- move the point to the quarter period and take its cell of the grid
  obtain ⟨x', hx', y', hy', h⟩ := exists_quadrant_abs_eval_eq (hg₀.iterate_dθ n)
    (hg₁.iterate_dθ n) hg₂ hg₃ z.1 z.2
  obtain ⟨i, hi, hxi⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nβ) (x := x') hNβ
    (div_pos pi_div_two_pos hNβ') (by rwa [eβ])
  obtain ⟨j, hj, hyj⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nθ) (x := y') hNθ
    (div_pos pi_div_two_pos hNθ') (by rwa [eθ])
  have hcell := abs_eval_iterate_dθ_iterate_dβ_le_add_of_cell_differences p m n
    (a := i * (π / 2 / Nβ)) (c := j * (π / 2 / Nθ)) (hβ := π / 2 / Nβ) (hθ := π / 2 / Nθ)
    (S := S) (Γ := G) (β := x') (θ := y')
    (div_pos pi_div_two_pos hNβ') (div_pos pi_div_two_pos hNθ') hG'
    (fun u hu v hv ↦ by
      have hv' : ∃ j' ≤ Nθ, v = j' * (π / 2 / Nθ) := by
        rcases hv with rfl | rfl
        · exact ⟨j, hj.le, rfl⟩
        · exact ⟨j + 1, hj, by push_cast; ring⟩
      have hu' : ∃ i' ≤ Nβ, u = i' * (π / 2 / Nβ) := by
        rcases hu with rfl | rfl
        · exact ⟨i, hi.le, rfl⟩
        · exact ⟨i + 1, hi, by push_cast; ring⟩
      obtain ⟨j', hj', rfl⟩ := hv'
      obtain ⟨i', hi', rfl⟩ := hu'
      exact hS i' hi' j' hj')
    ⟨by linarith [hxi.1], by linarith [hxi.2]⟩ ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
  exact (h.le.trans hcell).trans_eq (by ring)

/-- **The mixed fourth derivative from mixed second differences on the quarter period.** Let
`p` be a table of degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable,
and let the second differences in `β`, with the step `hβ = π/(2Nβ)`, of the second differences
in `θ`, with the step `hθ = π/(2Nθ)`, be at most `S` in absolute value at the nodes
`(i hβ, j hθ)`, `i ≤ Nβ`, `j ≤ Nθ`. If
`ρ = (5/24) (Mθ hθ)² + (Mβ hβ)² / 8 + (Mβ hβ)² / 12 < 1`, then
`|dθ (dθ (dβ (dβ p)))| ≤ S / (1 - ρ)` at every point. This is
`abs_eval_iterate_dθ_iterate_dβ_le_div_of_quadrant_differences` at the orders `(2, 2)`. -/
theorem abs_eval_dθ_dθ_dβ_dβ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ R)
    {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nβ) 2
      (fun z ↦ centralDiff (π / 2 / Nθ) 2 (fun y ↦ p.eval z y) (j * (π / 2 / Nθ)))
      (i * (π / 2 / Nβ))| ≤ S)
    (hden : 5 / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 +
      (Mβ * (π / 2 / Nβ)) ^ 2 / 12 < 1) (β θ : ℝ) :
    |(dθ (dθ (dβ (dβ p)))).eval β θ| ≤
      S / (1 - (5 / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 +
        (Mβ * (π / 2 / Nβ)) ^ 2 / 12)) := by
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  -- the left side has the shape of the statement of the general theorem at `m = n = 2`, so that
  -- `rw [eρ]` finds it
  have eρ : (((2 : ℕ) : ℝ) + 3) / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 +
      (Mβ * (π / 2 / Nβ)) ^ 2 / 8 + ((2 : ℕ) : ℝ) / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 =
      5 / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 +
        (Mβ * (π / 2 / Nβ)) ^ 2 / 12 := by
    rw [e2]
    ring
  have key := abs_eval_iterate_dθ_iterate_dβ_le_div_of_quadrant_differences p 2 2 hβ0 hβπ hθ0
    hθπ hNβ hNθ hS (by rwa [eρ]) β θ
  rw [eρ] at key
  -- `dθ^[2] (dβ^[2] p)` unfolds to `dθ (dθ (dβ (dβ p)))`
  exact key

end TrigPoly2

end PDE.Analysis
