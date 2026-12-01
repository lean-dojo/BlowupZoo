/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Rows

/-!
# The Laurent rows of a sum of two tables

## Motivation

A table in `(β, θ)` is often the sum of two tables whose rows in `θ` come from two runs of a
program, with different data. Each run knows the Laurent row of its own table. Is the Laurent
row of the sum the sum of the two rows, slot by slot and on every window?

## The idea

The row `rowθ` of a table at given modes in `β` is additive in the table (`rowθ_add`). The
coefficients `cosLaurent T f a` and `sinLaurent T f a` of one mode are, at a slot, one of `a`,
`a / 2`, `-(a / 2)` and `0`, and which of the four depends on the window, the frequency and
the slot only. So they are additive in the amplitude `a`. A Laurent row of a table is the sum
over the frequencies of these coefficients with the entries of `rowθ` as amplitudes, hence
additive in the table.

## Main results

* `cosLaurent_add`, `sinLaurent_add` (scope: all windows, frequencies, pairs of amplitudes and
  slots): the coefficients of one mode are additive in the amplitude.
* `TrigPoly2.cosLaurentRowθ_add`, `TrigPoly2.sinLaurentRowθ_add` (scope: all pairs of tables of
  one pair of degrees over a field with an algebra map to `ℝ`, all modes in `β`, all windows,
  also below the degree in `θ`, and all slots): the Laurent rows of `p + q` are the sums of the
  Laurent rows of `p` and of `q`.

## Relations

Uses `rowθ_add`, `cosLaurentRowθ`, `sinLaurentRowθ` (staged, `TrigPoly2Rows.lean`) and
`cosLaurent`, `sinLaurent` (PDEAtlas, `TrigLaurent.lean`). The first two statements belong in
`TrigLaurent.lean` next to `cosLaurent_symm`, the other two in `TrigPoly2Rows.lean` next to the
two rows. The row of a sum before it is spread over a window is `rowθ_add`, which is not
stated again here. BlowupZoo uses the statements for three packed rows near the rows of a sum
of two triples of tables (`VelocityRowsNear.add`,
`NavierStokes/Nonuniqueness/Exact/AuxSolve/RowsNearAdd.lean`).

## What stays open

Differences, negatives and multiples of tables are not stated for the Laurent rows; for
`rowθ` they are `rowθ_sub`, `rowθ_neg` and `rowθ_smul`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- The coefficients of a cosine mode are additive in the amplitude: on every window `T`, for
every frequency `f` and at every slot `i`, the coefficient of `(a + b) cos (f θ)` is the sum of
those of `a cos (f θ)` and `b cos (f θ)`. -/
theorem cosLaurent_add (T f : ℕ) (a b : ℝ) (i : ℕ) :
    cosLaurent T f (a + b) i = cosLaurent T f a i + cosLaurent T f b i := by
  unfold cosLaurent
  split_ifs <;> ring

/-- The coefficients of a sine mode are additive in the amplitude: on every window `T`, for
every frequency `f` and at every slot `i`, the coefficient of `(a + b) sin (f θ)` is the sum of
those of `a sin (f θ)` and `b sin (f θ)`. -/
theorem sinLaurent_add (T f : ℕ) (a b : ℝ) (i : ℕ) :
    sinLaurent T f (a + b) i = sinLaurent T f a i + sinLaurent T f b i := by
  unfold sinLaurent
  split_ifs <;> ring

namespace TrigPoly2

open Finset

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- **The cosine row of a sum of two tables is the sum of the cosine rows**, at all modes in
`β`, on every window `T` and at every slot `i`. -/
theorem cosLaurentRowθ_add (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p + q).cosLaurentRowθ A T i = p.cosLaurentRowθ A T i + q.cosLaurentRowθ A T i := by
  simp only [cosLaurentRowθ, rowθ_add, cosLaurent_add, sum_add_distrib]

/-- **The sine row of a sum of two tables is the sum of the sine rows**, at all modes in `β`,
on every window `T` and at every slot `i`. -/
theorem sinLaurentRowθ_add (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p + q).sinLaurentRowθ A T i = p.sinLaurentRowθ A T i + q.sinLaurentRowθ A T i := by
  simp only [sinLaurentRowθ, rowθ_add, sinLaurent_add, sum_add_distrib]

end TrigPoly2

end PDE.Analysis
