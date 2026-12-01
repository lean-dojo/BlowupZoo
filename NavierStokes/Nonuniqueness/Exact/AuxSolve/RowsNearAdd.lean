/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowsAdd
public import Upstream.SymLean.Numerics.PackedRowNearAdd

/-!
# Three packed rows near the rows of a sum of two triples of tables

## Motivation

The field whose norm bounds the residual of the solve of (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum of two triples of tables, and at a node `β` the rows of the
two triples come from two records of the row program. Each record gives three packed rows near
the rows of its triple (`VelocityRowsNear`). Are the sums of the integers three packed rows
near the rows of the sum of the triples, and with which cap and which distance?

## The idea

The row that carries a component is the cosine row of its table for the radial component and
the sine row for the other two (`velocityLaurentRow`), and both rows are additive in the table.
The sum of two packed rows near two real rows is a packed row near the sum of the real rows,
with the caps and the distances added. The two facts are put together component by component.

## Main results

* `velocityLaurentRow_add` (scope: all pairs of triples of tables of one pair of degrees, all
  `β`, all windows, components and slots): the row of the component `k` of `p + q` is the sum
  of the rows of the component `k` of `p` and of `q`.
* `VelocityRowsNear.add` (scope: all pairs of triples of tables of one pair of degrees and all
  pairs of triples of integers with one slot width, window, scale and triple of slot parities,
  all caps and distances, all `β`): the integers `X k + Y k` are packed rows near the rows of
  `p + q`, with the cap `cap₁ + cap₂` and the distance `ε₁ + ε₂`.

## Relations

`velocityLaurentRow`, `VelocityRowsNear` (`Exact/OddPrograms/RowsNear.lean`), next to which
both statements belong; `PDE.Analysis.TrigPoly2.cosLaurentRowθ_add`, `sinLaurentRowθ_add`
(staged, `Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2RowsAdd.lean`);
`CAS.Numerics.PackedRowNear.add` (staged, `Upstream/SymLean/Numerics/PackedRowNearAdd.lean`).
The cap and the distance of the sum can be raised afterwards with `VelocityRowsNear.mono`.

## What stays open

Differences and multiples of triples are not stated. Two triples of integers over two scales
or with two triples of slot parities are not treated.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics

variable {Nβ Nθ : ℕ}

/-- **The row of a component of a sum of two triples of tables is the sum of the rows.** For
all triples `p`, `q` of tables of one pair of degrees, every `β`, every window `T`, every
component `k` and every slot `i`. -/
theorem velocityLaurentRow_add (p q : Fin 3 → TrigPoly2 Nβ Nθ ℝ) (β : ℝ) (T : ℕ) (k : Fin 3)
    (i : ℕ) :
    velocityLaurentRow (p + q) β T k i =
      velocityLaurentRow p β T k i + velocityLaurentRow q β T k i := by
  unfold velocityLaurentRow
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
    exact cosLaurentRowθ_add (p k) (q k) (trigModes β) T i
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
    exact sinLaurentRowθ_add (p k) (q k) (trigModes β) T i

/-- **The sums of three packed rows near the rows of two triples of tables are near the rows
of the sum of the triples.** Let the integers `X k` be packed rows near the rows at `β` of the
tables `p k`, with the cap `cap₁` and the distance `ε₁`, and the integers `Y k` packed rows
near the rows of the tables `q k`, with `cap₂` and `ε₂`, both with the slot width `W`, the
window `T`, the scale `σ` and the slot parities `π`. Then the integers `X k + Y k` are packed
rows near the rows of the tables `p k + q k`, with the cap `cap₁ + cap₂` and the distance
`ε₁ + ε₂`. -/
theorem VelocityRowsNear.add {W T : ℕ} {σ : ℝ} {π : Fin 3 → ℕ} {cap₁ cap₂ : ℕ}
    {X Y : Fin 3 → ℤ} {p q : Fin 3 → TrigPoly2 Nβ Nθ ℝ} {β ε₁ ε₂ : ℝ}
    (hX : VelocityRowsNear W T σ π cap₁ X p β ε₁)
    (hY : VelocityRowsNear W T σ π cap₂ Y q β ε₂) :
    VelocityRowsNear W T σ π (cap₁ + cap₂) (fun k ↦ X k + Y k) (p + q) β (ε₁ + ε₂) := fun k ↦ by
  rw [show velocityLaurentRow (p + q) β T k = fun i ↦
      velocityLaurentRow p β T k i + velocityLaurentRow q β T k i from
    funext fun i ↦ velocityLaurentRow_add p q β T k i]
  exact (hX k).add (hY k)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
