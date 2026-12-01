/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear
public import Upstream.SymLean.Numerics.PackedRowNearSub
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowWindows

/-!
# The rows of a difference of two tables on windows of different sizes

## Motivation

A node test forms, on integers, the rows `subScaledRow W d c x y = x - c · y · 2^(W d)` from
the rows `x` of three tables `p` on a window `T` and the rows `y` of three tables `q` of a
smaller degree on a window `S = T - d`. The norm of the field with the tables `p - μ q` needs
these integers as rows of `p - μ q`. Near which rows are they, and how near?

## The idea

On the window `T = S + d` the Laurent row of the padded table `q` is its row on the window
`S` moved up by `d` slots (`cosLaurentRowθ_add_eq_laurentShift`), and the rows are linear in
the table. So the row of `p_k - μ q_k` is the row of `p_k` minus `μ` times the moved row of
`q_k`. If the scales satisfy `c σy = μ σ`, the integer row `x - c y 2^(W d)` is near it at the
scale `σ` of `x`, within `εx + |μ| εy`, by `PackedRowNear.sub_mul_zUp`.

## Main results

Both for all triples of tables over `ℝ` with `Mβ ≤ Nβ`, `Mθ ≤ Nθ`, all `β`, all windows
`S ≥ Mθ` and shifts `d` (scope: all).

* `velocityLaurentRow_sub_smul_resize`: the row of the component `k` of the tables
  `p k - μ • (q k).resize` on the window `S + d` is the row of `p` minus `μ` times
  `laurentShift S d` of the row of `q` on the window `S`, at every slot.
* `VelocityRowsNear.sub_smul_resize`: if `X` is near the rows of `p` on the window `T = S + d` at
  the scale `σ` and `Y` near the rows of `q` on the window `S` at the scale `σy`, with
  `c σy = μ σ` and slot parities that differ by `d`, the integers
  `subScaledRow W d c (X k) (Y k)` are near the rows of `p k - μ • (q k).resize` at the scale
  `σ`, within `εx + |μ| εy`, with the cap `capx + |c| capy`.

## Relations

`subScaledRow` (`NodePrograms.lean`); `velocityLaurentRow`, `VelocityRowsNear`
(`Exact/OddPrograms/RowsNear.lean`); `CAS.Numerics.PackedRowNear.sub_mul_zUp` (staged,
`Upstream/SymLean/Numerics/PackedRowNearSub.lean`); `TrigPoly2.cosLaurentRowθ_sub`,
`cosLaurentRowθ_smul`, `cosLaurentRowθ_resize`, `cosLaurentRowθ_add_eq_laurentShift` and their
sine twins (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2RowWindows.lean`). The cap
of the statement is replaced by a checked size with `VelocityRowsNear.of_zAbsSum_le`
(`NodeSound.lean`). The user is the node family of the odd residual columns
(`ExactCert/OddPairing/ColumnRows.lean`).

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.OddPrograms

variable {Mβ Mθ Nβ Nθ : ℕ}

/-- **The row of a component of `p - μ q` on the window of `p`.** For tables `p k` of the
degrees `(Nβ, Nθ)` and `q k` of the degrees `(Mβ, Mθ)` with `Mβ ≤ Nβ`, `Mθ ≤ Nθ`, a window
`S ≥ Mθ` and every `d`, `μ`, `β`: the Laurent row that carries the component `k` of the tables
`p k - μ • (q k).resize`, on the window `S + d`, is at every slot `i` the row of `p` on that
window minus `μ` times the row of `q` on the window `S` moved up by `d` slots. -/
theorem velocityLaurentRow_sub_smul_resize (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ)
    (q : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Mβ ≤ Nβ) (h₂ : Mθ ≤ Nθ) (μ β : ℝ) {S : ℕ}
    (hS : Mθ ≤ S) (d : ℕ) (k : Fin 3) (i : ℕ) :
    velocityLaurentRow (fun k ↦ p k - μ • ((q k).resize : TrigPoly2 Nβ Nθ ℝ)) β (S + d) k i =
      velocityLaurentRow p β (S + d) k i -
        μ * laurentShift S d (velocityLaurentRow q β S k) i := by
  by_cases hk : k = 0
  · have e : ∀ {N M : ℕ} (r : Fin 3 → TrigPoly2 N M ℝ) (T : ℕ),
        velocityLaurentRow r β T k = (r k).cosLaurentRowθ (trigModes β) T :=
      fun r T ↦ ite_eq_left hk
    rw [e, e, e, cosLaurentRowθ_sub, cosLaurentRowθ_smul, Algebra.algebraMap_self_apply,
      cosLaurentRowθ_resize _ h₁ h₂, cosLaurentRowθ_add_eq_laurentShift _ _ hS]
  · have e : ∀ {N M : ℕ} (r : Fin 3 → TrigPoly2 N M ℝ) (T : ℕ),
        velocityLaurentRow r β T k = (r k).sinLaurentRowθ (trigModes β) T :=
      fun r T ↦ ite_eq_right hk
    rw [e, e, e, sinLaurentRowθ_sub, sinLaurentRowθ_smul, Algebra.algebraMap_self_apply,
      sinLaurentRowθ_resize _ h₁ h₂, sinLaurentRowθ_add_eq_laurentShift _ _ hS]

/-- **The rows `x - c y 2^(W d)` near the rows of `p - μ q`.** Let the three integers `X k` be
near the rows of the tables `p k` (degrees `(Nβ, Nθ)`) at `β` on the window `T = S + d`, at the
scale `σ ≠ 0`, with the slot parities `πx`, the cap `capx` and the distance `εx`; and the
three integers `Y k` near the rows of the tables `q k` (degrees `(Mβ, Mθ)`, `Mβ ≤ Nβ`,
`Mθ ≤ Nθ`, `Mθ ≤ S`) on the window `S`, at the scale `σy ≠ 0`, with the parities `πy`, the cap
`capy` and the distance `εy`. If `(πy k + d) % 2 = πx k` for every `k` and the integer `c` and
the real `μ` satisfy `c σy = μ σ`, then the integers `subScaledRow W d c (X k) (Y k)` are near
the rows of the tables `p k - μ • (q k).resize` on the window `T`, at the scale `σ`, with the
parities `πx`, the cap `capx + |c| capy` and the distance `εx + |μ| εy`. For all slot widths,
windows, scales, caps and tables. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowsNear.sub_smul_resize
    {W T S d capx capy : ℕ} {σ σy β εx εy μ : ℝ} {c : ℤ} {πx πy : Fin 3 → ℕ}
    {X Y : Fin 3 → ℤ} {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    (hX : VelocityRowsNear W T σ πx capx X p β εx)
    (hY : VelocityRowsNear W S σy πy capy Y q β εy) (hT : T = S + d) (h₁ : Mβ ≤ Nβ)
    (h₂ : Mθ ≤ Nθ) (hS : Mθ ≤ S) (hπ : ∀ k, (πy k + d) % 2 = πx k) (hσ : σ ≠ 0)
    (hσy : σy ≠ 0) (hc : (c : ℝ) * σy = μ * σ) :
    VelocityRowsNear W T σ πx (capx + c.natAbs * capy)
      (fun k ↦ subScaledRow W d c (X k) (Y k))
      (fun k ↦ p k - μ • ((q k).resize : TrigPoly2 Nβ Nθ ℝ)) β (εx + |μ| * εy) := by
  subst hT
  intro k
  have h := (hX k).sub_mul_zUp (hY k) (d := d) (by omega) (hπ k) hσ hσy hc
  have e : velocityLaurentRow (fun k ↦ p k - μ • ((q k).resize : TrigPoly2 Nβ Nθ ℝ)) β (S + d)
        k =
      fun i ↦ velocityLaurentRow p β (S + d) k i -
        μ * (if d ≤ i ∧ i - d < 2 * S + 1 then velocityLaurentRow q β S k (i - d) else 0) :=
    funext fun i ↦ velocityLaurentRow_sub_smul_resize p q h₁ h₂ μ β hS d k i
  rw [e]
  exact h

end NavierStokes.Nonuniqueness.Exact.RowPairing
