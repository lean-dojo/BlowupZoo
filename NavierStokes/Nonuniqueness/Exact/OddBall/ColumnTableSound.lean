/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.TableRowSound
public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePairing
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowExprSeries
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowForms
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The table rows of a residual column at a node of the ball rule

## Motivation

In the ball of radius `32` a raw residual column of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) has a table part `T_j`, and `columnTable KR KE m Ω a j`
(`TableRowPrograms.lean`) is the table that the node kernel takes for it at a node: `rowTable`
at the three rows `columnRow KR KE m a j k`, which combine the residual rows of a stored odd
field and the weighted velocity rows of the eigenfunction. `TableRowSound.lean` says what
`rowTable` computes for any three packed rows. What are the rows `columnRow` near, and what
does the general statement give for the column?

## The idea

The residual row `X` is near the row of the residual table `p k` on the window `1001` over the
scale `22² · 2^222`, and the velocity row `Y` near the row of the weighted velocity table `q k`
on the window `300` over the scale `2^80`. Moved up by `701` slots, `Y` is near the row of
`q k` on the window `1001`. So `2^61 X - 484 · 2^142 m Y` is a packed row whose entries, over
the scale `2^61 · 22² · 2^222 = 484 · 2^283`, are within `ε_R + |μ| ε_V` of the row of
`T = p k - μ q k`, `μ = m / 2^61`, and `T` is the series of that row because the tables have
the parities in `θ` of a velocity. The general statement then applies, with the size of the
row over its scale bounded by the caps of the two rows.

## Main results

* `columnRow_eq` (scope: all records, nodes, fields, multipliers): the row of a column in the
  notation of integers.
* `columnLaurentRow`, `laurentShape_columnLaurentRow` (scope: all pairs of triples of tables,
  all `μ`, `β`), `eval_sub_mul_eval_eq_laurentEval` (scope: tables with the parities of a
  velocity and degrees at most `1001` and `300` in `θ`): the row of `T` on the window `1001`,
  its shape, and `T` as its series.
* `exists_columnRow_coeff` (scope: all records, nodes, fields, multipliers and rows with
  `VelocityRowsNear`, any parities): the entries of `columnRow`, the sum of their absolute
  values, the sum of their sizes over the scale and their distance from the row of `T`.
* `columnTable_sound` (scope: the same, caps `capX ≤ 2^245`, `capY ≤ 2^92`, `|m| ≤ 2^66`,
  `Ω ≤ 2^92`, `Ω` within `δ` of `2^88 w / 484`, `w ≥ 0`, a passed test `columnSumsOk`,
  `capH ≤ 2^60`): `columnTable KR KE m Ω a j` has `WideTableSound` with the coefficient
  functions `rowTableCoef Ω (columnRow KR KE m a j)`, the exact function `-(w T i θ)`, the
  distance

  `2 (1002 / 2^49 + w (ε_R + |μ| ε_V)
      + (484 δ / 2^88) (capX / (22² · 2^222) + |μ| capY / 2^80) + capT / 2^48)`

  and the bound `2 capH / 2^48` plus that distance. It is `rowTable_sound_of_entries` at the
  rows `columnRow`.

## Relations

`rowTable_sound_of_entries`, `WideTableSound`, `rowTableCoef`, `rowTableErr`
(`TableRowSound.lean`); `columnRow`, `columnTable`, `columnSumsOk` (`TableRowPrograms.lean`);
`VelocityRowsNear`, `velocityLaurentRow` (`Exact/OddPrograms/RowsNear.lean`), which
`RowKernel.residualRowsNear` (`ProgramSound.lean`) gives for the residual rows;
`PackedRowNear.zUp`, `PackedRowNear.exists_mul_sub_mul` (staged for SymLean,
`Upstream/SymLean/Numerics/PackedRowWindow.lean`);
`eval_eq_laurentEval_velocityLaurentRow`, `laurentShape_velocityLaurentRow`
(`Exact/RowPairing/NodePairing.lean`); `LaurentShape.shift`, `smul`, `add`, `congr`,
`laurentEval_smul` (`Exact/OddPrograms/RowExprSeries.lean`); `laurentEval_sub`
(`Determinant/ResidualExactEval.lean`); `laurentEval_laurentShift`
(`Exact/InverseResidual/OperatorRowForms.lean`). The weight is in `TableWeight.lean`.

## What stays open

The hypotheses `VelocityRowsNear` of the two rows, the weight, the sizes and the test are not
discharged here. At a node of the ball family the rows are
`residualRowsNear_of_ballGroupCheck` and `weightedVelocityRowsNear_of_ballGroupCheck`
(`ExactCert/OddBall/GroupSound.lean`), the weight is `abs_shiftRight_tableWeight_sub_le`
(`TableWeight.lean`) with `shiftRight_tableWeight_le` (`ExactCert/OddBall/NodeWeights.lean`),
and the test is a part of the group check. The statement uses the caps of the two rows as
their sizes. The link between
the tables `p`, `q` and the tables of the column `T_j` of the paper (`residualTableOddTrig`,
with the normalized eigenfunction) is not made here.
-/

@[expose] public noncomputable section

open CAS.Numerics Finset
open PDE.Analysis (TrigPoly2 laurentShift)
open PDE.Analysis.TrigPoly2 (ParityAtθ)
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ LaurentShape laurentEval_smul)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (laurentEval_sub)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (RowKernel VelocityRowsNear velocityLaurentRow)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (laurentEval_laurentShift)
open NavierStokes.Nonuniqueness.Exact.RowPairing (eval_eq_laurentEval_velocityLaurentRow
  laurentShape_velocityLaurentRow)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {Nβ Nθ Mβ Mθ : ℕ}

/-- The row of a column in the notation of integers: `2^61` times the residual row less
`m · 484 · 2^142` times the weighted velocity row moved up by `701` slots. -/
theorem columnRow_eq (KR KE : RowKernel) (m : ℤ) (a j k : ℕ) :
    columnRow KR KE m a j k = 2 ^ 61 * KR.residualRow a j k -
      m * (484 * 2 ^ 142) * zUp 640 701 (KE.weightedVelocityRow a 0 k) := by
  rw [columnRow]
  change Int.ofNat (Nat.pow 2 61) * KR.residualRow a j k -
    m * Int.ofNat (Nat.mul 484 (Nat.pow 2 142)) * zUp 640 701 (KE.weightedVelocityRow a 0 k) = _
  simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **The Laurent row on the window `1001` of the component `k` of the table of a column**: the
row of the table `p k` at `β` less `μ` times the row of the table `q k`, moved from the window
`300` to the window `1001`. For three tables `p` of the residual and three tables `q` of the
weighted velocity. -/
def columnLaurentRow (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ) (q : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (μ β : ℝ) (k : Fin 3) (x : ℕ) : ℝ :=
  velocityLaurentRow p β 1001 k x - μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x

/-- The row of the table of a column has the shape of its series: symmetric for the radial
component, antisymmetric for the two others (all tables, all `μ`, `β`). -/
theorem laurentShape_columnLaurentRow (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ)
    (q : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (μ β : ℝ) (k : Fin 3) :
    LaurentShape (decide (k = 0)) 1001 (columnLaurentRow p q μ β k) := by
  have h1 : LaurentShape (decide (k = 0)) 1001
      (fun x ↦ -μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x) :=
    ((laurentShape_velocityLaurentRow q β 300 k).shift 701).smul (-μ)
  have h2 := (laurentShape_velocityLaurentRow p β 1001 k).add h1
  refine h2.congr fun x _ ↦ ?_
  change velocityLaurentRow p β 1001 k x +
      -μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x =
    velocityLaurentRow p β 1001 k x - μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x
  ring

/-- **The table of a column is the series of its row.** For three tables `p` and three tables
`q` with the parities in `θ` about `0` of a velocity, of degrees at most `1001` and `300` in
`θ`: `(p k)(β, θ) - μ (q k)(β, θ)` is the cosine series (`k = 0`) or the sine series
(`k = 1, 2`) of `columnLaurentRow p q μ β k` on the window `1001`. -/
theorem eval_sub_mul_eval_eq_laurentEval {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    (hq : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (q k)) (hNθ : Nθ ≤ 1001) (hMθ : Mθ ≤ 300)
    (μ β θ : ℝ) (k : Fin 3) :
    (p k).eval β θ - μ * (q k).eval β θ =
      laurentEval (decide (k = 0)) 1001 (columnLaurentRow p q μ β k) θ := by
  have h1 : (p k).eval β θ =
      laurentEval (decide (k = 0)) 1001 (velocityLaurentRow p β 1001 k) θ :=
    eval_eq_laurentEval_velocityLaurentRow hp hNθ β θ k
  have h2 : (q k).eval β θ =
      laurentEval (decide (k = 0)) 300 (velocityLaurentRow q β 300 k) θ :=
    eval_eq_laurentEval_velocityLaurentRow hq hMθ β θ k
  have h3 : laurentEval (decide (k = 0)) 1001
      (laurentShift 300 701 (velocityLaurentRow q β 300 k)) θ =
      laurentEval (decide (k = 0)) 300 (velocityLaurentRow q β 300 k) θ :=
    laurentEval_laurentShift (decide (k = 0)) 300 701 _ θ
  have h4 : laurentEval (decide (k = 0)) 1001
      (fun x ↦ μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x) θ =
      μ * laurentEval (decide (k = 0)) 1001
        (laurentShift 300 701 (velocityLaurentRow q β 300 k)) θ :=
    laurentEval_smul (decide (k = 0)) 1001 μ _ θ
  have h5 : laurentEval (decide (k = 0)) 1001 (columnLaurentRow p q μ β k) θ =
      laurentEval (decide (k = 0)) 1001 (velocityLaurentRow p β 1001 k) θ -
        laurentEval (decide (k = 0)) 1001
          (fun x ↦ μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x) θ :=
    laurentEval_sub (decide (k = 0)) 1001 (velocityLaurentRow p β 1001 k)
      (fun x ↦ μ * laurentShift 300 701 (velocityLaurentRow q β 300 k) x) θ
  rw [h5, h4, h3, ← h1, ← h2]

-- The unifier walks the `2003` slots of the packed row when it compares the two forms of it.
set_option maxRecDepth 16384 in
/-- **The row of a column is a packed row near the row of its table.** Let the three residual
rows of the field `j` of `KR` and the three weighted velocity rows of the field `0` of `KE`, at
the node `a`, be packed rows near the Laurent rows at `β` of the tables `p` (window `1001`,
scale `22² · 2^222`, cap `capX`, distance `εR`) and `q` (window `300`, scale `2^80`, cap
`capY`, distance `εV`). Then for every component `k` the integer `columnRow KR KE m a j k` is
the packed row of `2003` integers `z x`, with

* `∑ |z x| ≤ 2^61 capX + |m| · 484 · 2^142 · capY`;
* `∑ |z x / σ| ≤ capX / (22² · 2^222) + |μ| capY / 2^80`;
* `∑ |z x / σ - columnLaurentRow p q μ β k x| ≤ εR + |μ| εV`,

where `σ = 2^61 · 22² · 2^222` and `μ = m / 2^61`. The parities of the slots are not used. -/
theorem exists_columnRow_coeff {KR KE : RowKernel} {m : ℤ} {a j capX capY : ℕ}
    {ρ π : Fin 3 → ℕ} {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {β εR εV : ℝ}
    (hR : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) ρ capX
      (fun k ↦ KR.residualRow a j k) p β εR)
    (hV : VelocityRowsNear 640 300 (2 ^ 80) π capY
      (fun k ↦ KE.weightedVelocityRow a 0 k) q β εV) (k : Fin 3) :
    ∃ z : ℕ → ℤ, columnRow KR KE m a j k = zPack 640 2003 z ∧
      ∑ x ∈ range 2003, |z x| ≤ 2 ^ 61 * (capX : ℤ) + |m| * (484 * 2 ^ 142) * capY ∧
      ∑ x ∈ range 2003, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222))| ≤
        (capX : ℝ) / (22 ^ 2 * 2 ^ 222) + |(m : ℝ) / 2 ^ 61| * ((capY : ℝ) / 2 ^ 80) ∧
      ∑ x ∈ range 2003, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) -
        columnLaurentRow p q (m / 2 ^ 61) β k x| ≤ εR + |(m : ℝ) / 2 ^ 61| * εV := by
  have hα : ((2 ^ 61 : ℤ) : ℝ) * (22 ^ 2 * 2 ^ 222) = 1 * (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact (one_mul _).symm
  have hS : (484 : ℝ) * 2 ^ 142 * 2 ^ 80 = 22 ^ 2 * 2 ^ 222 := by
    rw [show (222 : ℕ) = 142 + 80 from rfl, pow_add]
    ring
  have h61 : (2 : ℝ) ^ 61 ≠ 0 := by positivity
  have hβ : ((m * (484 * 2 ^ 142) : ℤ) : ℝ) * 2 ^ 80 =
      (m : ℝ) / 2 ^ 61 * (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) := by
    rw [← mul_assoc ((m : ℝ) / 2 ^ 61), div_mul_cancel₀ _ h61, ← hS, Int.cast_mul, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]
    ring
  obtain ⟨z, hz, hcap, hsize, hdist⟩ := PackedRowNear.exists_mul_sub_mul (hR k)
    ((hV k).zUp 701 (N := 2 * 1001 + 1) (by norm_num)) (2 ^ 61) (m * (484 * 2 ^ 142))
    (σ := 2 ^ 61 * (22 ^ 2 * 2 ^ 222)) (by positivity) (by positivity) (by positivity) hα hβ
  have hterm : ∀ x, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) -
        columnLaurentRow p q (m / 2 ^ 61) β k x| =
      |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) -
        (1 * velocityLaurentRow p β 1001 k x - (m : ℝ) / 2 ^ 61 *
          (if 701 ≤ x ∧ x - 701 < 2 * 300 + 1 then velocityLaurentRow q β 300 k (x - 701)
            else 0))| := fun x ↦ by
    rw [columnLaurentRow, laurentShift, one_mul (velocityLaurentRow p β 1001 k x)]
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [columnRow_eq]
    exact hz
  · calc ∑ x ∈ range 2003, |z x|
        ≤ |(2 : ℤ) ^ 61| * capX + |m * (484 * 2 ^ 142)| * capY := hcap
      _ = 2 ^ 61 * (capX : ℤ) + |m| * (484 * 2 ^ 142) * capY := by
          rw [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 61), abs_mul,
            abs_of_pos (by positivity : (0 : ℤ) < 484 * 2 ^ 142)]
  · calc ∑ x ∈ range 2003, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222))|
        ≤ |(1 : ℝ)| * (capX / |(22 : ℝ) ^ 2 * 2 ^ 222|) +
            |(m : ℝ) / 2 ^ 61| * (capY / |(2 : ℝ) ^ 80|) := hsize
      _ = capX / (22 ^ 2 * 2 ^ 222) + |(m : ℝ) / 2 ^ 61| * (capY / 2 ^ 80) := by
          rw [abs_one, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 22 ^ 2 * 2 ^ 222),
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
  · calc ∑ x ∈ range 2003, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) -
          columnLaurentRow p q (m / 2 ^ 61) β k x|
        = ∑ x ∈ range 2003, |(z x : ℝ) / (2 ^ 61 * (22 ^ 2 * 2 ^ 222)) -
            (1 * velocityLaurentRow p β 1001 k x - (m : ℝ) / 2 ^ 61 *
              (if 701 ≤ x ∧ x - 701 < 2 * 300 + 1 then velocityLaurentRow q β 300 k (x - 701)
                else 0))| := sum_congr rfl fun x _ ↦ hterm x
      _ ≤ |(1 : ℝ)| * εR + |(m : ℝ) / 2 ^ 61| * εV := hdist
      _ = εR + |(m : ℝ) / 2 ^ 61| * εV := by rw [abs_one, one_mul]

-- The lemma below compares sums and products of powers of two up to `2 ^ 402`; they are above
-- 256, the default limit up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- For caps, a multiplier and a weight within the stated sizes, the weight times the bound of
the sum of the absolute values of the entries of the row of a column is at most `2 ^ 402`. -/
private theorem weight_mul_cap_le {capX capY Ω : ℕ} {m : ℤ} (hX : capX ≤ 2 ^ 245)
    (hY : capY ≤ 2 ^ 92) (hm : |m| ≤ 2 ^ 66) (hΩ : Ω ≤ 2 ^ 92) :
    (Ω : ℤ) * (2 ^ 61 * (capX : ℤ) + |m| * (484 * 2 ^ 142) * capY) ≤ 2 ^ 402 := by
  have hX' : (capX : ℤ) ≤ 2 ^ 245 := by exact_mod_cast hX
  have hY' : (capY : ℤ) ≤ 2 ^ 92 := by exact_mod_cast hY
  have hΩ' : (Ω : ℤ) ≤ 2 ^ 92 := by exact_mod_cast hΩ
  have h1 : 2 ^ 61 * (capX : ℤ) ≤ 2 ^ 61 * 2 ^ 245 :=
    mul_le_mul_of_nonneg_left hX' (by positivity)
  have h2 : |m| * (484 * 2 ^ 142) * (capY : ℤ) ≤ 2 ^ 66 * (484 * 2 ^ 142) * 2 ^ 92 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hY' (Nat.cast_nonneg capY)
      (by positivity)
  have h3 : (2 : ℤ) ^ 61 * 2 ^ 245 + 2 ^ 66 * (484 * 2 ^ 142) * 2 ^ 92 ≤ 2 ^ 310 := by
    norm_num
  have h4 : (0 : ℤ) ≤ 2 ^ 61 * (capX : ℤ) + |m| * (484 * 2 ^ 142) * capY := by positivity
  have h5 : (2 : ℤ) ^ 92 * 2 ^ 310 = 2 ^ 402 := (pow_add (2 : ℤ) 92 310).symm
  exact (mul_le_mul hΩ' ((add_le_add h1 h2).trans h3) h4 (by positivity)).trans h5.le

/-- The scale of the row of a column: `2^61 · 22² · 2^222 = 484 · 2^283`. -/
private theorem columnScale_eq : (2 : ℝ) ^ 61 * (22 ^ 2 * 2 ^ 222) = 484 * 2 ^ 283 := by
  have h : (2 : ℝ) ^ 283 = 2 ^ 61 * 2 ^ 222 := pow_add (2 : ℝ) 61 222
  rw [h]
  norm_num

/-- **The six table rows of a residual column at a node are sound.** Let the three residual
rows of the field `j` of `KR` and the three weighted velocity rows of the field `0` of `KE` at
the node `a` be packed rows near the Laurent rows at `β` of the tables `p` (degree at most
`1001` in `θ`, window `1001`, scale `22² · 2^222`, cap `capX ≤ 2^245`, distance `εR`) and `q`
(degree at most `300`, window `300`, scale `2^80`, cap `capY ≤ 2^92`, distance `εV`), both
triples with the parities in `θ` of a velocity. Let `|m| ≤ 2^66`, let the weight `Ω ≤ 2^92` be
within `δ` of `2^88 w / 484` with `w ≥ 0`, and let the test `columnSumsOk` pass with the caps
`capH ≤ 2^60` and `capT`. Then `columnTable KR KE m Ω a j` has `WideTableSound` with the
coefficient functions `rowTableCoef Ω (columnRow KR KE m a j)`, the exact function
`-(w T i θ)` for the table `T i θ = (p i)(β, θ) - μ (q i)(β, θ)`, `μ = m / 2^61`, the distance

`rowTableErr w δ (εR + |μ| εV) (capX / (22² · 2^222) + |μ| capY / 2^80) capT`

and the bound `2 capH / 2^48` plus that distance. It is `rowTable_sound_of_entries` at the
rows `columnRow`; the parities of the slots of the two rows are not used. -/
theorem columnTable_sound {KR KE : RowKernel} {m : ℤ} {Ω a j capX capY capH capT : ℕ}
    {ρ π : Fin 3 → ℕ} {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {β w δ εR εV : ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    (hq : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (q k)) (hNθ : Nθ ≤ 1001) (hMθ : Mθ ≤ 300)
    (hR : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) ρ capX
      (fun k ↦ KR.residualRow a j k) p β εR)
    (hV : VelocityRowsNear 640 300 (2 ^ 80) π capY
      (fun k ↦ KE.weightedVelocityRow a 0 k) q β εV)
    (hX : capX ≤ 2 ^ 245) (hY : capY ≤ 2 ^ 92) (hm : |m| ≤ 2 ^ 66) (hΩ92 : Ω ≤ 2 ^ 92)
    (hΩ : |(Ω : ℝ) - 2 ^ 88 * w / 484| ≤ δ) (hw : 0 ≤ w)
    (hsums : columnSumsOk KR KE m Ω a j capH capT = true) (hcapH : capH ≤ 2 ^ 60) :
    WideTableSound (columnTable KR KE m Ω a j) (rowTableCoef Ω (columnRow KR KE m a j))
      (fun i θ ↦ -(w * ((p i).eval β θ - (m : ℝ) / 2 ^ 61 * (q i).eval β θ)))
      (rowTableErr w δ (εR + |(m : ℝ) / 2 ^ 61| * εV)
        (capX / (22 ^ 2 * 2 ^ 222) + |(m : ℝ) / 2 ^ 61| * (capY / 2 ^ 80)) capT)
      (2 * capH / 2 ^ 48 + rowTableErr w δ (εR + |(m : ℝ) / 2 ^ 61| * εV)
        (capX / (22 ^ 2 * 2 ^ 222) + |(m : ℝ) / 2 ^ 61| * (capY / 2 ^ 80)) capT) := by
  have hfun : (fun (i : Fin 3) (θ : ℝ) ↦
      -(w * laurentEval (decide (i = 0)) 1001 (columnLaurentRow p q (m / 2 ^ 61) β i) θ)) =
      fun i θ ↦ -(w * ((p i).eval β θ - (m : ℝ) / 2 ^ 61 * (q i).eval β θ)) :=
    funext fun i ↦ funext fun θ ↦ congrArg (fun y : ℝ ↦ -(w * y))
      (eval_sub_mul_eval_eq_laurentEval hp hq hNθ hMθ ((m : ℝ) / 2 ^ 61) β θ i).symm
  rw [← hfun]
  exact rowTable_sound_of_entries (Z := columnRow KR KE m a j)
    (fun k ↦ exists_columnRow_coeff (m := m) hR hV k)
    (fun k ↦ laurentShape_columnLaurentRow p q (m / 2 ^ 61) β k) columnScale_eq
    (weight_mul_cap_le hX hY hm hΩ92) hΩ hw hsums hcapH

end NavierStokes.Nonuniqueness.Exact.OddBall
