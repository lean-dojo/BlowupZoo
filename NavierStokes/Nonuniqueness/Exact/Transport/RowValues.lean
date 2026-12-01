/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSeries
public import NavierStokes.Nonuniqueness.Exact.Transport.TableValues

/-!
# The value of a forcing table against the forcing row of the program

## Motivation

At a row `β` the kernel program of the forcing rows holds, for an even field and an odd field,
three integer rows (`forcingVal`). The form of the row is a sum of squares of values of the
forcing table `(a·∇)u + (u·∇)a`. How far is `s` times a value of the table from `sin^ε θ / 4`
times the cosine series of the row of the program, in terms of the errors of the parts?

## The idea

The value of the table is a bilinear expression of the ten transported values of the two fields
(`eval_forcing_eq_sum`). Three replacements lead to the row of the program, and each has an
explicit error. The values are replaced by the values of the cosine parts (errors `δA`, `δU` of
the parts, with a bound of the series of each part); then the expression is `sin^ε θ` times the
polynomial `transportPart` of the parts, exactly. The exact numbers `sin β cos² β`,
`sin² β cos β`, `cos β` and the exact products of two part series are replaced by the words of
the program and by the series of the rounded products (errors `δw` and half a unit for each of
the `4T + 1` slots). The sum of the two transports is rounded once more (half a unit for each of
the `4T + 5` slots). Every step is a bound of a difference of two sums of five products.

## Main results

All for every window `T`, all shifts `s₁, s₂ ≥ 1`, all integer parts with symmetric rows, all
words and every point (scope: all).

* `transportOf`, `tableTransportValues_eq`, `mul_eval_forcing_eq`, `mul_eval_forcing_add_eq`:
  `s` times the value of a forcing table, and of the sum of two forcing tables with the same
  first family, as the bilinear expression of the transported values.
* `transportPart_eq_transportPoly`, `transportPoly_div`, `abs_transportPoly_sub_le`: the
  polynomial of the program against the polynomial of the parts.
* `abs_sum_mul_interactionCoeff_sub_le`, `sum_mul_interactionCoeff_add`, `PartBounds`,
  `abs_partVec_le`, `abs_partVec_le_partVec`: the bilinear expression is Lipschitz, with a bound
  for each part, and additive.
* `abs_transport_sub_le`: one transport against the polynomial of the program.
* `abs_laurentCos_forcingVal_sub_le`: the last rounding.
* `rowValueError`, `abs_forcingValue_sub_le`: the bilinear expression of the true values against
  `sin^ε θ / 4` times the series of the forcing row of the program.

## Relations

`eval_forcing_eq_sum`, `tableTransportValues`, `tableTransportedValues`, `transportPart`,
`sum_mul_interactionCoeff_partVec` (`Exact/Transport/TableValues.lean`); `interactionCoeff`,
`partVec` (level 8); `transportPoly`, `prodCos`, `abs_prodCos_sub_le`,
`laurentCos_transportVal` (`Exact/Transport/RowSeries.lean`); `forcingVal`
(`Exact/Transport/RowSpec.lean`). Level 8 bounds the same kind of difference for two even fields
with `abs_pairPolyValue_sub_le` on `interactionPoly`; here the second replacement (words and
rounded products) has no twin there, so both are done by one elementary bound
(`abs_mul_sub_mul_le`). `Exact/Transport/RowSound.lean` uses `abs_forcingValue_sub_le` at the
nodes of the sine rule.

## What stays open

Nothing here. The errors `δA`, `δU` and the bounds of the part series are hypotheses: they come
from the bridges of the two fields and from the guards.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile.CompactifiedTrig

variable {Mβ Mθ Mβ' Mθ' Kβ Kθ Nβ Nθ : ℕ}

/-! ### Elementary bounds -/

/-- The absolute value of a product is at most the product of bounds of the factors. -/
theorem abs_mul_le_mul_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- A factor of absolute value at most one does not increase a bound. -/
theorem abs_mul_le_of_abs_le_one {s x E : ℝ} (hs : |s| ≤ 1) (hx : |x| ≤ E) : |s * x| ≤ E := by
  have h := abs_mul_le_mul_of_abs_le hs hx
  rwa [one_mul] at h

/-- A number within `δ` of a number of absolute value at most `X` has absolute value at most
`X + δ`. -/
theorem abs_le_add_of_abs_sub_le {x x' X δ : ℝ} (hx' : |x'| ≤ X) (h : |x - x'| ≤ δ) :
    |x| ≤ X + δ := by
  have := abs_sub_abs_le_abs_sub x x'
  linarith

/-- **The difference of two products**: `|x y - x' y'| ≤ δ Y + X ε` when `|x - x'| ≤ δ`,
`|y - y'| ≤ ε`, `|x'| ≤ X` and `|y| ≤ Y`. -/
theorem abs_mul_sub_mul_le {x x' y y' δ ε X Y : ℝ} (hx : |x - x'| ≤ δ) (hy : |y - y'| ≤ ε)
    (hx' : |x'| ≤ X) (hyb : |y| ≤ Y) : |x * y - x' * y'| ≤ δ * Y + X * ε := by
  have h1 := abs_mul_le_mul_of_abs_le hx hyb
  have h2 := abs_mul_le_mul_of_abs_le hx' hy
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- A sum of five numbers of absolute value at most `E` has absolute value at most `5 E`. -/
theorem abs_add_five_le {d₁ d₂ d₃ d₄ d₅ E : ℝ} (h₁ : |d₁| ≤ E) (h₂ : |d₂| ≤ E) (h₃ : |d₃| ≤ E)
    (h₄ : |d₄| ≤ E) (h₅ : |d₅| ≤ E) : |d₁ + d₂ + d₃ + d₄ + d₅| ≤ 5 * E := by
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  have a₄ := abs_le.mp h₄
  have a₅ := abs_le.mp h₅
  rw [abs_le]
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2, a₅.1, a₅.2]

/-- A sum of five numbers with five bounds of their absolute values has absolute value at most
the sum of the bounds. -/
theorem abs_add_five_le' {d₁ d₂ d₃ d₄ d₅ E₁ E₂ E₃ E₄ E₅ : ℝ} (h₁ : |d₁| ≤ E₁) (h₂ : |d₂| ≤ E₂)
    (h₃ : |d₃| ≤ E₃) (h₄ : |d₄| ≤ E₄) (h₅ : |d₅| ≤ E₅) :
    |d₁ + d₂ + d₃ + d₄ + d₅| ≤ E₁ + E₂ + E₃ + E₄ + E₅ := by
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  have a₄ := abs_le.mp h₄
  have a₅ := abs_le.mp h₅
  rw [abs_le]
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2, a₅.1, a₅.2]

/-- The square of a number of absolute value at most one has absolute value at most one. -/
theorem abs_sq_le_one {x : ℝ} (h : |x| ≤ 1) : |x ^ 2| ≤ 1 := by
  rw [pow_two]
  exact abs_mul_le_of_abs_le_one h h

/-- The factors `1, sin θ, sin θ` of the three frame components have absolute value at most
one. -/
theorem abs_frameFactor_le_one (θ : ℝ) (k : Fin 3) :
    |![1, Real.sin θ, Real.sin θ] k| ≤ 1 := by
  fin_cases k
  · exact abs_one.le
  · exact Real.abs_sin_le_one θ
  · exact Real.abs_sin_le_one θ

/-! ### The bilinear expression of the transported values -/

/-- The four transporting values among the ten transported values of a field: the entries
`0, 1, 2, 9` (the three tables and the swirl table over `sin θ`). -/
def transportOf (x : Fin 10 → ℝ) (v : Fin 4) : ℝ := x (![0, 1, 2, 9] v)

/-- The transporting values of a sum of two fields are the sums. -/
theorem transportOf_add (y y' : Fin 10 → ℝ) (v : Fin 4) :
    transportOf (fun w ↦ y w + y' w) v = transportOf y v + transportOf y' v :=
  rfl

/-- A sum against the transporting values of a sum of two fields splits. -/
theorem sum_transportOf_add_mul (y y' : Fin 10 → ℝ) (c : Fin 4 → ℝ) :
    ∑ v, transportOf (fun w ↦ y w + y' w) v * c v =
      ∑ v, transportOf y v * c v + ∑ v, transportOf y' v * c v := by
  simp only [transportOf_add, add_mul, sum_add_distrib]

/-- The transporting values of a family of tables are four of its transported values. -/
theorem tableTransportValues_eq (A : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) (v : Fin 4) :
    tableTransportValues A β θ v = transportOf (tableTransportedValues A β θ) v := by
  fin_cases v <;> rfl

/-- The transporting values of the values of parts. -/
theorem transportOf_partVec (s : ℝ) (a : ℕ → ℝ) (v : Fin 4) :
    transportOf (partVec s a) v = ![a 0, s * a 1, s * a 9, a 9] v := by
  fin_cases v <;> rfl

/-- **`s` times the value of a forcing table** is the bilinear expression of the transported
values of the two families, each transporting the other. For any two families of tables and
every `s ≠ 0`. -/
theorem mul_eval_forcing_eq {s : ℝ} (hs : s ≠ 0) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) (β θ : ℝ) :
    s * (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      ∑ v, transportOf (tableTransportedValues A β θ) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues U β θ) k v +
        ∑ v, transportOf (tableTransportedValues U β θ) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues A β θ) k v := by
  have e : ∀ X : ℝ, s * (1 / s * X) = X := fun X ↦ by
    rw [← mul_assoc, mul_one_div_cancel hs, one_mul]
  rw [eval_forcing_eq_sum s A U h₁ h₂ k β θ, e]
  simp only [tableTransportValues_eq]

/-- **The bilinear expression is additive in the transported values**, for a fixed vector of
transporting values. -/
theorem sum_mul_interactionCoeff_add (t0 t1 t2 : ℝ) (u : Fin 4 → ℝ) (y y' : Fin 10 → ℝ)
    (k : Fin 3) :
    ∑ v, u v * interactionCoeff ![t0, t1, t2] (fun w ↦ y w + y' w) k v =
      ∑ v, u v * interactionCoeff ![t0, t1, t2] y k v +
        ∑ v, u v * interactionCoeff ![t0, t1, t2] y' k v := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases k
  · change u 0 * (t0 * t1 * (t1 * (y 3 + y' 3) - t0 * (y 0 + y' 0))) +
        u 1 * (t1 * (y 6 + y' 6 - (y 1 + y' 1))) + u 2 * -(t1 * (y 2 + y' 2)) + u 3 * 0 =
      u 0 * (t0 * t1 * (t1 * y 3 - t0 * y 0)) + u 1 * (t1 * (y 6 - y 1)) + u 2 * -(t1 * y 2) +
        u 3 * 0 + (u 0 * (t0 * t1 * (t1 * y' 3 - t0 * y' 0)) + u 1 * (t1 * (y' 6 - y' 1)) +
        u 2 * -(t1 * y' 2) + u 3 * 0)
    ring
  · change u 0 * (t0 * t1 * (t1 * (y 4 + y' 4) - t0 * (y 1 + y' 1))) +
        u 1 * (t1 * (y 7 + y' 7 + (y 0 + y' 0))) + u 2 * -(t1 * t2 * (y 9 + y' 9)) + u 3 * 0 =
      u 0 * (t0 * t1 * (t1 * y 4 - t0 * y 1)) + u 1 * (t1 * (y 7 + y 0)) +
        u 2 * -(t1 * t2 * y 9) + u 3 * 0 + (u 0 * (t0 * t1 * (t1 * y' 4 - t0 * y' 1)) +
        u 1 * (t1 * (y' 7 + y' 0)) + u 2 * -(t1 * t2 * y' 9) + u 3 * 0)
    ring
  · change u 0 * (t0 * t1 * (t1 * (y 5 + y' 5) - t0 * (y 2 + y' 2))) +
        u 1 * (t1 * (y 8 + y' 8)) + u 2 * (t1 * (y 0 + y' 0)) +
        u 3 * (t1 * t2 * (y 1 + y' 1)) =
      u 0 * (t0 * t1 * (t1 * y 5 - t0 * y 2)) + u 1 * (t1 * y 8) + u 2 * (t1 * y 0) +
        u 3 * (t1 * t2 * y 1) + (u 0 * (t0 * t1 * (t1 * y' 5 - t0 * y' 2)) + u 1 * (t1 * y' 8) +
        u 2 * (t1 * y' 0) + u 3 * (t1 * t2 * y' 1))
    ring

/-- **`s` times the sum of the values of two forcing tables with the same first family** is the
bilinear expression of the transported values of the first family and of the sums of the
transported values of the two other families. -/
theorem mul_eval_forcing_add_eq {s : ℝ} (hs : s ≠ 0) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U₀ : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (U₁ : Fin 3 → TrigPoly2 Mβ' Mθ' ℝ)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (h₁' : Kβ + Mβ' + 3 ≤ Nβ)
    (h₂' : Kθ + Mθ' + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    s * ((forcing s A U₀ k : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        (forcing s A U₁ k : TrigPoly2 Nβ Nθ ℝ).eval β θ) =
      ∑ v, transportOf (tableTransportedValues A β θ) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos θ]
          (fun w ↦ tableTransportedValues U₀ β θ w + tableTransportedValues U₁ β θ w) k v +
        ∑ v, transportOf
          (fun w ↦ tableTransportedValues U₀ β θ w + tableTransportedValues U₁ β θ w) v *
          interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ]
            (tableTransportedValues A β θ) k v := by
  have a0 := mul_eval_forcing_eq (Nβ := Nβ) (Nθ := Nθ) hs A U₀ h₁ h₂ k β θ
  have a1 := mul_eval_forcing_eq (Nβ := Nβ) (Nθ := Nθ) hs A U₁ h₁' h₂' k β θ
  have l1 := sum_mul_interactionCoeff_add (Real.sin β) (Real.cos β) (Real.cos θ)
    (transportOf (tableTransportedValues A β θ)) (tableTransportedValues U₀ β θ)
    (tableTransportedValues U₁ β θ) k
  have l2 := sum_transportOf_add_mul (tableTransportedValues U₀ β θ)
    (tableTransportedValues U₁ β θ) (interactionCoeff
      ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues A β θ) k)
  rw [mul_add]
  linarith [a0, a1, l1, l2]

/-- The values of parts have the absolute value of a bound of the parts: the factors `sin θ`
do not increase it. -/
theorem abs_partVec_le {s B : ℝ} (hs : |s| ≤ 1) {b : ℕ → ℝ} (hb : ∀ v < 10, |b v| ≤ B)
    (w : Fin 10) : |partVec s b w| ≤ B := by
  have hm : ∀ v < 10, |s * b v| ≤ B := fun v hv ↦ abs_mul_le_of_abs_le_one hs (hb v hv)
  fin_cases w
  · exact hb 0 (by norm_num)
  · exact hm 1 (by norm_num)
  · exact hm 9 (by norm_num)
  · exact hb 3 (by norm_num)
  · exact hm 4 (by norm_num)
  · exact hm 5 (by norm_num)
  · exact hm 6 (by norm_num)
  · exact hb 7 (by norm_num)
  · exact hb 8 (by norm_num)
  · exact hb 9 (by norm_num)

/-- Bounds of the nine part series of a field, from a bound `b w` of each part: `X` bounds the
three parts `0, 1, 9` that enter a transport as transporting values, `B` bounds all parts, and
`S` bounds the sum of the five parts that enter one row of a transport as transported values
(rows `0`, `1`, `2`: the parts `3, 0, 6, 1, 9`, then `4, 1, 7, 0, 9`, then `5, 9, 8, 0, 1`). -/
structure PartBounds (b : ℕ → ℝ) (X B S : ℝ) : Prop where
  /-- The parts `0`, `1`, `9`. -/
  transporting : ∀ w < 10, w = 0 ∨ w = 1 ∨ w = 9 → b w ≤ X
  /-- All parts. -/
  all : ∀ w < 10, b w ≤ B
  /-- The five transported parts of the row `0`. -/
  row₀ : b 3 + b 0 + b 6 + b 1 + b 9 ≤ S
  /-- The five transported parts of the row `1`. -/
  row₁ : b 4 + b 1 + b 7 + b 0 + b 9 ≤ S
  /-- The five transported parts of the row `2`. -/
  row₂ : b 5 + b 9 + b 8 + b 0 + b 1 ≤ S

/-- The values of parts with a bound for each part: the bound of a value is the value of the
bounds, with `1` in the place of `sin θ`. -/
theorem abs_partVec_le_partVec {s : ℝ} (hs : |s| ≤ 1) {b B : ℕ → ℝ}
    (hb : ∀ v < 10, |b v| ≤ B v) (w : Fin 10) : |partVec s b w| ≤ partVec 1 B w := by
  have hm : ∀ v < 10, |s * b v| ≤ 1 * B v := fun v hv ↦ abs_mul_le_mul_of_abs_le hs (hb v hv)
  fin_cases w
  · exact hb 0 (by norm_num)
  · exact hm 1 (by norm_num)
  · exact hm 9 (by norm_num)
  · exact hb 3 (by norm_num)
  · exact hm 4 (by norm_num)
  · exact hm 5 (by norm_num)
  · exact hm 6 (by norm_num)
  · exact hb 7 (by norm_num)
  · exact hb 8 (by norm_num)
  · exact hb 9 (by norm_num)

/-- **The bilinear expression is Lipschitz**: for numbers `t₀, t₁, t₂` of absolute value at
most one, transporting values within `δx` and transported values within `δy` of each other,
a bound `X` of the second transporting values and bounds `Y w` of the first transported values
whose sums over the five values of each row are at most `Ysum`, the two expressions differ by at
most `δx Ysum + 5 X δy`. Each component is a sum of five products. -/
theorem abs_sum_mul_interactionCoeff_sub_le {t0 t1 t2 : ℝ} (h0 : |t0| ≤ 1) (h1 : |t1| ≤ 1)
    (h2 : |t2| ≤ 1) {u u' : Fin 4 → ℝ} {y y' Y : Fin 10 → ℝ} {δx δy X Ysum : ℝ}
    (hu : ∀ v, |u v - u' v| ≤ δx) (hy : ∀ w, |y w - y' w| ≤ δy) (hu' : ∀ v, |u' v| ≤ X)
    (hyb : ∀ w, |y w| ≤ Y w) (hsum₀ : Y 3 + Y 0 + Y 6 + Y 1 + Y 2 ≤ Ysum)
    (hsum₁ : Y 4 + Y 1 + Y 7 + Y 0 + Y 9 ≤ Ysum) (hsum₂ : Y 5 + Y 2 + Y 8 + Y 0 + Y 1 ≤ Ysum)
    (k : Fin 3) :
    |∑ v, u v * interactionCoeff ![t0, t1, t2] y k v -
        ∑ v, u' v * interactionCoeff ![t0, t1, t2] y' k v| ≤ δx * Ysum + 5 * (X * δy) := by
  have hδx : 0 ≤ δx := (abs_nonneg _).trans (hu 0)
  have B : ∀ (v : Fin 4) (w : Fin 10), |u v * y w - u' v * y' w| ≤ δx * Y w + X * δy :=
    fun v w ↦ abs_mul_sub_mul_le (hu v) (hy w) (hu' v) (hyb w)
  have ha : |t0 * t1 * t1| ≤ 1 := abs_mul_le_of_abs_le_one (abs_mul_le_of_abs_le_one h0 h1) h1
  have hb : |t0 * t1 * t0| ≤ 1 := abs_mul_le_of_abs_le_one (abs_mul_le_of_abs_le_one h0 h1) h0
  have hc : |t1 * t2| ≤ 1 := abs_mul_le_of_abs_le_one h1 h2
  have neg : ∀ {z E : ℝ}, |z| ≤ E → |-z| ≤ E := fun h ↦ by rwa [abs_neg]
  have s₀ := mul_le_mul_of_nonneg_left hsum₀ hδx
  have s₁ := mul_le_mul_of_nonneg_left hsum₁ hδx
  have s₂ := mul_le_mul_of_nonneg_left hsum₂ hδx
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases k
  · refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_five_le'
      (abs_mul_le_of_abs_le_one ha (B 0 3)) (neg (abs_mul_le_of_abs_le_one hb (B 0 0)))
      (abs_mul_le_of_abs_le_one h1 (B 1 6)) (neg (abs_mul_le_of_abs_le_one h1 (B 1 1)))
      (neg (abs_mul_le_of_abs_le_one h1 (B 2 2)))).trans (by linarith))
    change u 0 * (t0 * t1 * (t1 * y 3 - t0 * y 0)) + u 1 * (t1 * (y 6 - y 1)) +
        u 2 * -(t1 * y 2) + u 3 * 0 - (u' 0 * (t0 * t1 * (t1 * y' 3 - t0 * y' 0)) +
        u' 1 * (t1 * (y' 6 - y' 1)) + u' 2 * -(t1 * y' 2) + u' 3 * 0) = _
    ring
  · refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_five_le'
      (abs_mul_le_of_abs_le_one ha (B 0 4)) (neg (abs_mul_le_of_abs_le_one hb (B 0 1)))
      (abs_mul_le_of_abs_le_one h1 (B 1 7)) (abs_mul_le_of_abs_le_one h1 (B 1 0))
      (neg (abs_mul_le_of_abs_le_one hc (B 2 9)))).trans (by linarith))
    change u 0 * (t0 * t1 * (t1 * y 4 - t0 * y 1)) + u 1 * (t1 * (y 7 + y 0)) +
        u 2 * -(t1 * t2 * y 9) + u 3 * 0 - (u' 0 * (t0 * t1 * (t1 * y' 4 - t0 * y' 1)) +
        u' 1 * (t1 * (y' 7 + y' 0)) + u' 2 * -(t1 * t2 * y' 9) + u' 3 * 0) = _
    ring
  · refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_five_le'
      (abs_mul_le_of_abs_le_one ha (B 0 5)) (neg (abs_mul_le_of_abs_le_one hb (B 0 2)))
      (abs_mul_le_of_abs_le_one h1 (B 1 8)) (abs_mul_le_of_abs_le_one h1 (B 2 0))
      (abs_mul_le_of_abs_le_one hc (B 3 1))).trans (by linarith))
    change u 0 * (t0 * t1 * (t1 * y 5 - t0 * y 2)) + u 1 * (t1 * y 8) + u 2 * (t1 * y 0) +
        u 3 * (t1 * t2 * y 1) - (u' 0 * (t0 * t1 * (t1 * y' 5 - t0 * y' 2)) +
        u' 1 * (t1 * y' 8) + u' 2 * (t1 * y' 0) + u' 3 * (t1 * t2 * y' 1)) = _
    ring

/-! ### The polynomial of the program against the polynomial of the parts -/

/-- **The polynomial of the parts is the polynomial of the program** at the exact words
`sin β cos² β`, `sin² β cos β`, `cos β` and the products of the parts, when `σ = 1 - t₂²`. -/
theorem transportPart_eq_transportPoly (t0 t1 t2 σ : ℝ) (hσ : σ = 1 - t2 ^ 2) (a b : ℕ → ℝ)
    (k : Fin 3) :
    transportPart t0 t1 t2 a b k =
      transportPoly (t0 * t1 ^ 2) (t0 ^ 2 * t1) t1 σ t2 (fun v w ↦ a v * b w) k := by
  subst hσ
  fin_cases k
  · change a 0 * t0 * t1 * (t1 * b 3 - t0 * b 0) +
        (1 - t2 ^ 2) * t1 * (a 1 * (b 6 - b 1) - a 9 * b 9) =
      t0 * t1 ^ 2 * (a 0 * b 3) - t0 ^ 2 * t1 * (a 0 * b 0) +
        t1 * (1 - t2 ^ 2) * (a 1 * b 6 - a 1 * b 1 - a 9 * b 9)
    ring
  · change a 0 * t0 * t1 * (t1 * b 4 - t0 * b 1) + a 1 * t1 * (b 7 + b 0) -
        a 9 * t1 * t2 * b 9 =
      t0 * t1 ^ 2 * (a 0 * b 4) - t0 ^ 2 * t1 * (a 0 * b 1) + t1 * (a 1 * b 7 + a 1 * b 0) -
        t1 * t2 * (a 9 * b 9)
    ring
  · change a 0 * t0 * t1 * (t1 * b 5 - t0 * b 9) + a 1 * t1 * b 8 + a 9 * t1 * b 0 +
        a 9 * t1 * t2 * b 1 =
      t0 * t1 ^ 2 * (a 0 * b 5) - t0 ^ 2 * t1 * (a 0 * b 9) + t1 * (a 1 * b 8 + a 9 * b 0) +
        t1 * t2 * (a 9 * b 1)
    ring

/-- The polynomial of a transport is homogeneous: dividing the three words by `x` and the
products by `y` divides it by `x y`. -/
theorem transportPoly_div (ρa ρb c σ t : ℝ) (S : ℕ → ℕ → ℝ) (x y : ℝ) (k : Fin 3) :
    transportPoly (ρa / x) (ρb / x) (c / x) σ t (fun v w ↦ S v w / y) k =
      transportPoly ρa ρb c σ t S k / (x * y) := by
  fin_cases k
  · change ρa / x * (S 0 3 / y) - ρb / x * (S 0 0 / y) +
        c / x * σ * (S 1 6 / y - S 1 1 / y - S 9 9 / y) =
      (ρa * S 0 3 - ρb * S 0 0 + c * σ * (S 1 6 - S 1 1 - S 9 9)) / (x * y)
    ring
  · change ρa / x * (S 0 4 / y) - ρb / x * (S 0 1 / y) + c / x * (S 1 7 / y + S 1 0 / y) -
        c / x * t * (S 9 9 / y) =
      (ρa * S 0 4 - ρb * S 0 1 + c * (S 1 7 + S 1 0) - c * t * S 9 9) / (x * y)
    ring
  · change ρa / x * (S 0 5 / y) - ρb / x * (S 0 9 / y) + c / x * (S 1 8 / y + S 9 0 / y) +
        c / x * t * (S 9 1 / y) =
      (ρa * S 0 5 - ρb * S 0 9 + c * (S 1 8 + S 9 0) + c * t * S 9 1) / (x * y)
    ring

/-- **The polynomial of a transport is Lipschitz in the words and in the products**: for words
within `δw` of numbers of absolute value at most one, products within `δS` of products of
absolute value at most `M`, and `|σ|, |t| ≤ 1`, the two values differ by at most
`5 (δS (1 + δw) + M δw)`. Each row is a sum of five products of a word and a product. -/
theorem abs_transportPoly_sub_le {ρa ρb c ρa' ρb' c' σ t δw δS M : ℝ} {S S' : ℕ → ℕ → ℝ}
    (hσ : |σ| ≤ 1) (ht : |t| ≤ 1) (hρa : |ρa - ρa'| ≤ δw) (hρb : |ρb - ρb'| ≤ δw)
    (hc : |c - c'| ≤ δw) (hρa' : |ρa'| ≤ 1) (hρb' : |ρb'| ≤ 1) (hc' : |c'| ≤ 1)
    (hS : ∀ v < 10, ∀ w < 10, |S v w - S' v w| ≤ δS) (hS' : ∀ v < 10, ∀ w < 10, |S' v w| ≤ M)
    (k : Fin 3) :
    |transportPoly ρa ρb c σ t S k - transportPoly ρa' ρb' c' σ t S' k| ≤
      5 * (δS * (1 + δw) + M * δw) := by
  have B : ∀ v < 10, ∀ w < 10, ∀ ρ ρ' : ℝ, |ρ - ρ'| ≤ δw → |ρ'| ≤ 1 →
      |S v w * ρ - S' v w * ρ'| ≤ δS * (1 + δw) + M * δw := fun v hv w hw ρ ρ' h h' ↦
    abs_mul_sub_mul_le (hS v hv w hw) h (hS' v hv w hw) (abs_le_add_of_abs_sub_le h' h)
  have neg : ∀ {z E : ℝ}, |z| ≤ E → |-z| ≤ E := fun h ↦ by rwa [abs_neg]
  have n0 : (0 : ℕ) < 10 := by norm_num
  have n1 : (1 : ℕ) < 10 := by norm_num
  have n3 : (3 : ℕ) < 10 := by norm_num
  have n4 : (4 : ℕ) < 10 := by norm_num
  have n5 : (5 : ℕ) < 10 := by norm_num
  have n6 : (6 : ℕ) < 10 := by norm_num
  have n7 : (7 : ℕ) < 10 := by norm_num
  have n8 : (8 : ℕ) < 10 := by norm_num
  have n9 : (9 : ℕ) < 10 := by norm_num
  fin_cases k
  · refine (le_of_eq (congrArg abs ?_)).trans (abs_add_five_le
      (B 0 n0 3 n3 ρa ρa' hρa hρa') (neg (B 0 n0 0 n0 ρb ρb' hρb hρb'))
      (abs_mul_le_of_abs_le_one hσ (B 1 n1 6 n6 c c' hc hc'))
      (neg (abs_mul_le_of_abs_le_one hσ (B 1 n1 1 n1 c c' hc hc')))
      (neg (abs_mul_le_of_abs_le_one hσ (B 9 n9 9 n9 c c' hc hc'))))
    change ρa * S 0 3 - ρb * S 0 0 + c * σ * (S 1 6 - S 1 1 - S 9 9) -
      (ρa' * S' 0 3 - ρb' * S' 0 0 + c' * σ * (S' 1 6 - S' 1 1 - S' 9 9)) = _
    ring
  · refine (le_of_eq (congrArg abs ?_)).trans (abs_add_five_le
      (B 0 n0 4 n4 ρa ρa' hρa hρa') (neg (B 0 n0 1 n1 ρb ρb' hρb hρb'))
      (B 1 n1 7 n7 c c' hc hc') (B 1 n1 0 n0 c c' hc hc')
      (neg (abs_mul_le_of_abs_le_one ht (B 9 n9 9 n9 c c' hc hc'))))
    change ρa * S 0 4 - ρb * S 0 1 + c * (S 1 7 + S 1 0) - c * t * S 9 9 -
      (ρa' * S' 0 4 - ρb' * S' 0 1 + c' * (S' 1 7 + S' 1 0) - c' * t * S' 9 9) = _
    ring
  · refine (le_of_eq (congrArg abs ?_)).trans (abs_add_five_le
      (B 0 n0 5 n5 ρa ρa' hρa hρa') (neg (B 0 n0 9 n9 ρb ρb' hρb hρb'))
      (B 1 n1 8 n8 c c' hc hc') (B 9 n9 0 n0 c c' hc hc')
      (abs_mul_le_of_abs_le_one ht (B 9 n9 1 n1 c c' hc hc')))
    change ρa * S 0 5 - ρb * S 0 9 + c * (S 1 8 + S 9 0) + c * t * S 9 1 -
      (ρa' * S' 0 5 - ρb' * S' 0 9 + c' * (S' 1 8 + S' 9 0) + c' * t * S' 9 1) = _
    ring

/-! ### One transport -/

/-- **One transport against the polynomial of the program.** Let the ten transported values
`x` of the transporting and `y` of the transported field be within `δx`, `δy` of the values of
parts `a`, `b` with bounds `bX w`, `bY w` of each part (`PartBounds`: `X` for the transporting
parts `0, 1, 9` of `a`, `Xmax`, `Ymax` for all parts, `SY` for the sums of the five transported
parts of a row of `b`); let the words `ρa`, `ρb`, `c` be within `δw` of `t₀ t₁²`, `t₀² t₁`, `t₁`
and the numbers `S v w` within `δS` of the products `a v · b w`. Then the component `k` of the
bilinear expression of `x` and `y` is within
`δx (SY + 5 δy) + 5 X δy + 5 (δS (1 + δw) + Xmax Ymax δw)` of `(1, sin θ, sin θ)ₖ` times the
polynomial of the program. -/
theorem abs_transport_sub_le {t0 t1 θ : ℝ} (h0 : |t0| ≤ 1) (h1 : |t1| ≤ 1)
    {x y : Fin 10 → ℝ} {a b bX bY : ℕ → ℝ} {δx δy X Xmax SX Y Ymax SY δw δS : ℝ}
    (hx : ∀ v, |x v - partVec (Real.sin θ) a v| ≤ δx)
    (hy : ∀ v, |y v - partVec (Real.sin θ) b v| ≤ δy) (ha : ∀ w < 10, |a w| ≤ bX w)
    (hbX : PartBounds bX X Xmax SX) (hb : ∀ w < 10, |b w| ≤ bY w)
    (hbY : PartBounds bY Y Ymax SY) {ρa ρb c : ℝ} (hρa : |ρa - t0 * t1 ^ 2| ≤ δw)
    (hρb : |ρb - t0 ^ 2 * t1| ≤ δw) (hc : |c - t1| ≤ δw) {S : ℕ → ℕ → ℝ}
    (hS : ∀ v < 10, ∀ w < 10, |S v w - a v * b w| ≤ δS) (k : Fin 3) :
    |∑ v, transportOf x v * interactionCoeff ![t0, t1, Real.cos θ] y k v -
        ![1, Real.sin θ, Real.sin θ] k *
          transportPoly ρa ρb c (Real.sin θ ^ 2) (Real.cos θ) S k| ≤
      δx * (SY + 5 * δy) + 5 * (X * δy) + 5 * (δS * (1 + δw) + Xmax * Ymax * δw) := by
  have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  -- the transporting values of the parts `0`, `1`, `9`
  have a0 : |a 0| ≤ X :=
    (ha 0 (by norm_num)).trans (hbX.transporting 0 (by norm_num) (Or.inl rfl))
  have a1 : |a 1| ≤ X :=
    (ha 1 (by norm_num)).trans (hbX.transporting 1 (by norm_num) (Or.inr (Or.inl rfl)))
  have a9 : |a 9| ≤ X :=
    (ha 9 (by norm_num)).trans (hbX.transporting 9 (by norm_num) (Or.inr (Or.inr rfl)))
  have hu' : ∀ v : Fin 4, |transportOf (partVec (Real.sin θ) a) v| ≤ X := by
    intro v
    fin_cases v
    · exact a0
    · exact abs_mul_le_of_abs_le_one hs a1
    · exact abs_mul_le_of_abs_le_one hs a9
    · exact a9
  -- the sums of the bounds of the five transported values of a row
  have hsum₀ : partVec 1 bY 3 + δy + (partVec 1 bY 0 + δy) + (partVec 1 bY 6 + δy) +
      (partVec 1 bY 1 + δy) + (partVec 1 bY 2 + δy) ≤ SY + 5 * δy := by
    change bY 3 + δy + (bY 0 + δy) + (1 * bY 6 + δy) + (1 * bY 1 + δy) + (1 * bY 9 + δy) ≤
      SY + 5 * δy
    linarith [hbY.row₀]
  have hsum₁ : partVec 1 bY 4 + δy + (partVec 1 bY 1 + δy) + (partVec 1 bY 7 + δy) +
      (partVec 1 bY 0 + δy) + (partVec 1 bY 9 + δy) ≤ SY + 5 * δy := by
    change 1 * bY 4 + δy + (1 * bY 1 + δy) + (bY 7 + δy) + (bY 0 + δy) + (bY 9 + δy) ≤
      SY + 5 * δy
    linarith [hbY.row₁]
  have hsum₂ : partVec 1 bY 5 + δy + (partVec 1 bY 2 + δy) + (partVec 1 bY 8 + δy) +
      (partVec 1 bY 0 + δy) + (partVec 1 bY 1 + δy) ≤ SY + 5 * δy := by
    change 1 * bY 5 + δy + (1 * bY 9 + δy) + (bY 8 + δy) + (bY 0 + δy) + (1 * bY 1 + δy) ≤
      SY + 5 * δy
    linarith [hbY.row₂]
  -- the values of the parts give the polynomial of the parts
  have hpv : ∑ v, transportOf (partVec (Real.sin θ) a) v *
      interactionCoeff ![t0, t1, Real.cos θ] (partVec (Real.sin θ) b) k v =
      ![1, Real.sin θ, Real.sin θ] k * transportPoly (t0 * t1 ^ 2) (t0 ^ 2 * t1) t1
        (Real.sin θ ^ 2) (Real.cos θ) (fun v w ↦ a v * b w) k := by
    rw [← transportPart_eq_transportPoly t0 t1 (Real.cos θ) (Real.sin θ ^ 2) (Real.sin_sq θ) a b
      k, ← sum_mul_interactionCoeff_partVec t0 t1 (Real.cos θ) (Real.sin θ) (Real.sin_sq θ) a b k]
    exact sum_congr rfl fun v _ ↦ by rw [transportOf_partVec]
  -- the true values against the values of the parts
  have hA := abs_sum_mul_interactionCoeff_sub_le h0 h1 hcos (u := transportOf x)
    (u' := transportOf (partVec (Real.sin θ) a)) (y := y) (y' := partVec (Real.sin θ) b)
    (Y := fun w ↦ partVec 1 bY w + δy) (fun v ↦ hx (![0, 1, 2, 9] v)) hy hu'
    (fun w ↦ abs_le_add_of_abs_sub_le (abs_partVec_le_partVec hs hb w) (hy w)) hsum₀ hsum₁ hsum₂ k
  rw [hpv] at hA
  -- the polynomial of the program against the polynomial of the parts
  have hB := abs_transportPoly_sub_le (σ := Real.sin θ ^ 2) (t := Real.cos θ) (abs_sq_le_one hs)
    hcos hρa hρb hc (abs_mul_le_of_abs_le_one h0 (abs_sq_le_one h1))
    (by rw [mul_comm]; exact abs_mul_le_of_abs_le_one h1 (abs_sq_le_one h0)) h1
    (S' := fun v w ↦ a v * b w) hS
    (fun v hv w hw ↦ abs_mul_le_mul_of_abs_le ((ha v hv).trans (hbX.all v hv))
      ((hb w hw).trans (hbY.all w hw))) k
  have hε := abs_mul_le_of_abs_le_one (abs_frameFactor_le_one θ k) hB
  calc |∑ v, transportOf x v * interactionCoeff ![t0, t1, Real.cos θ] y k v -
        ![1, Real.sin θ, Real.sin θ] k *
          transportPoly ρa ρb c (Real.sin θ ^ 2) (Real.cos θ) S k|
      = |(∑ v, transportOf x v * interactionCoeff ![t0, t1, Real.cos θ] y k v -
          ![1, Real.sin θ, Real.sin θ] k * transportPoly (t0 * t1 ^ 2) (t0 ^ 2 * t1) t1
            (Real.sin θ ^ 2) (Real.cos θ) (fun v w ↦ a v * b w) k) +
        -(![1, Real.sin θ, Real.sin θ] k *
          (transportPoly ρa ρb c (Real.sin θ ^ 2) (Real.cos θ) S k -
            transportPoly (t0 * t1 ^ 2) (t0 ^ 2 * t1) t1 (Real.sin θ ^ 2) (Real.cos θ)
              (fun v w ↦ a v * b w) k))| := by
        congr 1
        ring
    _ ≤ δx * (SY + 5 * δy) + 5 * (X * δy) + 5 * (δS * (1 + δw) + Xmax * Ymax * δw) :=
        (abs_add_le _ _).trans (add_le_add hA (by rw [abs_neg]; exact hε))

/-! ### The last rounding -/

/-- The cosine series of the sum of two integer rows is the sum of the series. -/
theorem laurentCos_intCast_add (T : ℕ) (x y : ℕ → ℤ) (θ : ℝ) :
    laurentCos T (fun q ↦ ((x q + y q : ℤ) : ℝ)) θ =
      laurentCos T (fun q ↦ (x q : ℝ)) θ + laurentCos T (fun q ↦ (y q : ℝ)) θ := by
  have e : (fun q ↦ ((x q + y q : ℤ) : ℝ)) = fun q ↦ 1 * (x q : ℝ) + 1 * (y q : ℝ) +
      0 * (0 : ℝ) := by
    funext q
    push_cast
    ring
  rw [e, laurentCos_lin₃]
  ring

/-- **The series of a forcing row of the program**: within half a unit for each of the
`4T + 5` slots of the sum of the two transport polynomials, in the integer words and the series
of the rounded products, over `2^s₂`. For all integer parts, all shifts `s₁, s₂ ≥ 1` and every
`θ`. -/
theorem abs_laurentCos_forcingVal_sub_le {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (T : ℕ)
    (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) (θ : ℝ) (k : Fin 3) :
    |laurentCos (2 * T + 2)
          (fun q ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q : ℝ)) θ -
        (4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
            (fun v w ↦ prodCos T s₁ (φ v) (e w) θ) k +
          4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
            (fun v w ↦ prodCos T s₁ (e v) (φ w) θ) k) / 2 ^ s₂| ≤
      ((2 * (2 * T + 2) + 1 : ℕ) : ℝ) * (1 / 2) := by
  rw [← laurentCos_transportVal hs₁ T ρa ρb cb φ e θ k,
    ← laurentCos_transportVal hs₁ T ρa ρb cb e φ θ k, ← laurentCos_intCast_add,
    ← laurentCos_div]
  exact abs_laurentCos_sub_le_of_entries (2 * T + 2)
    (φ := fun q ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q : ℝ))
    (ψ := fun q ↦ ((transportVal (2 * T + 1) s₁ ρa ρb cb φ e k q +
      transportVal (2 * T + 1) s₁ ρa ρb cb e φ k q : ℤ) : ℝ) / 2 ^ s₂) (ε := 1 / 2)
    (fun q _ ↦ Ball.abs_zShift_sub_le s₂ hs₂ _) θ

/-! ### The value of the forcing table against the row of the program -/

/-- The error of the value of a forcing table against the forcing row of the program, on the
window `T`, with the grid `2^g₁` of the rounded products and `2^gx` of the forcing rows, the
error `δw` of the three words, the errors `δA`, `δU` of the transported values of the two fields
against their parts and the bounds of the part series of the two fields (`PartBounds`): `XΦ`,
`XE` for the parts `0, 1, 9`, `BΦ`, `BE` for all parts, `SΦ`, `SE` for the sums of the five
transported parts of a row. -/
def rowValueError (T g₁ gx : ℕ) (δw δA δU XΦ BΦ SΦ XE BE SE : ℝ) : ℝ :=
  δA * (SE + 5 * δU) + 5 * (XΦ * δU) +
    5 * (((2 * (2 * T) + 1 : ℕ) : ℝ) * (1 / 2) / 2 ^ g₁ * (1 + δw) + BΦ * BE * δw) +
    (δU * (SΦ + 5 * δA) + 5 * (XE * δA) +
      5 * (((2 * (2 * T) + 1 : ℕ) : ℝ) * (1 / 2) / 2 ^ g₁ * (1 + δw) + BE * BΦ * δw)) +
    ((2 * (2 * T + 2) + 1 : ℕ) : ℝ) * (1 / 2) / 2 ^ gx / 4

/-- **The value of the forcing table against the forcing row of the program.** Let `x`, `y` be
the ten transported values of an even and an odd field at `(β, θ)`, within `δA`, `δU` of the
values of the parts `φ`, `e` on the grid `2^p` (symmetric rows of `2T + 1` slots, the series of
the part `w` bounded by `bΦ w`, `bE w`, with `PartBounds`), and let the words `ρa`, `ρb`, `cb`
on the grid `2⁻⁶²` be within `δw` of `sin β cos² β`, `sin² β cos β`, `cos β`. Then the bilinear
expression of `x` and `y`, which is `s` times the value of the forcing table, is within
`rowValueError` of `(1, sin θ, sin θ)ₖ / 4` times the cosine series of the forcing row
`forcingVal` on the grid `2^gx`, `gx = 2p + 62 - s₁ - s₂`. -/
theorem abs_forcingValue_sub_le {s₁ s₂ g₁ gx p T : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hg₁ : g₁ + s₁ = 2 * p) (hgx : gx + s₂ = 62 + g₁) {φ e : ℕ → ℕ → ℤ}
    (hφ : ∀ v < 10, ∀ i < 2 * T + 1, φ v (2 * T - i) = φ v i)
    (he : ∀ v < 10, ∀ i < 2 * T + 1, e v (2 * T - i) = e v i) {ρa ρb cb : ℤ} {β θ δw : ℝ}
    (hρa : |(ρa : ℝ) / 2 ^ 62 - Real.sin β * Real.cos β ^ 2| ≤ δw)
    (hρb : |(ρb : ℝ) / 2 ^ 62 - Real.sin β ^ 2 * Real.cos β| ≤ δw)
    (hcb : |(cb : ℝ) / 2 ^ 62 - Real.cos β| ≤ δw) {x y : Fin 10 → ℝ} {bΦ bE : ℕ → ℝ}
    {δA δU XΦ BΦ SΦ XE BE SE : ℝ}
    (hx : ∀ v, |x v - partVec (Real.sin θ)
      (fun w ↦ laurentCos T (fun i ↦ (φ w i : ℝ) / 2 ^ p) θ) v| ≤ δA)
    (hy : ∀ v, |y v - partVec (Real.sin θ)
      (fun w ↦ laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) θ) v| ≤ δU)
    (hBΦ : ∀ w < 10, |laurentCos T (fun i ↦ (φ w i : ℝ) / 2 ^ p) θ| ≤ bΦ w)
    (hbΦ : PartBounds bΦ XΦ BΦ SΦ)
    (hBE : ∀ w < 10, |laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) θ| ≤ bE w)
    (hbE : PartBounds bE XE BE SE) (k : Fin 3) :
    |(∑ v, transportOf x v *
          interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] y k v +
        ∑ v, transportOf y v *
          interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] x k v) -
      ![1, Real.sin θ, Real.sin θ] k / 4 * laurentCos (2 * T + 2)
        (fun i ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k i : ℝ) / 2 ^ gx) θ| ≤
      rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE := by
  have e2 : (2 : ℝ) ^ p * 2 ^ p = 2 ^ s₁ * 2 ^ g₁ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e3 : (2 : ℝ) ^ 62 * 2 ^ g₁ = 2 ^ s₂ * 2 ^ gx := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  -- the series of the rounded products against the products of the part series
  have hprod : ∀ a b : ℕ → ℕ → ℤ, (∀ v < 10, ∀ i < 2 * T + 1, b v (2 * T - i) = b v i) →
      ∀ v < 10, ∀ w < 10, |prodCos T s₁ (a v) (b w) θ / 2 ^ g₁ -
        laurentCos T (fun i ↦ (a v i : ℝ) / 2 ^ p) θ *
          laurentCos T (fun i ↦ (b w i : ℝ) / 2 ^ p) θ| ≤
      ((2 * (2 * T) + 1 : ℕ) : ℝ) * (1 / 2) / 2 ^ g₁ := by
    intro a b hb v _ w hw
    have h := abs_prodCos_sub_le hs₁ T (a v) (hb w hw) θ
    have e : prodCos T s₁ (a v) (b w) θ / 2 ^ g₁ -
        laurentCos T (fun i ↦ (a v i : ℝ)) θ / 2 ^ p *
          (laurentCos T (fun i ↦ (b w i : ℝ)) θ / 2 ^ p) =
        (prodCos T s₁ (a v) (b w) θ - laurentCos T (fun i ↦ (a v i : ℝ)) θ *
          laurentCos T (fun i ↦ (b w i : ℝ)) θ / 2 ^ s₁) / 2 ^ g₁ := by
      rw [div_mul_div_comm, e2, sub_div, div_div]
    rw [laurentCos_div, laurentCos_div, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ g₁)]
    exact div_le_div_of_nonneg_right h (by positivity)
  -- the two transports
  have hA := abs_transport_sub_le (Real.abs_sin_le_one β) (Real.abs_cos_le_one β) hx hy hBΦ hbΦ
    hBE hbE hρa hρb hcb (S := fun v w ↦ prodCos T s₁ (φ v) (e w) θ / 2 ^ g₁) (hprod φ e he) k
  have hB := abs_transport_sub_le (Real.abs_sin_le_one β) (Real.abs_cos_le_one β) hy hx hBE hbE
    hBΦ hbΦ hρa hρb hcb (S := fun v w ↦ prodCos T s₁ (e v) (φ w) θ / 2 ^ g₁) (hprod e φ hφ) k
  have dA : transportPoly ((ρa : ℝ) / 2 ^ 62) (ρb / 2 ^ 62) (cb / 2 ^ 62) (Real.sin θ ^ 2)
      (Real.cos θ) (fun v w ↦ prodCos T s₁ (φ v) (e w) θ / 2 ^ g₁) k =
      transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
        (fun v w ↦ prodCos T s₁ (φ v) (e w) θ) k / (2 ^ 62 * 2 ^ g₁) :=
    transportPoly_div _ _ _ _ _ _ _ _ k
  have dB : transportPoly ((ρa : ℝ) / 2 ^ 62) (ρb / 2 ^ 62) (cb / 2 ^ 62) (Real.sin θ ^ 2)
      (Real.cos θ) (fun v w ↦ prodCos T s₁ (e v) (φ w) θ / 2 ^ g₁) k =
      transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
        (fun v w ↦ prodCos T s₁ (e v) (φ w) θ) k / (2 ^ 62 * 2 ^ g₁) :=
    transportPoly_div _ _ _ _ _ _ _ _ k
  rw [dA, e3] at hA
  rw [dB, e3] at hB
  -- the last rounding
  have hR := abs_laurentCos_forcingVal_sub_le hs₁ hs₂ T ρa ρb cb φ e θ k
  have hR' : |(laurentCos (2 * T + 2)
        (fun q ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q : ℝ)) θ -
      (4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
          (fun v w ↦ prodCos T s₁ (φ v) (e w) θ) k +
        4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
          (fun v w ↦ prodCos T s₁ (e v) (φ w) θ) k) / 2 ^ s₂) / 2 ^ gx / 4| ≤
      ((2 * (2 * T + 2) + 1 : ℕ) : ℝ) * (1 / 2) / 2 ^ gx / 4 := by
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ gx),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hR (by positivity))
      (by norm_num)
  have hε := abs_mul_le_of_abs_le_one (abs_frameFactor_le_one θ k) hR'
  rw [laurentCos_div]
  calc |(∑ v, transportOf x v *
          interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] y k v +
        ∑ v, transportOf y v *
          interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] x k v) -
      ![1, Real.sin θ, Real.sin θ] k / 4 * (laurentCos (2 * T + 2)
        (fun i ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k i : ℝ)) θ / 2 ^ gx)|
      = |(∑ v, transportOf x v *
            interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] y k v -
          ![1, Real.sin θ, Real.sin θ] k *
            (transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
              (fun v w ↦ prodCos T s₁ (φ v) (e w) θ) k / (2 ^ s₂ * 2 ^ gx))) +
        (∑ v, transportOf y v *
            interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] x k v -
          ![1, Real.sin θ, Real.sin θ] k *
            (transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
              (fun v w ↦ prodCos T s₁ (e v) (φ w) θ) k / (2 ^ s₂ * 2 ^ gx))) +
        -(![1, Real.sin θ, Real.sin θ] k * ((laurentCos (2 * T + 2)
            (fun q ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q : ℝ)) θ -
          (4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
              (fun v w ↦ prodCos T s₁ (φ v) (e w) θ) k +
            4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
              (fun v w ↦ prodCos T s₁ (e v) (φ w) θ) k) / 2 ^ s₂) / 2 ^ gx / 4))| := by
        congr 1
        ring
    _ ≤ rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE := by
        unfold rowValueError
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB))
          (by rw [abs_neg]; exact hε))

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
