/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Quotient

/-!
# A trigonometric table on a line: derivatives and quotients

## Motivation

A table in two angles is often known on a line only: for a fixed `θ` it is `F(β) c`, with `F` a
function that has a derivative, or its product with a function `w(β)` is known. What are the
values of its derivative tables on the line, and what is the table where `w` vanishes?

## The idea

The value of the derivative table `p.dβ` is the derivative of the value of `p` in `β`
(`TrigPoly2.hasDerivAt_eval_β`), and a derivative is unique. So the derivative of the table is
the derivative of the product on the line. The value of a table is continuous in `β`. So an
identity that holds after a multiplication by `w` holds everywhere, if `w` is not zero on a
dense set.

## Main results

All for real tables of every degree (scope: all).

* `TrigPoly2.eval_dβ_eq_of_eval_eq_mul`, `eval_dθ_eq_of_eval_eq_mul`: the derivative of a table
  that is a product on a line.
* `TrigPoly2.eval_dβ_eq_zero_of_const`, `eval_dβ_zero_table`, `eval_dθ_zero_table`: zero
  derivatives.
* `TrigPoly2.eval_eq_of_mul_eq_mul`: a table from its product with a function that is not zero
  on a dense set.

## Relations

Uses PDEAtlas's `TrigPoly2.hasDerivAt_eval_β`, `hasDerivAt_eval_θ`, `continuous_eval_β` and
`eval_zero`. The module belongs next to
`PDE/Analysis/SpecialFunctions/Trigonometric/TrigPoly2Quotient.lean`, whose
`dense_sin_ne_zero` and `dense_cos_ne_zero` give the dense sets for the quotients by the sine
and the cosine. BlowupZoo's level 8 has `CompactifiedTrig.eval_dθ_eq_zero_of_const`, the twin
in `θ` of `eval_dβ_eq_zero_of_const`, and `FiniteRank.OddCoefficients.eval_dβ_of_eq_sum`, the
form for a sum of products known at all points.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ}

/-- **The `β` derivative of a table that is a product on a line.** If a real table has the
value `F(b) c` at every `(b, θ)` of the line of a fixed `θ`, and `F` has the derivative `F'` at
`β`, then its `β` derivative has the value `F' c` at `(β, θ)`. Both are derivatives of one
function. -/
theorem eval_dβ_eq_of_eval_eq_mul {p : TrigPoly2 Mβ Mθ ℝ} {F : ℝ → ℝ} {F' c β θ : ℝ}
    (h : ∀ b, p.eval b θ = F b * c) (hF : HasDerivAt F F' β) : p.dβ.eval β θ = F' * c := by
  have hd := hasDerivAt_eval_β p β θ
  rw [show (fun t ↦ p.eval t θ) = fun t ↦ F t * c from funext h] at hd
  exact hd.unique (hF.mul_const c)

/-- **The `θ` derivative of a table that is a product on a line.** If a real table has the
value `c G(t)` at every `(β, t)` of the line of a fixed `β`, and `G` has the derivative `G'` at
`θ`, then its `θ` derivative has the value `c G'` at `(β, θ)`. -/
theorem eval_dθ_eq_of_eval_eq_mul {p : TrigPoly2 Mβ Mθ ℝ} {G : ℝ → ℝ} {G' c β θ : ℝ}
    (h : ∀ t, p.eval β t = c * G t) (hG : HasDerivAt G G' θ) : p.dθ.eval β θ = c * G' := by
  have hd := hasDerivAt_eval_θ p β θ
  rw [show p.eval β = fun t ↦ c * G t from funext h] at hd
  exact hd.unique (hG.const_mul c)

/-- A real table that is constant in `β` on the line of a fixed `θ` has `β` derivative zero
there. -/
theorem eval_dβ_eq_zero_of_const {p : TrigPoly2 Mβ Mθ ℝ} {θ c : ℝ} (h : ∀ b, p.eval b θ = c)
    (β : ℝ) : p.dβ.eval β θ = 0 := by
  have hd := hasDerivAt_eval_β p β θ
  rw [show (fun t ↦ p.eval t θ) = fun _ ↦ c from funext h] at hd
  exact hd.unique (hasDerivAt_const β c)

/-- The `β` derivative of the zero table has the value zero. -/
theorem eval_dβ_zero_table (β θ : ℝ) : (0 : TrigPoly2 Mβ Mθ ℝ).dβ.eval β θ = 0 :=
  eval_dβ_eq_zero_of_const (fun b ↦ eval_zero b θ) β

/-- The `θ` derivative of the zero table has the value zero. -/
theorem eval_dθ_zero_table (β θ : ℝ) : (0 : TrigPoly2 Mβ Mθ ℝ).dθ.eval β θ = 0 := by
  have hd := hasDerivAt_eval_θ (0 : TrigPoly2 Mβ Mθ ℝ) β θ
  rw [show (0 : TrigPoly2 Mβ Mθ ℝ).eval β = fun _ ↦ (0 : ℝ) from
    funext fun t ↦ eval_zero β t] at hd
  exact hd.unique (hasDerivAt_const θ (0 : ℝ))

/-- **A table from its product with a function of `β`.** Let `w` be a function that is not
zero on a dense set and `F` a continuous function. If a real table `q` has
`q(b, θ) w(b) = F(b) w(b)` for every `b`, on the line of a fixed `θ`, then `q(β, θ) = F(β)`
for every `β`, also where `w` vanishes: both sides are continuous in `β`. -/
theorem eval_eq_of_mul_eq_mul {q : TrigPoly2 Mβ Mθ ℝ} {w F : ℝ → ℝ}
    (hw : Dense {x : ℝ | w x ≠ 0}) (hF : Continuous F) {θ : ℝ}
    (h : ∀ b, q.eval b θ * w b = F b * w b) (β : ℝ) : q.eval β θ = F β :=
  congrFun (Continuous.ext_on hw (q.continuous_eval_β θ) hF
    fun b (hb : w b ≠ 0) ↦ mul_right_cancel₀ hb (h b)) β

end PDE.Analysis.TrigPoly2
