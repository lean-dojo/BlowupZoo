/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Cells

/-!
# Reflections and the domain that carries the supremum

## Motivation

A bound of a trigonometric sum from its samples needs the supremum over the whole line. On
which interval do the samples have to lie?

## The idea

A function that is even or odd about `0` and even or odd about `π / 2` has an absolute value
that is invariant under `x ↦ -x` and under `x ↦ π - x`. These two reflections generate the
translation by `π`, so every real number is carried into `[0, π / 2]` without changing the
absolute value. A quarter period therefore carries every value of `|f|`.

If only the reflection about `0` is known, together with the period `2 π`, the same argument
gives the half period `[0, π]`. With no reflection at all a full period is needed. The sign of
each reflection does not matter, only that the absolute value is invariant.

## Main results

* `exists_mem_Icc_quarter_eq` (all functions invariant under both reflections): every value is
  taken on `[0, π / 2]`.
* `exists_mem_Icc_quarter_abs_eq` (all `f` with `f (-x) = ε₀ f x`, `f (π - x) = ε₁ f x`,
  `|ε₀| = |ε₁| = 1`): every value of `|f|` is taken on `[0, π / 2]`.
  `exists_mem_Icc_quarter_abs_eq_of_parity` is the same for the predicates `IsEvenAt`,
  `IsOddAt`.
* `exists_mem_Icc_half_eq`, `exists_mem_Icc_half_abs_eq` (invariance under `x ↦ -x` and period
  `2 π`): every value is taken on `[0, π]`.
* `exists_quadrant_abs_eq` (two variables): every value of `|f|` is taken on `[0, π / 2]²`.
  `TrigPoly2.exists_quadrant_abs_eval_eq` is the case of a table with the parities
  `ParityAtβ`, `ParityAtθ` at `0` and `π / 2`.

## Relations

The reduction of a real number to the quarter period is `TrigPoly2.exists_quadrant_real`, which
`TrigPoly2.exists_quadrant_quadForm` uses for quadratic forms of tables. The statements here are
its consequences for one function. The predicates are `IsEvenAt`, `IsOddAt` and
`TrigPoly2.ParityAtβ`, `TrigPoly2.ParityAtθ`. A derivative of a function with a parity has the
opposite parity (`IsEvenAt.hasDerivAt`, `IsOddAt.hasDerivAt`), so the same reductions hold for
every derivative.

These are the domain rules of the code of Hou, Wang and Yang for arXiv:2509.25116v3
(`docs/technical_notes/symmetry_and_domains.md`, "Which reduction is justified?", commit
`1e20aa4`). The module `FrequencyClosure` takes their conclusions as its hypothesis on the
sampled cells. A full period needs no lemma here: it is `Function.Periodic.exists_mem_Ico₀`.

## What stays open

A sum of a term that is even and a term that is odd about `π / 2` has no reflection there, and
its supremum over a quarter period can be smaller than over the line. The note of the authors
gives `cos² β - cos β`, with maximum `1 / 4` on `[0, π / 2]` and value `2` at `π`. No statement
here covers such sums beyond the half period and the full period.
-/

@[expose] public section

namespace PDE.Analysis

open Set

/-! ### One variable -/

/-- **The quarter period carries every value.** If `g (-x) = g x` and `g (π - x) = g x` for all
`x`, then every value of `g` is taken on `[0, π / 2]`.

The two reflections give the period `2 π`, and `TrigPoly2.exists_quadrant_real` writes every
real number as a point of `[0, π / 2]` moved by reflections and periods. -/
theorem exists_mem_Icc_quarter_eq {α : Type*} {g : ℝ → α} (h0 : ∀ x, g (-x) = g x)
    (hπ : ∀ x, g (Real.pi - x) = g x) (x : ℝ) : ∃ y ∈ Icc 0 (Real.pi / 2), g x = g y := by
  have hper : Function.Periodic g (2 * Real.pi) := fun y ↦ by
    rw [show y + 2 * Real.pi = Real.pi - -(y + Real.pi) by ring, hπ, h0,
      show y + Real.pi = Real.pi - -y by ring, hπ, h0]
  obtain ⟨y, hy, q, hq⟩ := TrigPoly2.exists_quadrant_real x
  refine ⟨y, hy, ?_⟩
  rcases hq with h | h | h | h
  · rw [h, hper.int_mul q y]
  · rw [h, hper.int_mul q (-y), h0]
  · rw [h, hper.int_mul q (Real.pi - y), hπ]
  · rw [h, hper.int_mul q (Real.pi + y), show Real.pi + y = Real.pi - -y by ring, hπ, h0]

/-- **A function with a sign at each reflection.** If `f (-x) = ε₀ f x` and
`f (π - x) = ε₁ f x` with `|ε₀| = |ε₁| = 1`, then every value of `|f|` is taken on
`[0, π / 2]`. So the supremum of `|f|` over the quarter period is its supremum over the line,
for each of the four parity codes of the code of Hou, Wang and Yang. -/
theorem exists_mem_Icc_quarter_abs_eq {f : ℝ → ℝ} {ε₀ ε₁ : ℝ} (hε₀ : |ε₀| = 1) (hε₁ : |ε₁| = 1)
    (h0 : ∀ x, f (-x) = ε₀ * f x) (hπ : ∀ x, f (Real.pi - x) = ε₁ * f x) (x : ℝ) :
    ∃ y ∈ Icc 0 (Real.pi / 2), |f x| = |f y| := by
  refine exists_mem_Icc_quarter_eq (g := fun t ↦ |f t|) (fun t ↦ ?_) (fun t ↦ ?_) x
  · show |f (-t)| = |f t|
    rw [h0, abs_mul, hε₀, one_mul]
  · show |f (Real.pi - t)| = |f t|
    rw [hπ, abs_mul, hε₁, one_mul]

/-- A function that is even or odd about `0` and even or odd about `π / 2` takes every value of
its absolute value on `[0, π / 2]`. -/
theorem exists_mem_Icc_quarter_abs_eq_of_parity {f : ℝ → ℝ}
    (h0 : IsEvenAt 0 f ∨ IsOddAt 0 f)
    (hπ : IsEvenAt (Real.pi / 2) f ∨ IsOddAt (Real.pi / 2) f) (x : ℝ) :
    ∃ y ∈ Icc 0 (Real.pi / 2), |f x| = |f y| := by
  refine exists_mem_Icc_quarter_eq (g := fun t ↦ |f t|) (fun t ↦ ?_) (fun t ↦ ?_) x
  · show |f (-t)| = |f t|
    rcases h0 with h | h
    · rw [h.apply_neg]
    · rw [h.apply_neg, abs_neg]
  · show |f (Real.pi - t)| = |f t|
    rcases hπ with h | h
    · rw [h.apply_pi_sub]
    · rw [h.apply_pi_sub, abs_neg]

/-- **The half period carries every value.** If `g (-x) = g x` for all `x` and `g` has the
period `2 π`, then every value of `g` is taken on `[0, π]`. This is the rule for a function with
a parity about `0` only. -/
theorem exists_mem_Icc_half_eq {α : Type*} {g : ℝ → α} (h0 : ∀ x, g (-x) = g x)
    (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) : ∃ y ∈ Icc 0 Real.pi, g x = g y := by
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico Real.two_pi_pos x (-Real.pi)
  rcases le_or_gt 0 y with h | h
  · exact ⟨y, ⟨h, by linarith [hy.2]⟩, hxy⟩
  · exact ⟨-y, ⟨by linarith, by linarith [hy.1]⟩, by rw [h0]; exact hxy⟩

/-- If `f (-x) = ε₀ f x` with `|ε₀| = 1` and `f` has the period `2 π`, then every value of `|f|`
is taken on `[0, π]`. -/
theorem exists_mem_Icc_half_abs_eq {f : ℝ → ℝ} {ε₀ : ℝ} (hε₀ : |ε₀| = 1)
    (h0 : ∀ x, f (-x) = ε₀ * f x) (hper : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    ∃ y ∈ Icc 0 Real.pi, |f x| = |f y| := by
  refine exists_mem_Icc_half_eq (g := fun t ↦ |f t|) (fun t ↦ ?_) (fun t ↦ ?_) x
  · show |f (-t)| = |f t|
    rw [h0, abs_mul, hε₀, one_mul]
  · change |f (t + 2 * Real.pi)| = |f t|
    rw [hper t]

/-! ### Two variables -/

/-- **The quadrant carries every value.** If `|f|` is invariant under the reflections
`β ↦ -β`, `β ↦ π - β`, `θ ↦ -θ` and `θ ↦ π - θ`, then every value of `|f|` on the plane is
taken on `[0, π / 2]²`. -/
theorem exists_quadrant_abs_eq {f : ℝ → ℝ → ℝ}
    (hβ0 : ∀ β θ, |f (-β) θ| = |f β θ|) (hβπ : ∀ β θ, |f (Real.pi - β) θ| = |f β θ|)
    (hθ0 : ∀ β θ, |f β (-θ)| = |f β θ|) (hθπ : ∀ β θ, |f β (Real.pi - θ)| = |f β θ|)
    (β θ : ℝ) : ∃ β' ∈ Icc 0 (Real.pi / 2), ∃ θ' ∈ Icc 0 (Real.pi / 2),
      |f β θ| = |f β' θ'| := by
  obtain ⟨β', hβ', h₁⟩ := exists_mem_Icc_quarter_eq (g := fun b ↦ |f b θ|)
    (fun b ↦ hβ0 b θ) (fun b ↦ hβπ b θ) β
  obtain ⟨θ', hθ', h₂⟩ := exists_mem_Icc_quarter_eq (g := fun t ↦ |f β' t|)
    (fun t ↦ hθ0 β' t) (fun t ↦ hθπ β' t) θ
  exact ⟨β', hβ', θ', hθ', h₁.trans h₂⟩

namespace TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- The absolute value of a sign `cond e 1 (-1)` is `1`. -/
theorem abs_cond_one_neg_one (e : Bool) : |(cond e 1 (-1) : ℝ)| = 1 := by
  cases e <;> simp

/-- **A table with parities.** A table of two variables that has a parity about `0` and about
`π / 2` in each variable takes every value of its absolute value on `[0, π / 2]²`. -/
theorem exists_quadrant_abs_eval_eq {p : TrigPoly2 Mβ Mθ R} {e₀ e₁ e₂ e₃ : Bool}
    (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (Real.pi / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (Real.pi / 2) e₃) (β θ : ℝ) :
    ∃ β' ∈ Icc 0 (Real.pi / 2), ∃ θ' ∈ Icc 0 (Real.pi / 2),
      |p.eval β θ| = |p.eval β' θ'| := by
  refine exists_quadrant_abs_eq (f := p.eval) (fun β θ ↦ ?_) (fun β θ ↦ ?_) (fun β θ ↦ ?_)
    (fun β θ ↦ ?_) β θ
  · have h := hβ0 θ β
    rw [mul_zero, zero_sub] at h
    rw [h, abs_mul, abs_cond_one_neg_one, one_mul]
  · have h := hβπ θ β
    rw [show 2 * (Real.pi / 2) - β = Real.pi - β by ring] at h
    rw [h, abs_mul, abs_cond_one_neg_one, one_mul]
  · have h := hθ0 β θ
    rw [mul_zero, zero_sub] at h
    rw [h, abs_mul, abs_cond_one_neg_one, one_mul]
  · have h := hθπ β θ
    rw [show 2 * (Real.pi / 2) - θ = Real.pi - θ by ring] at h
    rw [h, abs_mul, abs_cond_one_neg_one, one_mul]

end TrigPoly2

end PDE.Analysis
