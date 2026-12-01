/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.LinearCombination

/-!
# The regular quotients of a sine by `sin θ`

## Motivation

The components of a gradient in spherical coordinates contain `cot θ` times a sine series. The
quotient `sin(nθ) / sin θ` is a trigonometric polynomial, so nothing is singular on the axis.
Which cosine sums are the quotients, as functions that are defined at every `θ`?

## The idea

The Dirichlet sums. For an odd frequency, `sin((2j+1)θ) = sin θ (1 + 2 ∑_{i<j} cos((2i+2)θ))`,
and for an even one, `sin((2j+2)θ) = sin θ · 2 ∑_{i≤j} cos((2i+1)θ)`. Both are cases of the sum
of cosines in arithmetic progression,
`sin(a/2) ∑_{i<n} cos(a i + b) = sin(n a/2) cos((n-1) a/2 + b)`, with `a = 2θ`, followed by
one addition formula. The quotients are defined as the cosine sums, so the identities hold at
every `θ`, also where `sin θ = 0`.

## Main results

* `oddSineQuotient`, `evenSineQuotient` (scope: all `j`, all `θ`): the two cosine sums.
* `sin_mul_oddSineQuotient`, `sin_mul_evenSineQuotient` (all `j`, all `θ`):
  `sin θ · oddSineQuotient j θ = sin((2j+1)θ)` and
  `sin θ · evenSineQuotient j θ = sin((2j+2)θ)`.
* `continuous_oddSineQuotient`, `continuous_evenSineQuotient` (all `j`): the quotients are
  continuous.

## Relations

Uses Mathlib's `Real.sin_mul_sum_cos`, `Real.sin_add`, `Real.sin_sub` and `Real.sin_two_mul`.
The quotient `sin((n+1)θ) / sin θ` is the Chebyshev polynomial `U_n (cos θ)`; PDEAtlas has its
coefficient list (`chebyshevUCoeffs`, `PDE/Analysis/SpecialFunctions/Legendre/ZonalIntegrals`),
not the cosine sums. BlowupZoo uses the quotients for the entries with `cot θ` of the gradient
of a stored odd field (`NavierStokes/Nonuniqueness/Exact/OddFields/GradientAngularGram.lean`).

## What stays open

The quotients are not linked to the Chebyshev polynomials `U_n`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- The regular quotient `sin((2j+1)θ) / sin θ`, as the cosine sum
`1 + 2 ∑_{i<j} cos((2i+2)θ)`. It is defined at every `θ`. -/
def oddSineQuotient (j : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ i ∈ range j, Real.cos ((2 * (i : ℝ) + 2) * θ)

/-- The regular quotient `sin((2j+2)θ) / sin θ`, as the cosine sum
`2 ∑_{i≤j} cos((2i+1)θ)`. It is defined at every `θ`. -/
def evenSineQuotient (j : ℕ) (θ : ℝ) : ℝ :=
  2 * ∑ i ∈ range (j + 1), Real.cos ((2 * (i : ℝ) + 1) * θ)

/-- **A sine of odd frequency is `sin θ` times its quotient**, for every `j` and every `θ`:
`sin θ (1 + 2 ∑_{i<j} cos((2i+2)θ)) = sin((2j+1)θ)`. The sum is `Real.sin_mul_sum_cos` with
`a = b = 2θ`, which gives `sin(jθ) cos((j+1)θ)`, and the addition formulas for
`sin(jθ + (j+1)θ)` and `sin((j+1)θ - jθ)` finish. -/
theorem sin_mul_oddSineQuotient (j : ℕ) (θ : ℝ) :
    Real.sin θ * oddSineQuotient j θ = Real.sin ((2 * (j : ℝ) + 1) * θ) := by
  have h := Real.sin_mul_sum_cos j (2 * θ) (2 * θ)
  have e1 : 2 * θ / 2 = θ := by ring
  have e2 : (j : ℝ) * (2 * θ) / 2 = (j : ℝ) * θ := by ring
  have e3 : ((j : ℝ) - 1) * (2 * θ) / 2 + 2 * θ = ((j : ℝ) + 1) * θ := by ring
  rw [e1, e2, e3] at h
  have hsum : ∑ i ∈ range j, Real.cos (2 * θ * (i : ℝ) + 2 * θ) =
      ∑ i ∈ range j, Real.cos ((2 * (i : ℝ) + 2) * θ) :=
    sum_congr rfl fun i _ ↦ by
      rw [show 2 * θ * (i : ℝ) + 2 * θ = (2 * (i : ℝ) + 2) * θ by ring]
  rw [hsum] at h
  have h1 := Real.sin_add ((j : ℝ) * θ) (((j : ℝ) + 1) * θ)
  rw [show (j : ℝ) * θ + ((j : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ by ring] at h1
  have h2 := Real.sin_sub (((j : ℝ) + 1) * θ) ((j : ℝ) * θ)
  rw [show ((j : ℝ) + 1) * θ - (j : ℝ) * θ = θ by ring] at h2
  rw [oddSineQuotient]
  linear_combination 2 * h - h1 + h2

/-- **A sine of even frequency is `sin θ` times its quotient**, for every `j` and every `θ`:
`sin θ · 2 ∑_{i≤j} cos((2i+1)θ) = sin((2j+2)θ)`. The sum is `Real.sin_mul_sum_cos` with
`a = 2θ`, `b = θ`, which gives `sin((j+1)θ) cos((j+1)θ)`, half of `sin((2j+2)θ)`. -/
theorem sin_mul_evenSineQuotient (j : ℕ) (θ : ℝ) :
    Real.sin θ * evenSineQuotient j θ = Real.sin ((2 * (j : ℝ) + 2) * θ) := by
  have h := Real.sin_mul_sum_cos (j + 1) (2 * θ) θ
  have e1 : 2 * θ / 2 = θ := by ring
  have e2 : ((j + 1 : ℕ) : ℝ) * (2 * θ) / 2 = ((j : ℝ) + 1) * θ := by
    push_cast
    ring
  have e3 : (((j + 1 : ℕ) : ℝ) - 1) * (2 * θ) / 2 + θ = ((j : ℝ) + 1) * θ := by
    push_cast
    ring
  rw [e1, e2, e3] at h
  have hsum : ∑ i ∈ range (j + 1), Real.cos (2 * θ * (i : ℝ) + θ) =
      ∑ i ∈ range (j + 1), Real.cos ((2 * (i : ℝ) + 1) * θ) :=
    sum_congr rfl fun i _ ↦ by
      rw [show 2 * θ * (i : ℝ) + θ = (2 * (i : ℝ) + 1) * θ by ring]
  rw [hsum] at h
  have h1 := Real.sin_two_mul (((j : ℝ) + 1) * θ)
  rw [show 2 * (((j : ℝ) + 1) * θ) = (2 * (j : ℝ) + 2) * θ by ring] at h1
  rw [evenSineQuotient]
  linear_combination 2 * h - h1

/-- The quotient of a sine of odd frequency by `sin θ` is continuous: it is a finite sum of
cosines. -/
theorem continuous_oddSineQuotient (j : ℕ) : Continuous (oddSineQuotient j) := by
  have h : Continuous fun θ : ℝ ↦
      1 + 2 * ∑ i ∈ range j, Real.cos ((2 * (i : ℝ) + 2) * θ) :=
    continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  exact h

/-- The quotient of a sine of even frequency by `sin θ` is continuous: it is a finite sum of
cosines. -/
theorem continuous_evenSineQuotient (j : ℕ) : Continuous (evenSineQuotient j) := by
  have h : Continuous fun θ : ℝ ↦
      2 * ∑ i ∈ range (j + 1), Real.cos ((2 * (i : ℝ) + 1) * θ) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact h

end PDE.Analysis
