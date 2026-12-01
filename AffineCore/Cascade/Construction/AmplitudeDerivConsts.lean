/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public import AffineCore.Cascade.Framework.AmpMatrix
public import AffineCore.Gauge.Framework.Ladder.LinearSystem

/-!
# Constants for Proposition 5.1 (d)

Proposition 5.1 (d) bounds the time derivatives of the amplitude vector by `C'_b Π^b ‖Y‖`. The
derivatives of a solution of `Y' = A Y` are combinations of derivatives of `A` with coefficients
`Dconst c j i` of `AffineCore.Gauge.Framework.Ladder.LinearSystem`, and `Dconst_le_factorial` bounds
them by `b! K^b` when the bounds `c l` on `A` are at most `K`. The derivatives of the amplitude
matrix are antidiagonal with the derivatives of its entries.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.AmplitudeDerivConsts

open AffineCore.Framework.Cascade

/-- For `i + j ≤ b`, `0 ≤ Dconst c j i ≤ K^j j^i j!` when `0 ≤ c l ≤ K` for `l < b` and `K ≥ 1`. -/
private theorem Dconst_le_pow_factorial (c : ℕ → ℝ) {K : ℝ} (hK : 1 ≤ K) (b : ℕ)
    (hc0 : ∀ l, l + 1 ≤ b → 0 ≤ c l) (hcK : ∀ l, l + 1 ≤ b → c l ≤ K) :
    ∀ j i, i + j ≤ b →
      0 ≤ Dconst c j i ∧ Dconst c j i ≤ K ^ j * (j : ℝ) ^ i * (j.factorial : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [Dconst_zero_of_pos c hi.ne']
      refine ⟨le_rfl, ?_⟩
      positivity
  | succ j ih =>
    intro i hij
    have hD1 := ih (i + 1) (by omega)
    have hDa : ∀ a ∈ Finset.range (i + 1),
        0 ≤ Dconst c j a ∧ Dconst c j a ≤ K ^ j * (j : ℝ) ^ a * (j.factorial : ℝ) :=
      fun a ha ↦ ih a (by have := Finset.mem_range.1 ha; omega)
    have hca : ∀ a ∈ Finset.range (i + 1), 0 ≤ c (i - a) ∧ c (i - a) ≤ K :=
      fun a _ ↦ ⟨hc0 _ (by omega), hcK _ (by omega)⟩
    rw [Dconst_succ]
    have hsum0 : 0 ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Dconst c j a * c (i - a) :=
      Finset.sum_nonneg (fun a ha ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDa a ha).1)
        (hca a ha).1)
    have hsum : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Dconst c j a * c (i - a)
        ≤ K ^ j * (j.factorial : ℝ) * K * ((j : ℝ) + 1) ^ i := by
      have hbin : ((j : ℝ) + 1) ^ i
          = ∑ a ∈ Finset.range (i + 1), (j : ℝ) ^ a * (1 : ℝ) ^ (i - a) * (i.choose a : ℝ) :=
        add_pow (j : ℝ) 1 i
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a ha ↦ ?_)
      have h1 := (hDa a ha).2
      have h2 := (hca a ha).2
      have h3 := (hDa a ha).1
      calc (i.choose a : ℝ) * Dconst c j a * c (i - a)
          ≤ (i.choose a : ℝ) * (K ^ j * (j : ℝ) ^ a * (j.factorial : ℝ)) * K := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (hca a ha).1
            exact mul_nonneg (Nat.cast_nonneg _) (h3.trans h1)
        _ = K ^ j * (j.factorial : ℝ) * K * ((j : ℝ) ^ a * 1 ^ (i - a) * (i.choose a : ℝ)) := by
            ring
    constructor
    · exact add_nonneg hD1.1 hsum0
    · have hstep : (j : ℝ) ^ (i + 1) + ((j : ℝ) + 1) ^ i ≤ ((j : ℝ) + 1) ^ (i + 1) := by
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        have hle : (j : ℝ) ^ i ≤ ((j : ℝ) + 1) ^ i :=
          pow_le_pow_left₀ hj0 (by linarith) i
        have e : ((j : ℝ) + 1) ^ (i + 1)
            = (j : ℝ) * ((j : ℝ) + 1) ^ i + ((j : ℝ) + 1) ^ i := by ring
        rw [e, pow_succ]
        nlinarith
      have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hjp : (0 : ℝ) ≤ (j : ℝ) ^ (i + 1) := by positivity
      have hlin : (j : ℝ) ^ (i + 1) ≤ K * (j : ℝ) ^ (i + 1) := le_mul_of_one_le_left hjp hK
      calc Dconst c j (i + 1)
            + ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Dconst c j a * c (i - a)
          ≤ K ^ j * (j : ℝ) ^ (i + 1) * (j.factorial : ℝ)
              + K ^ j * (j.factorial : ℝ) * K * ((j : ℝ) + 1) ^ i := add_le_add hD1.2 hsum
        _ = K ^ j * (j.factorial : ℝ) * ((j : ℝ) ^ (i + 1) + K * ((j : ℝ) + 1) ^ i) := by ring
        _ ≤ K ^ j * (j.factorial : ℝ) * (K * (j : ℝ) ^ (i + 1) + K * ((j : ℝ) + 1) ^ i) :=
            mul_le_mul_of_nonneg_left (add_le_add hlin le_rfl) (by positivity)
        _ = K ^ (j + 1) * (j.factorial : ℝ) * ((j : ℝ) ^ (i + 1) + ((j : ℝ) + 1) ^ i) := by ring
        _ ≤ K ^ (j + 1) * (j.factorial : ℝ) * ((j : ℝ) + 1) ^ (i + 1) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = K ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ i * ((j + 1).factorial : ℝ) := by grind

/-- `Dconst c b 0 ≤ b! K^b` under the same bounds. -/
theorem Dconst_le_factorial (c : ℕ → ℝ) {K : ℝ} (hK : 1 ≤ K) (b : ℕ)
    (hc0 : ∀ l, l + 1 ≤ b → 0 ≤ c l) (hcK : ∀ l, l + 1 ≤ b → c l ≤ K) :
    Dconst c b 0 ≤ (b.factorial : ℝ) * K ^ b := by
  have h := (Dconst_le_pow_factorial c hK b hc0 hcK b 0 (by omega)).2
  rcases Nat.eq_zero_or_pos b with rfl | _
  · simp
  · simpa [pow_zero, mul_comm] using h

/-- All derivatives within `s` of a smooth function on a set of unique differentiability are smooth.
-/
private theorem contDiffOn_iteratedDerivWithin_P51d {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) :
    ∀ j : ℕ, ContDiffOn ℝ ∞ (iteratedDerivWithin j f s) s
  | 0 => by simpa using hf
  | j + 1 => by
    have ih := contDiffOn_iteratedDerivWithin_P51d hs hf j
    have e : iteratedDerivWithin (j + 1) f s = derivWithin (iteratedDerivWithin j f s) s :=
      iteratedDerivWithin_succ
    rw [e]
    exact ((contDiffOn_infty_iff_derivWithin hs).1 ih).2

/-- The `j`-th derivative of the amplitude matrix `ampMatrix a b` is the antidiagonal matrix of the
`j`-th derivatives of `a` and `b`. -/
theorem iteratedDerivWithin_ampMatrix_P51d {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ∀ j : ℕ, ∀ t ∈ s, iteratedDerivWithin j (ampMatrix a b) s t
      = antidiag (iteratedDerivWithin j a s t) (iteratedDerivWithin j b s t)
  | 0 => fun t _ ↦ by simp [ampMatrix]
  | j + 1 => fun t ht ↦ by
    have ih := iteratedDerivWithin_ampMatrix_P51d hs ha hb j
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun x hx ↦ ih x hx) (ih t ht)]
    have hda := ((contDiffOn_iteratedDerivWithin_P51d hs ha j).differentiableOn (by simp)) t ht
    have hdb := ((contDiffOn_iteratedDerivWithin_P51d hs hb j).differentiableOn (by simp)) t ht
    have h : HasDerivWithinAt
        (fun x ↦ antidiag (iteratedDerivWithin j a s x) (iteratedDerivWithin j b s x))
        (antidiag (derivWithin (iteratedDerivWithin j a s) s t)
          (derivWithin (iteratedDerivWithin j b s) s t)) s t := by
      unfold antidiag
      exact (hda.hasDerivWithinAt.smul_const E01).add (hdb.hasDerivWithinAt.smul_const E10)
    exact h.derivWithin (hs t ht)

end AffineCore.Construction.Cascade.AmplitudeDerivConsts
