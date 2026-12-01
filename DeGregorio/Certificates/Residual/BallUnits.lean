/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.GridBall
public import CAS.Numerics.PackedSlots
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Natural upper bounds from balls

An integer budget certificate rounds rational bounds upward, `⌈x⌉₊`, and sums the results.
`ballUnits P a` is a natural upper bound for every rational enclosed by the ball `a`: the ceiling
of its upper end `(p + e - n) / 2 ^ P` when the ball is valid, and the sentinel `unitsSentinel`,
larger than every checked budget, otherwise. A sum of these bounds below the sentinel therefore
bounds the sum of the exact ceilings (`ceil_le_ballUnits`, `le_natSum`); `natSum_split` and
`natSum_blocks` regroup such sums into ranges and blocks of `128` terms.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual

open CAS.Numerics

/-- A value larger than every integer budget checked with `ballUnits`. -/
def unitsSentinel : ℕ := 2 ^ 128

/-- A natural upper bound for every rational enclosed by `a` at precision `P`, or
`unitsSentinel` when `a` is invalid. -/
def ballUnits (P : ℕ) (a : GridBall) : ℕ :=
  cond a.ok
    (Nat.shiftRight (Nat.add (Nat.sub (Nat.add a.p a.e) a.n) (Nat.sub (Nat.shiftLeft 1 P) 1)) P)
    unitsSentinel

private theorem le_ceilDiv (N d : ℕ) (hd : 0 < d) : N ≤ d * ((N + (d - 1)) / d) := by
  have h1 := Nat.div_add_mod (N + (d - 1)) d
  have h2 := Nat.mod_lt (N + (d - 1)) hd
  omega

/-- If `a` encloses `x` and `ballUnits P a` is below `unitsSentinel`, then
`⌈x⌉₊ ≤ ballUnits P a`. -/
theorem ceil_le_ballUnits {P : ℕ} {a : GridBall} {x : ℚ} (ha : a.Encloses P x)
    (h : ballUnits P a < unitsSentinel) : ⌈x⌉₊ ≤ ballUnits P a := by
  cases hok : a.ok
  · simp [ballUnits, hok] at h
  · have hx := abs_le.mp (ha hok)
    have hP : (0 : ℚ) < 2 ^ P := by positivity
    have hd : 0 < 2 ^ P := Nat.pos_of_ne_zero (by positivity)
    simp only [ballUnits, hok, Bool.cond_true, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, Nat.add_eq, Nat.sub_eq]
    rw [Nat.ceil_le]
    set N := a.p + a.e - a.n
    have hN : (a.p : ℚ) + a.e - a.n ≤ N := by
      have : ((a.p + a.e - a.n : ℕ) : ℚ) ≥ (a.p : ℚ) + a.e - a.n := by
        rcases le_total a.n (a.p + a.e) with h' | h'
        · rw [Nat.cast_sub h']; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le h']
          have : ((a.p + a.e : ℕ) : ℚ) ≤ a.n := by exact_mod_cast h'
          push_cast at this
          simp only [Nat.cast_zero]
          linarith
      exact this
    have hc := le_ceilDiv N (2 ^ P) hd
    have hcq : (N : ℚ) ≤ (2 : ℚ) ^ P * (((N + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℚ) := by
      exact_mod_cast hc
    have hcenter : ((a.center : ℤ) : ℚ) = (a.p : ℚ) - a.n := GridBall.cast_center a
    rw [hcenter] at hx
    exact le_of_mul_le_mul_right (by linarith : x * 2 ^ P ≤
      (((N + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℚ) * 2 ^ P) hP

/-- Each term `f k` with `k < n` is at most `natSum n f`. -/
theorem le_natSum {n k : ℕ} (f : ℕ → ℕ) (hk : k < n) : f k ≤ natSum n f := by
  rw [natSum_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)

private theorem natSum_add (m n : ℕ) (f : ℕ → ℕ) :
    natSum (m + n) f = natSum m f + natSum n (fun k ↦ f (m + k)) := by
  rw [natSum_eq_sum, natSum_eq_sum, natSum_eq_sum, Finset.sum_range_add]

/-- A sum of `a + b` shifted terms splits into its first `a` terms and the next `b`. -/
theorem natSum_split (f : ℕ → ℕ) (s a b : ℕ) :
    natSum (a + b) (fun k ↦ f (s + k)) =
      natSum a (fun k ↦ f (s + k)) + natSum b (fun k ↦ f (s + a + k)) := by
  rw [natSum_add]
  simp only [Nat.add_assoc]

/-- A sum of `128 * n` shifted terms is the sum over `n` blocks of `128` terms. -/
theorem natSum_blocks (g : ℕ → ℕ) (s n : ℕ) :
    natSum (128 * n) (fun i ↦ g (s + i)) =
      natSum n (fun b ↦ natSum 128 (fun k ↦ g (s + 128 * b + k))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 128 * (n + 1) = 128 * n + 128 by ring, natSum_add, ih,
      natSum_succ n (fun b ↦ natSum 128 (fun k ↦ g (s + 128 * b + k)))]
    simp only [Nat.add_assoc]

/-- A bound on a sum from bounds on its two parts. Stated for an arbitrary `f`, it combines
closed range certificates without the kernel evaluating their sums. -/
theorem natSum_le_add_of_split {f : ℕ → ℕ} {s a b c₁ c₂ : ℕ}
    (h₁ : natSum a (fun k ↦ f (s + k)) ≤ c₁) (h₂ : natSum b (fun k ↦ f (s + a + k)) ≤ c₂) :
    natSum (a + b) (fun k ↦ f (s + k)) ≤ c₁ + c₂ := by
  rw [natSum_split]
  exact Nat.add_le_add h₁ h₂

end DeGregorio.Certificates.Residual
