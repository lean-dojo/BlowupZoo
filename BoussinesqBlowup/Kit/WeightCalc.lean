/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# Derivative bounds with a weight

Bounds of the form `|f^(m)| ≤ F W m` for all `m ≤ n` on a set, written `Bdd F W n f s`, where the
weight `W` is submultiplicative up to a constant: `W m W n ≤ K W (m + n)` (`SubMult`). The Leibniz
rule turns such bounds on `f` and `g` into a bound with constant `2^n K F G` on `f g`
(`Bdd.mul_of_shift`, `Bdd.mul`, `Bdd.mul_shift`), and bounds pass to sums, constant multiples,
primitives and larger weights.
-/

public section

open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace Kit
namespace Weight

/-- A positive weight `W` that is submultiplicative up to `K`: `W m W n ≤ K W (m + n)`. -/
structure SubMult (K : ℝ) (W : ℕ → ℝ) : Prop where
  /-- The weight is positive. -/
  pos : ∀ n, 0 < W n
  /-- The weight is submultiplicative up to `K`. -/
  mul_le : ∀ m n, W m * W n ≤ K * W (m + n)

/-- The constant of a submultiplicative weight is positive. -/
theorem SubMult.K_pos {K : ℝ} {W : ℕ → ℝ} (h : SubMult K W) : 0 < K := by
  have h1 := h.mul_le 0 0
  have h0 := h.pos 0
  nlinarith [h.pos 0]

/-- The derivatives of `f` within `s` up to order `n` are bounded by the weight:
`|f^(m) x| ≤ F W m` for `m ≤ n` and `x ∈ s`. -/
@[expose] def Bdd (F : ℝ) (W : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ m ≤ n, ∀ x ∈ s, |iteratedDerivWithin m f s x| ≤ F * W m

/-- The constant of a weighted bound on a nonempty set is nonnegative. -/
theorem Bdd.nonneg {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ} (h : Bdd F W n f s) {K : ℝ}
    (hW : SubMult K W)
    (hs : s.Nonempty) : 0 ≤ F := by
  obtain ⟨x, hx⟩ := hs
  have := (abs_nonneg _).trans (h 0 (Nat.zero_le _) x hx)
  exact nonneg_of_mul_nonneg_left this (hW.pos 0)

/-- A weighted bound holds for fewer derivatives and a larger constant. -/
theorem Bdd.mono {F F' : ℝ} {W : ℕ → ℝ} {n n' : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : Bdd F W n f s) (hn : n' ≤ n)
    (hF : F ≤ F') {K : ℝ} (hW : SubMult K W) : Bdd F' W n' f s :=
  fun m hm x hx ↦ (h m (hm.trans hn) x hx).trans (mul_le_mul_of_nonneg_right hF (hW.pos m).le)

/-- Leibniz bound for `f * g` when `g` and the product carry the weight `W` shifted by `s`. -/
private theorem Bdd.mul_of_shift {K F G : ℝ} {W : ℕ → ℝ} {n s : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hW : SubMult K W)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc a b))
    (hF : Bdd F W n f (Icc a b)) (hG : Bdd G (fun m ↦ W (m + s)) n g (Icc a b)) :
    Bdd (2 ^ n * K * F * G) (fun m ↦ W (m + s)) n (fun x ↦ f x * g x) (Icc a b) := by
  intro m hm x hx
  have hU := uniqueDiffOn_Icc hab
  have hF0 : 0 ≤ F := hF.nonneg hW ⟨x, hx⟩
  have hG0 : 0 ≤ G := by
    have := (abs_nonneg _).trans (hG 0 (Nat.zero_le _) x hx)
    exact nonneg_of_mul_nonneg_left this (hW.pos _)
  have h := norm_iteratedFDerivWithin_mul_le (hf.of_le (by exact_mod_cast hm))
      (hg.of_le (by exact_mod_cast hm)) hU hx
    (n := m) le_rfl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) g (Icc a b) x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (F * W i) * (G * W (m - i + s)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have e1 := hF i (hi'.trans hm) x hx
        have e2 := hG (m - i) ((Nat.sub_le m i).trans hm) x hx
        have : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 this) e2 (abs_nonneg _)
            (mul_nonneg this (mul_nonneg hF0 (hW.pos i).le))
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (F * G * (K * W (m + s))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hw := hW.mul_le i (m - i + s)
        rw [← add_assoc, Nat.add_sub_cancel' hi'] at hw
        have : (m.choose i : ℝ) * (F * W i) * (G * W (m - i + s)) =
            (m.choose i : ℝ) * (F * G * (W i * W (m - i + s))) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (mul_nonneg hF0 hG0))
            (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (F * G * (K * W (m + s))) := by
      rw [Finset.sum_mul]
    _ = 2 ^ m * K * F * G * W (m + s) := by
        rw [show (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) =
            2 ^ m by exact_mod_cast Nat.sum_range_choose m]
        ring
    _ ≤ 2 ^ n * K * F * G * W (m + s) := by
        have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm
        have := hW.K_pos
        have := hW.pos (m + s)
        gcongr

/-- The Leibniz bound for `f g` with the same weight on both factors and the product. -/
theorem Bdd.mul {K F G : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : SubMult K W)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc a b))
    (hF : Bdd F W n f (Icc a b)) (hG : Bdd G W n g (Icc a b)) :
    Bdd (2 ^ n * K * F * G) W n (fun x ↦ f x * g x) (Icc a b) :=
  Bdd.mul_of_shift (s := 0) hab hW hf hg hF hG

/-- Weighted bounds add: `Bdd (F + G) W n (f + g)` for `C^n` functions on `[a, b]`. -/
theorem Bdd.add {F G : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc a b))
    (hF : Bdd F W n f (Icc a b)) (hG : Bdd G W n g (Icc a b)) :
    Bdd (F + G) W n (fun x ↦ f x + g x) (Icc a b) := by
  intro m hm x hx
  rw [iteratedDerivWithin_fun_add hx (uniqueDiffOn_Icc hab) ((hf.of_le (by exact_mod_cast hm)) x hx)
      ((hg.of_le (by exact_mod_cast hm)) x hx)]
  calc _ ≤ |iteratedDerivWithin m f (Icc a b) x| +
        |iteratedDerivWithin m g (Icc a b) x| := abs_add_le _ _
    _ ≤ F * W m + G * W m := add_le_add (hF m hm x hx) (hG m hm x hx)
    _ = (F + G) * W m := by ring

/-- A constant multiple `c f` satisfies the weighted bound with constant `|c| F`. -/
theorem Bdd.const_mul {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (c : ℝ)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hF : Bdd F W n f (Icc a b)) :
    Bdd (|c| * F) W n (fun x ↦ c * f x) (Icc a b) := by
  intro m hm x hx
  rw [iteratedDerivWithin_const_mul hx (uniqueDiffOn_Icc hab) c
      ((hf.of_le (by exact_mod_cast hm)) x hx)]
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF m hm x hx) (abs_nonneg c)

/-- A bound on a primitive: if `q' = p` on `[a, b]`, `p` has a weighted bound for the weight shifted
by one, and `|q| ≤ P W 0`, then `q` has the weighted bound with one more derivative. -/
theorem Bdd.of_deriv {P : ℝ} {W : ℕ → ℝ} {i : ℕ} {q p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : ∀ x ∈ Icc a b, HasDerivWithinAt q (p x) (Icc a b) x)
    (hp : Bdd P (fun m ↦ W (m + 1)) i p (Icc a b)) (h0 : ∀ x ∈ Icc a b, |q x| ≤ P * W 0) :
    Bdd P W (i + 1) q (Icc a b) := by
  intro m hm x hx
  rcases m with _ | m
  · simpa using h0 x hx
  · have hU := uniqueDiffOn_Icc hab
    have hder : ∀ y ∈ Icc a b, derivWithin q (Icc a b) y = p y :=
      fun y hy ↦ (hq y hy).derivWithin (hU y hy)
    rw [iteratedDerivWithin_succ',
        iteratedDerivWithin_congr (f := derivWithin q (Icc a b)) (g := p) hder hx]
    exact hp m (by omega) x hx

/-- The Leibniz bound for `f g` when `g` and the product carry the weight shifted by one. -/
theorem Bdd.mul_shift {K F G : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : SubMult K W)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc a b))
    (hF : Bdd F W n f (Icc a b)) (hG : Bdd G (fun m ↦ W (m + 1)) n g (Icc a b)) :
    Bdd (2 ^ n * K * F * G) (fun m ↦ W (m + 1)) n (fun x ↦ f x * g x) (Icc a b) :=
  Bdd.mul_of_shift (s := 1) hab hW hf hg hF hG

/-- A weighted bound with a nonnegative constant holds for any larger weight. -/
theorem Bdd.weight_mono {F : ℝ} {W W' : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hF : Bdd F W n f s) (hF0 : 0 ≤ F)
    (hW : ∀ m ≤ n, W m ≤ W' m) : Bdd F W' n f s :=
  fun m hm x hx ↦ (hF m hm x hx).trans (mul_le_mul_of_nonneg_left (hW m hm) hF0)

/-- If `W m ≤ c W' m` for `m ≤ n`, a bound with weight `W` and constant `F` gives one with weight
`W'` and constant `c F`. -/
theorem Bdd.weight_le_mul {F c : ℝ} {W W' : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hF : Bdd F W n f s) (hF0 : 0 ≤ F)
    (hW : ∀ m ≤ n, W m ≤ c * W' m) : Bdd (c * F) W' n f s :=
  fun m hm x hx ↦ (hF m hm x hx).trans (by
    calc F * W m ≤ F * (c * W' m) := mul_le_mul_of_nonneg_left (hW m hm) hF0
      _ = c * F * W' m := by ring)

end Weight
end Kit
end BoussinesqBlowup
