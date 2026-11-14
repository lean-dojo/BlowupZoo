/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.ODE
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Exponential bound for a coupled pair

Grönwall bounds for a pair `(G, W)` with `G' = P W` and `W' = Q G` and coefficients bounded by `K`:
`G² + W²` grows at most like `exp(2K(t - a))` (`pairLaw_norm_le_exp`), hence
`|G(t)| ≤ √(G(a)² + W(a)²) exp(K(t - a))` (`pairLaw_abs_le_exp`). The growth-tail and gain-ceiling
arguments of the ring stage apply it to the growth and drive of a layer.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

/-- Energy bound for a coupled linear pair: if `G' = P W`, `W' = Q G` on `(a, b)` with
`|P|, |Q| ≤ K`, then `G² + W² ≤ (G(a)² + W(a)²) exp(2K(t - a))` on `[a, b]`. -/
private theorem pairLaw_norm_le_exp (G W P Q : ℝ → ℝ) (a b K : ℝ) (hK : 0 ≤ K)
    (hGc : ContinuousOn G (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hG : ∀ t ∈ Ioo a b, HasDerivAt G (P t * W t) t)
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W (Q t * G t) t)
    (hP : ∀ t ∈ Ioo a b, |P t| ≤ K) (hQ : ∀ t ∈ Ioo a b, |Q t| ≤ K) :
    ∀ t ∈ Icc a b, G t ^ 2 + W t ^ 2 ≤ (G a ^ 2 + W a ^ 2) * Real.exp (2 * K * (t - a)) := by
  set E0 : ℝ := G a ^ 2 + W a ^ 2 with hE0
  set c : ℝ := -(2 * K) with hc
  have hexpc : Continuous fun t : ℝ ↦ Real.exp (c * (t - a)) := by fun_prop
  have hFc : ContinuousOn (fun t ↦ (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) - E0)
      (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ G t ^ 2 + W t ^ 2) (Icc a b) := fun x hx ↦
      ((hGc x hx).pow 2).add ((hWc x hx).pow 2)
    exact fun x hx ↦ ((h1 x hx).mul (hexpc.continuousAt.continuousWithinAt)).sub
        continuousWithinAt_const
  have hFa : (G a ^ 2 + W a ^ 2) * Real.exp (c * (a - a)) - E0 ≤ 0 := by cas
  have hF : ∀ t ∈ Ioo a b, 0 < (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) - E0 →
      (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) - E0 < 1 →
      HasDerivAt (fun t ↦ (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) - E0)
        ((2 * G t * (P t * W t) + 2 * W t * (Q t * G t)) * Real.exp (c * (t - a)) +
          (G t ^ 2 + W t ^ 2) * (Real.exp (c * (t - a)) * c)) t ∧
      (2 * G t * (P t * W t) + 2 * W t * (Q t * G t)) * Real.exp (c * (t - a)) +
          (G t ^ 2 + W t ^ 2) * (Real.exp (c * (t - a)) * c) ≤ 0 := by
    intro t ht _ _
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c t := by cas
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (c * (y - a))) (Real.exp (c * (t - a)) * c) t :=
      hlin.exp
    have hE : HasDerivAt (fun y ↦ G y ^ 2 + W y ^ 2) (2 * G t * (P t * W t) +
        2 * W t * (Q t * G t)) t :=
      (((hG t ht).pow 2).add ((hW t ht).pow 2)).congr_deriv (by push_cast; ring)
    refine ⟨(hE.mul hexp).sub_const E0, ?_⟩
    have he : 0 < Real.exp (c * (t - a)) := Real.exp_pos _
    have hPQ : |P t + Q t| ≤ 2 * K := (abs_add_le _ _).trans (by linarith [hP t ht, hQ t ht])
    have hcore : 2 * G t * (P t * W t) + 2 * W t * (Q t * G t) ≤ 2 * K * (G t ^ 2 + W t ^ 2) := by
      have h2 : (P t + Q t) * (G t * W t) ≤ |P t + Q t| * |G t * W t| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |G t * W t| ≤ (G t ^ 2 + W t ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|G t| - |W t|), sq_abs (G t), sq_abs (W t),
            abs_nonneg (G t), abs_nonneg (W t)]
      have h4 : |P t + Q t| * |G t * W t| ≤ 2 * K * ((G t ^ 2 + W t ^ 2) / 2) :=
        mul_le_mul hPQ h3 (abs_nonneg _) (by positivity)
      linarith
    have heq : (2 * G t * (P t * W t) + 2 * W t * (Q t * G t)) * Real.exp (c * (t - a)) +
        (G t ^ 2 + W t ^ 2) * (Real.exp (c * (t - a)) * c) =
        (2 * G t * (P t * W t) + 2 * W t * (Q t * G t) - 2 * K * (G t ^ 2 + W t ^ 2)) *
          Real.exp (c * (t - a)) := by
      rw [hc]; ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  intro t ht
  have h := Kit.scalar_comparison_barrier_aux one_pos hFc hFa hF t ht
  have he : 0 < Real.exp (2 * K * (t - a)) := Real.exp_pos _
  have hinv : Real.exp (c * (t - a)) * Real.exp (2 * K * (t - a)) = 1 := by cas
  have h2 : (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) ≤ E0 := by linarith
  calc G t ^ 2 + W t ^ 2 = (G t ^ 2 + W t ^ 2) * Real.exp (c * (t - a)) *
        Real.exp (2 * K * (t - a)) := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ E0 * Real.exp (2 * K * (t - a)) := mul_le_mul_of_nonneg_right h2 he.le

/-- For a coupled linear pair `G' = P W`, `W' = Q G` with `|P|, |Q| ≤ K` on `(a, b)`, the first
component obeys `|G(t)| ≤ √(G(a)² + W(a)²) exp(K(t - a))` on `[a, b]`. -/
theorem pairLaw_abs_le_exp (G W P Q : ℝ → ℝ) (a b K : ℝ) (hK : 0 ≤ K)
    (hGc : ContinuousOn G (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hG : ∀ t ∈ Ioo a b, HasDerivAt G (P t * W t) t)
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W (Q t * G t) t)
    (hP : ∀ t ∈ Ioo a b, |P t| ≤ K) (hQ : ∀ t ∈ Ioo a b, |Q t| ≤ K) :
    ∀ t ∈ Icc a b, |G t| ≤ Real.sqrt (G a ^ 2 + W a ^ 2) * Real.exp (K * (t - a)) := by
  intro t ht
  have h := pairLaw_norm_le_exp G W P Q a b K hK hGc hWc hG hW hP hQ t ht
  have hG2 : G t ^ 2 ≤ (G a ^ 2 + W a ^ 2) * Real.exp (2 * K * (t - a)) := by
    nlinarith [sq_nonneg (W t)]
  have hexp : Real.exp (2 * K * (t - a)) = Real.exp (K * (t - a)) ^ 2 := by cas
  rw [hexp, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ G a ^ 2 + W a ^ 2), ← mul_pow] at hG2
  exact abs_le_of_sq_le_sq hG2 (by positivity)

end EulerBlowup.Ring.Tower
