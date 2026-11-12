/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Geometric bounds along the tower

Geometric decay and sums for sequences that shrink by a factor `r` per step (`geom_decay_upto`,
`geom_decay`, `geom_sum_le`), the separation `σ' ≤ ε σ` of consecutive scales from their windows,
and growth facts for the tower: `log N (m + 1) ≥ (q0 + 2)^m log N1`, `(m + 1)^2 ≤ log N (m + 1)`,
and the gauge `Π (m + 2)` is at most `N (m + 1)^{gaugeExpN + 1}`.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleAux2

open ScheduleAux

/-- If `a n₀ ≤ c` and `a (n + 1) ≤ r a n` up to `N`, then `a n ≤ c r^{n - n₀}` for `n₀ ≤ n ≤ N`. -/
theorem geom_decay_upto {a : ℕ → ℝ} {n₀ N : ℕ} {c r : ℝ} (h0 : a n₀ ≤ c) (hr : 0 ≤ r)
    (hstep : ∀ n, n₀ ≤ n → n + 1 ≤ N → a (n + 1) ≤ r * a n) :
    ∀ n, n₀ ≤ n → n ≤ N → a n ≤ c * r ^ (n - n₀) := by
  intro n hn hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hdN : n₀ + d ≤ N := by omega
    have h1 : a (n₀ + d + 1) ≤ r * a (n₀ + d) := hstep _ (Nat.le_add_right _ _) (by omega)
    have h2 : r * a (n₀ + d) ≤ r * (c * r ^ d) := mul_le_mul_of_nonneg_left (ih hdN) hr
    calc a (n₀ + (d + 1)) = a (n₀ + d + 1) := by rw [Nat.add_assoc]
      _ ≤ r * (c * r ^ d) := h1.trans h2
      _ = c * r ^ (d + 1) := by ring

/-- If `a n₀ ≤ c` and `a (n + 1) ≤ r a n` from `n₀` on, then `a n ≤ c r^{n - n₀}`. -/
private theorem geom_decay {a : ℕ → ℝ} {n₀ : ℕ} {c r : ℝ} (h0 : a n₀ ≤ c) (hr : 0 ≤ r)
    (hstep : ∀ n, n₀ ≤ n → a (n + 1) ≤ r * a n) : ∀ n, n₀ ≤ n → a n ≤ c * r ^ (n - n₀) :=
  fun n hn ↦ geom_decay_upto (N := n) h0 hr (fun m hm _ ↦ hstep m hm) n hn le_rfl

/-- Under the same decay with `r < 1` and `c ≥ 0`, the sum of `a l` for `n₀ ≤ l ≤ n` is at most
`c / (1 - r)`. -/
theorem geom_sum_le {a : ℕ → ℝ} {n₀ : ℕ} {c r : ℝ} (h0 : a n₀ ≤ c) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hr1 : r < 1) (hstep : ∀ n, n₀ ≤ n → a (n + 1) ≤ r * a n) (n : ℕ) :
    ∑ l ∈ Finset.Icc n₀ n, a l ≤ c / (1 - r) := by
  have hdec := geom_decay h0 hr hstep
  have hIcc : Finset.Icc n₀ n = Finset.Ico n₀ (n + 1) := by rfl
  have hgeom : ∑ i ∈ Finset.range (n + 1 - n₀), r ^ i ≤ 1 / (1 - r) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1 - n₀) hr hr1
    rwa [pow_zero, ← Finset.range_eq_Ico] at h
  calc ∑ l ∈ Finset.Icc n₀ n, a l = ∑ l ∈ Finset.Ico n₀ (n + 1), a l := by rw [hIcc]
    _ ≤ ∑ l ∈ Finset.Ico n₀ (n + 1), c * r ^ (l - n₀) :=
        Finset.sum_le_sum fun l hl ↦ hdec l (Finset.mem_Ico.1 hl).1
    _ = ∑ i ∈ Finset.range (n + 1 - n₀), c * r ^ i := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.add_sub_cancel_left]
    _ = c * ∑ i ∈ Finset.range (n + 1 - n₀), r ^ i := by rw [Finset.mul_sum]
    _ ≤ c * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hc
    _ = c / (1 - r) := by rw [mul_one_div]

/-- From `lo Nβ ≤ σ^2`, `σ'^2 ≤ hi Nβ'` and `hi Nβ' ≤ ε^2 lo Nβ`, `σ' ≤ ε σ`. -/
theorem sigma_prev_le {σ σ' Nβ Nβ' lo hi ε : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (hε : 0 ≤ ε)
    (hw : lo * Nβ ≤ σ ^ 2) (hw' : σ' ^ 2 ≤ hi * Nβ') (hlarge : hi * Nβ' ≤ ε ^ 2 * (lo * Nβ)) :
    σ' ≤ ε * σ := by
  have h1 : σ' ^ 2 ≤ (ε * σ) ^ 2 := by nlinarith
  exact (sq_le_sq₀ hσ' (mul_nonneg hε hσ)).1 h1

/-- `(q0 + 2)^m log N1 ≤ log N (m + 1)` when `log N1 ≥ 0`. -/
theorem log_N_ge_geom (P : DesignParams) (N1 : ℝ) (hy : 0 ≤ Real.log N1) :
    ∀ m : ℕ, (P.q0 + 2 : ℝ) ^ m * Real.log N1 ≤ Real.log (N P N1 (m + 1)) := by
  intro m
  induction m with
  | zero => simp [N]
  | succ m ih =>
    rw [log_N_add_two]
    have hQ : (P.q0 + 2 : ℝ) ≤ (Q P (m + 2) : ℝ) := by exact_mod_cast q0_add_two_le_Q P m
    have hpos : 0 ≤ (P.q0 + 2 : ℝ) ^ m * Real.log N1 := by positivity
    calc (P.q0 + 2 : ℝ) ^ (m + 1) * Real.log N1 =
          (P.q0 + 2) * ((P.q0 + 2) ^ m * Real.log N1) := by ring
      _ ≤ (Q P (m + 2) : ℝ) * ((P.q0 + 2) ^ m * Real.log N1) := mul_le_mul_of_nonneg_right hQ hpos
      _ ≤ (Q P (m + 2) : ℝ) * Real.log (N P N1 (m + 1)) :=
          mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)

/-- With `log N1 ≥ 2` and `q0 ≥ 1`, `(m + 1)^2 ≤ log N (m + 1)`. -/
theorem sq_le_log_N (P : DesignParams) (N1 : ℝ) (hy : 2 ≤ Real.log N1) (hq : 1 ≤ P.q0) :
    ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.log (N P N1 (m + 1)) := by
  intro m
  have hgeom := log_N_ge_geom P N1 (by linarith) m
  have h3 : (3 : ℝ) ≤ P.q0 + 2 := by
    have : (1 : ℝ) ≤ P.q0 := by exact_mod_cast hq
    linarith
  have hpow : (3 : ℝ) ^ m ≤ (P.q0 + 2 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) h3 m
  have hnat : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (3 : ℝ) ^ m := by
    have key : ∀ d : ℕ, (d + 1) ^ 2 ≤ 2 * 3 ^ d ∧ d + 1 ≤ 3 ^ d := by
      intro d
      induction d with
      | zero => norm_num
      | succ d ih =>
        obtain ⟨h1, h2⟩ := ih
        have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
        constructor
        · calc (d + 1 + 1) ^ 2 = (d + 1) ^ 2 + 2 * (d + 1) + 1 := by ring
            _ ≤ 2 * 3 ^ d + 2 * 3 ^ d + 3 ^ d := by omega
            _ ≤ 2 * 3 ^ (d + 1) := by rw [pow_succ]; omega
        · calc d + 1 + 1 ≤ 3 ^ d + 3 ^ d := by omega
            _ ≤ 3 ^ (d + 1) := by rw [pow_succ]; omega
    exact_mod_cast (key m).1
  calc ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (3 : ℝ) ^ m := hnat
    _ ≤ (P.q0 + 2 : ℝ) ^ m * 2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m]
    _ ≤ (P.q0 + 2 : ℝ) ^ m * Real.log N1 := mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ Real.log (N P N1 (m + 1)) := hgeom

/-- If `Q (m + 2) ≤ log N (m + 1)` and `log N (m + 1)` is large, then
`(log N (m + 2))^{gaugeExpLog} ≤ N (m + 1)`. -/
theorem log_N_pow_le_N_pred (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ)
    (hQ : (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 1)))
    (hL : 2 * ((2 * gaugeExpLog : ℕ) : ℝ) ^ 2 ≤ Real.log (N P N1 (m + 1))) :
    Real.log (N P N1 (m + 2)) ^ gaugeExpLog ≤ N P N1 (m + 1) := by
  have hNpos : 0 < N P N1 (m + 1) := lt_of_lt_of_le one_pos (one_le_N P N1 h0 h1 (m + 1))
  have hlog0 : 0 ≤ Real.log (N P N1 (m + 1)) := log_N_nonneg P N1 h0 h1 (m + 1)
  rw [log_N_add_two]
  have hsq : (Q P (m + 2) : ℝ) * Real.log (N P N1 (m + 1)) ≤ Real.log (N P N1 (m + 1)) ^ 2 := by
    nlinarith
  have hQ0 : 0 ≤ (Q P (m + 2) : ℝ) * Real.log (N P N1 (m + 1)) := by positivity
  calc ((Q P (m + 2) : ℝ) * Real.log (N P N1 (m + 1))) ^ gaugeExpLog
      ≤ (Real.log (N P N1 (m + 1)) ^ 2) ^ gaugeExpLog := pow_le_pow_left₀ hQ0 hsq _
    _ = Real.log (N P N1 (m + 1)) ^ (2 * gaugeExpLog) := by rw [← pow_mul]
    _ ≤ N P N1 (m + 1) := ODE.log_pow_le_self hNpos (by exact_mod_cast hL)

/-- Under the same conditions, the gauge `Π (m + 2)` is at most `N (m + 1)^{gaugeExpN + 1}`. -/
theorem gaugePi_le_N_pred_pow (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ)
    (hQ : (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 1)))
    (hL : 2 * ((2 * gaugeExpLog : ℕ) : ℝ) ^ 2 ≤ Real.log (N P N1 (m + 1))) :
    gaugePi P N1 (m + 2) ≤ N P N1 (m + 1) ^ (gaugeExpN + 1) := by
  have hN1 : 1 ≤ N P N1 (m + 1) := one_le_N P N1 h0 h1 (m + 1)
  change N P N1 (m + 1) ^ gaugeExpN * Real.log (N P N1 (m + 2)) ^ gaugeExpLog ≤
      N P N1 (m + 1) ^ (gaugeExpN + 1)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (log_N_pow_le_N_pred P N1 h0 h1 m hQ hL)
    (pow_nonneg (zero_le_one.trans hN1) _)

/-- `N (m + 1) = N (m + 2)^{1 / Q (m + 2)}`. -/
theorem N_pred_eq_rpow (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ) :
    N P N1 (m + 1) = N P N1 (m + 2) ^ ((Q P (m + 2) : ℝ)⁻¹) := by
  have hN0 : 0 ≤ N P N1 (m + 1) := zero_le_one.trans (one_le_N P N1 h0 h1 (m + 1))
  have hQ : (Q P (m + 2) : ℝ) ≠ 0 := by
    have := one_le_Q P (m + 2) (by omega)
    exact_mod_cast (by omega : Q P (m + 2) ≠ 0)
  change N P N1 (m + 1) = (N P N1 (m + 1) ^ Q P (m + 2)) ^ ((Q P (m + 2) : ℝ)⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, mul_inv_cancel₀ hQ, Real.rpow_one]

end ScheduleAux2
end StageAux
end Skeleton
end AffineCore
