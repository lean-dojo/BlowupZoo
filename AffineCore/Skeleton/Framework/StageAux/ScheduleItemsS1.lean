/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Framework.ODE.ElementaryBounds
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The schedule facts S1, S4, S7, S10 and S13

Each of `sched_S1_of`, `sched_S4_of`, `sched_S7_of`, `sched_S10_of` and `sched_S13_of` gives a
threshold `Nstar` beyond which every `N1`, every admissible `k` and every scale sequence obeying the
clock law (and, for the last four, some of the facts S1, S3 and S5) satisfy the corresponding
schedule fact (`SchedS1`, `SchedS4`, `SchedS7`, `sched_S10`, `sched_S13`) up to stage `m`: S1 (the
scales separate geometrically and their sums are dominated by the last term), S4 (the tilt tails are
small), S7 (consecutive clock windows are far apart and `A0` is small), S10 (the rates grow
geometrically) and S13 (the clock quotients are small against the tilt amplitude). The `schedB1_*`,
`sched_S4_*`, `sched_S7_*` and `sched_S13_*` lemmas are the geometric sums and tower facts these
use.
-/

public section

noncomputable section

open Set

open Finset
open AffineCore.TimeRegularity

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS1

/-- If `σ i ≤ ε σ (i + 1)` up to `n`, then `σ p ≤ ε^d σ (p + d)` for `p + d ≤ n`. -/
private theorem schedB1_chain_le_pow {σ : ℕ → ℝ} {ε : ℝ} {n : ℕ} (hε : 0 ≤ ε)
    (hstep : ∀ i, i + 1 ≤ n → σ i ≤ ε * σ (i + 1)) :
    ∀ d p : ℕ, p + d ≤ n → σ p ≤ ε ^ d * σ (p + d) := by
  intro d
  induction d with
  | zero => intro p _; simp
  | succ d ih =>
    intro p hp
    have h1 : σ p ≤ ε ^ d * σ (p + d) := ih p (by omega)
    have h2 : σ (p + d) ≤ ε * σ (p + d + 1) := hstep (p + d) (by omega)
    calc σ p ≤ ε ^ d * σ (p + d) := h1
      _ ≤ ε ^ d * (ε * σ (p + d + 1)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hε d)
      _ = ε ^ (d + 1) * σ (p + (d + 1)) := by rw [pow_succ, Nat.add_assoc]; ring

/-- `(1 - ε) Σ_{i < n} ε^i ≤ 1` for `ε ≥ 0`. -/
private theorem schedB1_geom_range_le (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (1 - ε) * ∑ i ∈ Finset.range n, ε ^ i ≤ 1 := by
  rw [mul_neg_geom_sum]
  linarith [pow_nonneg hε n]

/-- `(1 - ε) Σ_{1 ≤ i < n} ε^i ≤ ε` for `ε ≥ 0`. -/
private theorem schedB1_geom_Ico_le (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (1 - ε) * ∑ i ∈ Finset.Ico 1 n, ε ^ i ≤ ε := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [zero_le, Finset.Ico_eq_empty_of_le, sum_empty, mul_zero]; exact hε
  · have hsplit : ∑ i ∈ Finset.range n, ε ^ i = 1 + ∑ i ∈ Finset.Ico 1 n, ε ^ i := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn]
      simp
    have h := mul_neg_geom_sum ε n
    rw [hsplit, mul_add, mul_one] at h
    linarith [pow_nonneg hε n]

/-- For `N1 ≥ 1`, every frequency `N j` with `j ≥ 1` is at least `1` and at least `N1`. -/
theorem schedB1_N_ge (P : DesignParams) (N1 : ℝ) (hN1 : 1 ≤ N1) :
    ∀ j : ℕ, 1 ≤ j → 1 ≤ N P N1 j ∧ N1 ≤ N P N1 j := by
  intro l hl
  induction l with
  | zero => exact absurd hl (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact ⟨hN1, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih h
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hstep : N P N1 (n' + 1) ≤ N P N1 (n' + 1 + 1) := by
        change N P N1 (n' + 1) ≤ N P N1 (n' + 1) ^ Q P (n' + 2)
        exact le_self_pow₀ h1 (by unfold Q; omega)
      exact ⟨h1.trans hstep, h2.trans hstep⟩

/-- For an admissible design and `N1 ≥ 1`, `N j^4 ≤ N (j + 1)`. -/
private theorem schedB1_N_succ_ge_pow_four (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (j : ℕ) (hj : 1 ≤ j) : N P N1 j ^ 4 ≤ N P N1 (j + 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : 1 ≤ N P N1 (j' + 1) := (schedB1_N_ge P N1 hN1 (j' + 1) (by omega)).1
  have hQ : 4 ≤ Q P (j' + 2) := by
    have := hP.q0_large
    unfold Q; omega
  change N P N1 (j' + 1) ^ 4 ≤ N P N1 (j' + 1) ^ Q P (j' + 2)
  exact pow_le_pow_right₀ h1 hQ

/-- `(x^4)^b = x^b (x^b)^3` for `x > 0`. -/
private theorem schedB1_rpow_pow_four {x : ℝ} (hx : 0 < x) (b : ℝ) :
    (x ^ 4) ^ b = x ^ b * (x ^ b) ^ 3 := by cas

/-- Reindexing: `Σ_{p < j ≤ p + d} ε^{j - 1 - p} = Σ_{i < d} ε^i`. -/
private theorem schedB1_sum_Ioc_pow (ε : ℝ) (p : ℕ) :
    ∀ d : ℕ, ∑ j ∈ Finset.Ioc p (p + d), ε ^ (j - 1 - p) = ∑ i ∈ Finset.range d, ε ^ i := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show p + (d + 1) = p + d + 1 from rfl, Finset.sum_Ioc_succ_top (Nat.le_add_right p d),
      ih, Finset.sum_range_succ]
    congr 2
    omega

/-- Reflection: `Σ_{p ≤ q} ε^{q - p} = Σ_{i ≤ q} ε^i`. -/
private theorem schedB1_sum_range_pow_reflect (ε : ℝ) (q : ℕ) :
    ∑ p ∈ Finset.range (q + 1), ε ^ (q - p) = ∑ i ∈ Finset.range (q + 1), ε ^ i :=
  Finset.sum_flip (ε ^ ·)

/-- Reflection: `Σ_{p < n} ε^{n - p} = Σ_{1 ≤ i ≤ n} ε^i`. -/
private theorem schedB1_sum_range_pow_reflect_succ (ε : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.range n, ε ^ (n - p) = ∑ i ∈ Finset.Ico 1 (n + 1), ε ^ i := by
  have h := Finset.sum_range_reflect (fun i ↦ ε ^ (i + 1)) n
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n from rfl]
  have h2 : ∑ p ∈ Finset.range n, ε ^ (n - p) = ∑ j ∈ Finset.range n, ε ^ (n - 1 - j + 1) := by
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have : j < n := Finset.mem_range.1 hj
    congr 1; omega
  rw [h2, h]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Nat.add_comm]

/-- For an admissible design and `0 < εs ≤ 1/2`, beyond some `Nstar` the clock law implies the
schedule fact S1. -/
theorem sched_S1_of (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ (sig : ℕ → ℝ) (m : ℕ), SchedClockLaw W P N1 sig (m - 1) → SchedS1 εs sig m := by
  set c : ℝ := W.cSig
  set C : ℝ := W.CSig
  have hc0 : 0 < c := Real.exp_pos _
  have hA0 : 1 ≤ P.A0 := hP.one_le_A0
  set T : ℝ := max 1 (max (C ^ 3 / c) (max (C / (εs ^ 2 * c)) (max (P.A0 ^ 3 / c)
    (max (P.A0 / (εs ^ 2 * c)) (1 / c)))))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hTa : C ^ 3 ≤ c * T := by
    have : C ^ 3 / c ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
    rwa [div_le_iff₀' hc0] at this
  have hTb : C ≤ εs ^ 2 * c * T := by
    have : C / (εs ^ 2 * c) ≤ T :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    rwa [div_le_iff₀' (by positivity)] at this
  have hTc : P.A0 ^ 3 ≤ c * T := by
    have : P.A0 ^ 3 / c ≤ T :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _)
    rwa [div_le_iff₀' hc0] at this
  have hTd : P.A0 ≤ εs ^ 2 * c * T := by
    have : P.A0 / (εs ^ 2 * c) ≤ T :=
      le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
    rwa [div_le_iff₀' (by positivity)] at this
  have hTe : 1 ≤ c * T := by nlinarith
  refine ⟨T ^ 8, ?_⟩
  intro N1 hN1 k _ sig m hclk
  have hT8 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ hT1
  have hN1one : 1 ≤ N1 := hT8.trans hN1
  have hbeta : beta = ((8 : ℕ) : ℝ)⁻¹ := by unfold beta; norm_num
  have hbeta0 : 0 ≤ beta := by unfold beta; norm_num
  have hN1beta : T ≤ N1 ^ beta := by
    have h1 : (T ^ 8) ^ beta = T := by rw [hbeta]; exact Real.pow_rpow_inv_natCast hT0 (by norm_num)
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hN1 hbeta0
  have hNge : ∀ j : ℕ, 1 ≤ j → 1 ≤ N P N1 j ∧ T ≤ N P N1 j ^ beta := by
    intro j hj
    obtain ⟨h1, h2⟩ := schedB1_N_ge P N1 hN1one j hj
    exact ⟨h1, hN1beta.trans (Real.rpow_le_rpow (by linarith) h2 hbeta0)⟩
  obtain ⟨hsig0, hwin⟩ := hclk
  have hsig0sq : sig 0 ^ 2 = P.A0 := by
    rw [hsig0]; unfold DesignParams.sigma0; exact Real.sq_sqrt (by linarith)
  have hsig0pos : 0 < sig 0 := by
    rw [hsig0]; unfold DesignParams.sigma0; exact Real.sqrt_pos.2 (by linarith)
  have hpos : ∀ i : ℕ, i ≤ m - 1 → 0 < sig i := by grind
  have hsep : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      (sig (j - 1) ^ 2) ^ 3 ≤ sig j ^ 2 ∧ sig (j - 1) ^ 2 ≤ εs ^ 2 * sig j ^ 2 := by
    intro j hj hjm
    obtain ⟨hjpos, hjlo, _⟩ := hwin j hj (by omega)
    obtain ⟨hNj1, hNjT⟩ := hNge j hj
    rcases Nat.eq_or_lt_of_le hj with h1 | h1
    · subst h1
      rw [show (1 : ℕ) - 1 = 0 from rfl, hsig0sq]
      constructor
      · calc P.A0 ^ 3 ≤ c * T := hTc
          _ ≤ c * N P N1 1 ^ beta := mul_le_mul_of_nonneg_left hNjT hc0.le
          _ ≤ sig 1 ^ 2 := hjlo
      · calc P.A0 ≤ εs ^ 2 * c * T := hTd
          _ ≤ εs ^ 2 * c * N P N1 1 ^ beta := mul_le_mul_of_nonneg_left hNjT (by positivity)
          _ = εs ^ 2 * (c * N P N1 1 ^ beta) := by ring
          _ ≤ εs ^ 2 * sig 1 ^ 2 := mul_le_mul_of_nonneg_left hjlo (by positivity)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : 1 ≤ j' := by omega
      rw [Nat.add_sub_cancel]
      obtain ⟨_, _, hprevhi⟩ := hwin j' hj' (by omega)
      obtain ⟨hNp1, hNpT⟩ := hNge j' hj'
      have hNp0 : 0 < N P N1 j' := by linarith
      have hgrow : N P N1 j' ^ beta * (N P N1 j' ^ beta) ^ 3 ≤ N P N1 (j' + 1) ^ beta := by
        rw [← schedB1_rpow_pow_four hNp0 beta]
        exact Real.rpow_le_rpow (by positivity) (schedB1_N_succ_ge_pow_four P hP N1 hN1one j' hj')
          hbeta0
      have hb0 : 0 ≤ N P N1 j' ^ beta := Real.rpow_nonneg hNp0.le beta
      constructor
      · calc (sig j' ^ 2) ^ 3 ≤ (C * N P N1 j' ^ beta) ^ 3 :=
              pow_le_pow_left₀ (sq_nonneg _) hprevhi 3
          _ = C ^ 3 * (N P N1 j' ^ beta) ^ 3 := by ring
          _ ≤ (c * T) * (N P N1 j' ^ beta) ^ 3 := mul_le_mul_of_nonneg_right hTa (by positivity)
          _ ≤ (c * N P N1 j' ^ beta) * (N P N1 j' ^ beta) ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpT hc0.le) (by positivity)
          _ = c * (N P N1 j' ^ beta * (N P N1 j' ^ beta) ^ 3) := by ring
          _ ≤ c * N P N1 (j' + 1) ^ beta := mul_le_mul_of_nonneg_left hgrow hc0.le
          _ ≤ sig (j' + 1) ^ 2 := hjlo
      · have hT3 : T ≤ (N P N1 j' ^ beta) ^ 3 := by
          calc T = T ^ 1 := (pow_one T).symm
            _ ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
            _ ≤ (N P N1 j' ^ beta) ^ 3 := pow_le_pow_left₀ hT0 hNpT 3
        calc sig j' ^ 2 ≤ C * N P N1 j' ^ beta := hprevhi
          _ ≤ (εs ^ 2 * c * T) * N P N1 j' ^ beta := mul_le_mul_of_nonneg_right hTb hb0
          _ ≤ (εs ^ 2 * c * (N P N1 j' ^ beta) ^ 3) * N P N1 j' ^ beta :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT3 (by positivity)) hb0
          _ = εs ^ 2 * (c * (N P N1 j' ^ beta * (N P N1 j' ^ beta) ^ 3)) := by ring
          _ ≤ εs ^ 2 * (c * N P N1 (j' + 1) ^ beta) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrow hc0.le) (by positivity)
          _ ≤ εs ^ 2 * sig (j' + 1) ^ 2 := mul_le_mul_of_nonneg_left hjlo (by positivity)
  have hI : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → sig (j - 1) ^ 3 ≤ sig j ∧ sig (j - 1) ≤ εs * sig j := by
    intro j hj hjm
    obtain ⟨h6, h2⟩ := hsep j hj hjm
    have hp : 0 ≤ sig (j - 1) := (hpos (j - 1) (by omega)).le
    have hq : 0 ≤ sig j := (hpos j (by omega)).le
    constructor
    · have : (sig (j - 1) ^ 3) ^ 2 ≤ sig j ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (pow_nonneg hp 3) hq (by norm_num)).1 this
    · have : sig (j - 1) ^ 2 ≤ (εs * sig j) ^ 2 := by rw [mul_pow]; exact h2
      exact (pow_le_pow_iff_left₀ hp (by positivity) (by norm_num)).1 this
  have hchain := schedB1_chain_le_pow (σ := sig) (n := m - 1) hε.le (fun i hi ↦ by grind)
  have hIII : ∀ p j : ℕ, p + 1 ≤ j → j ≤ m → clockQuot sig p j ≤ εs ^ (j - 1 - p) := by
    intro p j hpj hjm
    unfold clockQuot
    rw [div_le_iff₀ (hpos (j - 1) (by omega))]
    have := hchain (j - 1 - p) p (by omega)
    rwa [show p + (j - 1 - p) = j - 1 by omega] at this
  refine ⟨hI, ?_, hIII, ?_, ?_, ?_⟩
  · intro q hq
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, hsig0]
      unfold DesignParams.sigma0
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt P.A0 := Real.sqrt_le_sqrt hA0
    · obtain ⟨hqpos, hqlo, _⟩ := hwin q h0 (by omega)
      have : 1 ≤ sig q ^ 2 :=
        calc (1 : ℝ) ≤ c * T := hTe
          _ ≤ c * N P N1 q ^ beta := mul_le_mul_of_nonneg_left (hNge q h0).2 hc0.le
          _ ≤ sig q ^ 2 := hqlo
      nlinarith
  · intro p n hn
    rcases le_or_gt n p with hnp | hnp
    · rw [Finset.Ioc_eq_empty (by omega)]; simp
    · obtain ⟨d, rfl⟩ : ∃ d, n = p + d := ⟨n - p, by omega⟩
      have hle : ∑ j ∈ Finset.Ioc p (p + d), clockQuot sig p j ≤
          ∑ j ∈ Finset.Ioc p (p + d), εs ^ (j - 1 - p) :=
        Finset.sum_le_sum (fun j hj ↦ by grind)
      rw [schedB1_sum_Ioc_pow] at hle
      have h1 : 0 ≤ 1 - εs := by linarith
      calc (1 - εs) * ∑ j ∈ Finset.Ioc p (p + d), clockQuot sig p j
          ≤ (1 - εs) * ∑ i ∈ Finset.range d, εs ^ i := mul_le_mul_of_nonneg_left hle h1
        _ ≤ 1 := schedB1_geom_range_le εs hε.le d
  · intro q hq
    have h1 : 0 ≤ 1 - εs := by linarith
    have hterm : ∀ p ∈ Finset.range (q + 1), sig p ≤ εs ^ (q - p) * sig q := by
      intro p hp
      have hp' : p ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have := hchain (q - p) p (by omega)
      rwa [show p + (q - p) = q by omega] at this
    constructor
    · have hle : ∑ p ∈ Finset.range (q + 1), sig p ≤
          (∑ i ∈ Finset.range (q + 1), εs ^ i) * sig q := by
        rw [← schedB1_sum_range_pow_reflect, Finset.sum_mul]
        exact Finset.sum_le_sum hterm
      calc (1 - εs) * ∑ p ∈ Finset.range (q + 1), sig p
          ≤ (1 - εs) * ((∑ i ∈ Finset.range (q + 1), εs ^ i) * sig q) :=
            mul_le_mul_of_nonneg_left hle h1
        _ = ((1 - εs) * ∑ i ∈ Finset.range (q + 1), εs ^ i) * sig q := by ring
        _ ≤ 1 * sig q := mul_le_mul_of_nonneg_right (schedB1_geom_range_le εs hε.le _)
            (hpos q (by omega)).le
        _ = sig q := one_mul _
    · have hterm2 : ∀ p ∈ Finset.range (q + 1), sig p ^ 2 ≤ (εs ^ 2) ^ (q - p) * sig q ^ 2 := by
        intro p hp
        have h := hterm p hp
        have hp0 : 0 ≤ sig p := (hpos p (by
          have := Finset.mem_range.1 hp; omega)).le
        calc sig p ^ 2 ≤ (εs ^ (q - p) * sig q) ^ 2 := pow_le_pow_left₀ hp0 h 2
          _ = (εs ^ 2) ^ (q - p) * sig q ^ 2 := by ring
      have h1' : 0 ≤ 1 - εs ^ 2 := by nlinarith
      have hle : ∑ p ∈ Finset.range (q + 1), sig p ^ 2 ≤
          (∑ i ∈ Finset.range (q + 1), (εs ^ 2) ^ i) * sig q ^ 2 := by
        rw [← schedB1_sum_range_pow_reflect, Finset.sum_mul]
        exact Finset.sum_le_sum hterm2
      calc (1 - εs ^ 2) * ∑ p ∈ Finset.range (q + 1), sig p ^ 2
          ≤ (1 - εs ^ 2) * ((∑ i ∈ Finset.range (q + 1), (εs ^ 2) ^ i) * sig q ^ 2) :=
            mul_le_mul_of_nonneg_left hle h1'
        _ = ((1 - εs ^ 2) * ∑ i ∈ Finset.range (q + 1), (εs ^ 2) ^ i) * sig q ^ 2 := by ring
        _ ≤ 1 * sig q ^ 2 := mul_le_mul_of_nonneg_right
            (schedB1_geom_range_le (εs ^ 2) (by positivity) _) (sq_nonneg _)
        _ = sig q ^ 2 := one_mul _
  · intro q hq2 hqm
    have h1 : 0 ≤ 1 - εs := by linarith
    have hle : ∑ p ∈ Finset.range (q - 1), clockQuot sig p q ≤
        ∑ p ∈ Finset.range (q - 1), εs ^ (q - 1 - p) :=
      Finset.sum_le_sum (fun p hp ↦ by grind)
    rw [schedB1_sum_range_pow_reflect_succ] at hle
    calc (1 - εs) * ∑ p ∈ Finset.range (q - 1), clockQuot sig p q
        ≤ (1 - εs) * ∑ i ∈ Finset.Ico 1 (q - 1 + 1), εs ^ i := mul_le_mul_of_nonneg_left hle h1
      _ ≤ εs := schedB1_geom_Ico_le εs hε.le _

/-- Reflection: `Σ_{1 ≤ i ≤ j} ε^{j - i} = Σ_{d < j} ε^d`. -/
private theorem schedB1_sum_Icc_pow_reflect (ε : ℝ) :
    ∀ j : ℕ, ∑ i ∈ Finset.Icc 1 j, ε ^ (j - i) = ∑ d ∈ Finset.range j, ε ^ d := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le j)), Finset.sum_range_succ',
      Nat.sub_self, pow_zero]
    congr 1
    have h1 : ∑ i ∈ Finset.Icc 1 j, ε ^ (j + 1 - i) = ε * ∑ i ∈ Finset.Icc 1 j, ε ^ (j - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have := (Finset.mem_Icc.1 hi).2
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ, mul_comm]
    have h2 : ∑ d ∈ Finset.range j, ε ^ (d + 1) = ε * ∑ d ∈ Finset.range j, ε ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ ↦ ?_)
      rw [pow_succ, mul_comm]
    rw [h1, h2, ih]

/-- `x ≤ (1 + ε) sin x` for `0 < x ≤ ε ≤ 1`. -/
theorem schedB1_le_sin_mul (x ε : ℝ) (hx : 0 < x) (hxe : x ≤ ε) (hε1 : ε ≤ 1) :
    x ≤ (1 + ε) * Real.sin x := by
  have h := Real.sin_gt_sub_cube hx
  have h2 : x ^ 2 ≤ ε := by nlinarith
  nlinarith [mul_pos hx hx, mul_nonneg (sub_nonneg.2 hxe) hx.le]

/-- The growth condition on the log gains gives `2 L' ≤ L` for consecutive stages. -/
private theorem schedB1_logGain_double (P : DesignParams) (hP : P.Admissible) (l : ℕ) (hl : 2 ≤ l)
    (L L' : ℝ) (hL' : 0 ≤ L')
    (h : (5 + beta) * (Q P l : ℝ) * L' ≤ ((Q P (l - 1) : ℝ) / 120 + 5 + beta) * L) :
    2 * L' ≤ L := by
  have hQ : (Q P l : ℝ) = (Q P (l - 1) : ℝ) + 1 := by
    have : Q P l = Q P (l - 1) + 1 := by unfold Q; omega
    rw [this]; push_cast; ring
  have hq : (200 : ℝ) ≤ (Q P (l - 1) : ℝ) := by
    have : 200 ≤ Q P (l - 1) := by have := hP.q0_large; unfold Q; omega
    exact_mod_cast this
  have hb : beta = 1 / 8 := rfl
  have hcoef : 2 * ((Q P (l - 1) : ℝ) / 120 + 5 + beta) ≤ (5 + beta) * (Q P l : ℝ) := by nlinarith
  have : 2 * ((Q P (l - 1) : ℝ) / 120 + 5 + beta) * L' ≤ ((Q P (l - 1) : ℝ) / 120 + 5 + beta) * L :=
    le_trans (mul_le_mul_of_nonneg_right hcoef hL') h
  nlinarith

/-- Beyond some `Nstar`, the clock law with the facts S3 and S5 implies the schedule fact S10. -/
theorem sched_S10_of (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ (sig : ℕ → ℝ) (m : ℕ), SchedClockLaw W P N1 sig (m - 1) →
        SchedS1 εs sig m →
        SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
        SchedS5 W P εs N1 k m →
        sched_S10 εs sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k)
          m := by
  have hε1 : εs ≤ 1 := by linarith
  have hΛ1 : 0 < P.Lambda1 := hP.Lambda1_pos
  have hs0 : 0 < P.sStar := hP.sStar_pos
  have hs1 : P.sStar < 1 := hP.sStar_lt_one
  refine ⟨max 1 (Real.exp ((1 + P.Lambda1) / εs)), ?_⟩
  intro N1 hN1 k _ sig m hclk hS1 hS3 hS5
  have hN1one : 1 ≤ N1 := (le_max_left _ _).trans hN1
  have hlogN1 : (1 + P.Lambda1) / εs ≤ Real.log N1 := by
    have h := (le_max_right _ _).trans hN1
    calc (1 + P.Lambda1) / εs = Real.log (Real.exp ((1 + P.Lambda1) / εs)) := (Real.log_exp _).symm
      _ ≤ Real.log N1 := Real.log_le_log (Real.exp_pos _) h
  set s : ℕ → ℝ := tiltAlong P N1 k sig
  set Γ : ℕ → ℝ := rateAlong P N1 k sig
  set Λ : ℕ → ℝ := steerRateAlong P N1 k
  have hΓi : ∀ i : ℕ, Γ i = sig (i - 1) * Real.sin (s i) := fun i ↦ rfl
  have hs1eq : s 1 = P.sStar := by rfl
  have hs2eq : ∀ i : ℕ, 2 ≤ i →
      s i = logGain P N1 k i * sig (i - 2) / sig (i - 1) := by
    intro i hi
    change stageTilt P i _ _ _ = _
    unfold stageTilt
    rw [ite_eq_right (by omega)]
  have hΛ1eq : Λ 1 = P.Lambda1 := by rfl
  have hΛ2eq : ∀ i : ℕ, 2 ≤ i → Λ i = logGain P N1 k i := by
    intro i hi
    change steerRate P i _ = _
    unfold steerRate
    rw [ite_eq_right (by omega)]
  obtain ⟨hsig0, hwin⟩ := hclk
  have hsig0pos : 0 < sig 0 := by
    rw [hsig0]; unfold DesignParams.sigma0; exact Real.sqrt_pos.2 (by linarith [hP.one_le_A0])
  have hpos : ∀ i : ℕ, i ≤ m - 1 → 0 < sig i := by grind
  obtain ⟨hS3a, -, -⟩ := hS3
  obtain ⟨hS5a, hS5b⟩ := hS5
  obtain ⟨hS1a, -, -, -, -, -⟩ := hS1
  have hsj : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < s j ∧ s j ≤ εs := fun j hj hjm ↦
    ⟨(hS3a j hj hjm).1, (hS3a j hj hjm).2.1⟩
  have hLpos : ∀ l : ℕ, 1 ≤ l → l ≤ m → 0 < logGain P N1 k l := fun l hl hlm ↦ (hS5a l hl hlm).1
  have hLbig : ∀ l : ℕ, 1 ≤ l → l ≤ m → 5 * (1 + P.Lambda1) ≤ εs * logGain P N1 k l := by
    intro l hl hlm
    have h5 := (hS5a l hl hlm).2.2.1
    obtain ⟨_, hNl⟩ := schedB1_N_ge P N1 hN1one l hl
    have hlog : Real.log N1 ≤ Real.log (N P N1 l) := Real.log_le_log (by linarith) hNl
    have : (1 + P.Lambda1) / εs ≤ Real.log (N P N1 l) := hlogN1.trans hlog
    rw [div_le_iff₀ hε] at this
    nlinarith
  have hLdouble : ∀ l : ℕ, 2 ≤ l → l ≤ m → 2 * logGain P N1 k (l - 1) ≤ logGain P N1 k l :=
    fun l hl hlm ↦ schedB1_logGain_double P hP l hl _ _ (hLpos (l - 1) (by omega) (by omega)).le
      (hS5b l hl hlm).2.1
  have hprod : ∀ i : ℕ, 2 ≤ i → i ≤ m → s i * sig (i - 1) = logGain P N1 k i * sig (i - 2) := by
    intro i hi him
    rw [hs2eq i hi]
    field_simp [(hpos (i - 1) (by omega)).ne']
  have hΓle : ∀ i : ℕ, 1 ≤ i → i ≤ m → Γ i ≤ sig (i - 1) * s i := by
    intro i hi him
    rw [hΓi]
    have hsi : 0 < s i := by grind
    exact mul_le_mul_of_nonneg_left (Real.sin_le hsi.le) (hpos (i - 1) (by omega)).le
  have hΓge : ∀ i : ℕ, 2 ≤ i → i ≤ m → sig (i - 1) * s i / 2 ≤ Γ i := by
    intro i hi him
    rw [hΓi]
    obtain ⟨hsi, hsie⟩ := hsj i hi him
    have := @ODE.half_le_sin (s i) hsi.le (hsie.trans hε1)
    have hσ := (hpos (i - 1) (by omega)).le
    calc sig (i - 1) * s i / 2 = sig (i - 1) * (s i / 2) := by ring
      _ ≤ sig (i - 1) * Real.sin (s i) := mul_le_mul_of_nonneg_left this hσ
  have hΓpos : ∀ i : ℕ, 1 ≤ i → i ≤ m → 0 < Γ i := by
    intro i hi him
    rw [hΓi]
    refine mul_pos (hpos (i - 1) (by omega)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · rcases Nat.eq_or_lt_of_le hi with h | h
      · rw [← h, hs1eq]; exact hs0
      · exact (hsj i (by omega) him).1
    · have hπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      rcases Nat.eq_or_lt_of_le hi with h | h
      · rw [← h, hs1eq]; exact hs1.trans hπ
      · exact ((hsj i (by omega) him).2.trans hε1).trans_lt hπ
  have hΛpos : ∀ i : ℕ, 1 ≤ i → i ≤ m → 0 < Λ i := by
    intro i hi him
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [← h, hΛ1eq]; exact hΛ1
    · rw [hΛ2eq i (by omega)]; exact hLpos i hi him
  have hI : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      Γ j ≤ εs * Γ (j + 1) ∧ rateX Γ Λ j ≤ εs * rateX Γ Λ (j + 1) := by
    intro j hj hjm
    have hlow : logGain P N1 k (j + 1) * sig (j - 1) / 2 ≤ Γ (j + 1) := by grind
    have hσp : 0 < sig (j - 1) := hpos (j - 1) (by omega)
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst h
      have hΓ1 : Γ 1 ≤ sig 0 := by
        have := hΓle 1 le_rfl (by omega)
        rw [show (1 : ℕ) - 1 = 0 from rfl, hs1eq] at this
        nlinarith [hsig0pos]
      have hL2 := hLbig 2 (by norm_num) hjm
      have hL2' : 1 ≤ εs * logGain P N1 k 2 := (hS5a 2 (by norm_num) hjm).2.1
      have hL2pos := hLpos 2 (by norm_num) hjm
      rw [show (1 : ℕ) - 1 = 0 from rfl] at hlow
      have hkey : sig 0 ≤ εs * Γ (1 + 1) := by nlinarith [hsig0pos]
      refine ⟨hΓ1.trans hkey, ?_⟩
      unfold rateX
      rw [hΛ1eq, hΛ2eq (1 + 1) (by norm_num)]
      have h1 : P.Lambda1 * Γ 1 ≤ P.Lambda1 * sig 0 := mul_le_mul_of_nonneg_left hΓ1 hΛ1.le
      have h2 : P.Lambda1 * sig 0 ≤ εs * (logGain P N1 k 2 * Γ (1 + 1)) := by
        nlinarith [hsig0pos, mul_pos hsig0pos hΛ1]
      exact h1.trans h2
    · have hj2 : 2 ≤ j := by omega
      have hup : Γ j ≤ logGain P N1 k j * sig (j - 2) := by grind
      have hsep : sig (j - 2) ≤ εs * sig (j - 1) := by grind
      have hLj := hLpos j hj (by omega)
      have hdub : 2 * logGain P N1 k j ≤ logGain P N1 k (j + 1) := by grind
      have hkey : Γ j ≤ εs * Γ (j + 1) := by
        calc Γ j ≤ logGain P N1 k j * sig (j - 2) := hup
          _ ≤ logGain P N1 k j * (εs * sig (j - 1)) := mul_le_mul_of_nonneg_left hsep hLj.le
          _ = εs * (2 * logGain P N1 k j * sig (j - 1) / 2) := by ring
          _ ≤ εs * (logGain P N1 k (j + 1) * sig (j - 1) / 2) := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact mul_le_mul_of_nonneg_right hdub hσp.le
          _ ≤ εs * Γ (j + 1) := mul_le_mul_of_nonneg_left hlow hε.le
      refine ⟨hkey, ?_⟩
      unfold rateX
      rw [hΛ2eq j hj2, hΛ2eq (j + 1) (by omega)]
      have hmono : logGain P N1 k j ≤ logGain P N1 k (j + 1) := by linarith
      have hΓ1pos := (hΓpos (j + 1) (by omega) hjm).le
      calc logGain P N1 k j * Γ j ≤ logGain P N1 k j * (εs * Γ (j + 1)) :=
            mul_le_mul_of_nonneg_left hkey hLj.le
        _ ≤ logGain P N1 k (j + 1) * (εs * Γ (j + 1)) :=
            mul_le_mul_of_nonneg_right hmono (by positivity)
        _ = εs * (logGain P N1 k (j + 1) * Γ (j + 1)) := by ring
  refine ⟨hI, ?_⟩
  intro j hj hjm
  refine ⟨hΓpos j hj hjm, ?_, ?_, ?_⟩
  · unfold rateX; exact mul_pos (hΛpos j hj hjm) (hΓpos j hj hjm)
  · have hchain := schedB1_chain_le_pow (σ := fun i ↦ Γ (i + 1)) (n := j - 1) hε.le
      (fun i hi ↦ (hI (i + 1) (by omega) (by omega)).1)
    have hterm : ∀ i ∈ Finset.Icc 1 j, Γ i ≤ εs ^ (j - i) * Γ j := by
      intro i hi
      obtain ⟨hi1, hij⟩ := Finset.mem_Icc.1 hi
      have h' : Γ (i - 1 + 1) ≤ εs ^ (j - i) * Γ (i - 1 + (j - i) + 1) :=
        hchain (j - i) (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega, show i - 1 + (j - i) + 1 = j by omega] at h'
    have hle : ∑ i ∈ Finset.Icc 1 j, Γ i ≤ (∑ d ∈ Finset.range j, εs ^ d) * Γ j := by
      rw [← schedB1_sum_Icc_pow_reflect, Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have h1 : 0 ≤ 1 - εs := by linarith
    calc (1 - εs) * ∑ i ∈ Finset.Icc 1 j, Γ i ≤ (1 - εs) * ((∑ d ∈ Finset.range j, εs ^ d) * Γ j) :=
          mul_le_mul_of_nonneg_left hle h1
      _ = ((1 - εs) * ∑ d ∈ Finset.range j, εs ^ d) * Γ j := by ring
      _ ≤ 1 * Γ j :=
          mul_le_mul_of_nonneg_right (schedB1_geom_range_le εs hε.le j) (hΓpos j hj hjm).le
      _ = Γ j := one_mul _
  · have hterm : ∀ i ∈ Finset.Icc 2 j, s i * sig (i - 1) ≤ (1 + εs) * Γ i := by
      intro i hi
      obtain ⟨hi2, hij⟩ := Finset.mem_Icc.1 hi
      obtain ⟨hsi, hsie⟩ := hsj i hi2 (by omega)
      rw [hΓi]
      have := schedB1_le_sin_mul (s i) εs hsi hsie hε1
      have hσ := (hpos (i - 1) (by omega)).le
      calc s i * sig (i - 1) = sig (i - 1) * s i := mul_comm _ _
        _ ≤ sig (i - 1) * ((1 + εs) * Real.sin (s i)) := mul_le_mul_of_nonneg_left this hσ
        _ = (1 + εs) * (sig (i - 1) * Real.sin (s i)) := by ring
    have hsub : Finset.Icc 2 j ⊆ Finset.Icc 1 j := Finset.Icc_subset_Icc_left (by norm_num)
    have hle : ∑ i ∈ Finset.Icc 2 j, s i * sig (i - 1) ≤ (1 + εs) * ∑ i ∈ Finset.Icc 1 j, Γ i := by
      calc ∑ i ∈ Finset.Icc 2 j, s i * sig (i - 1) ≤ ∑ i ∈ Finset.Icc 2 j, (1 + εs) * Γ i :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.Icc 1 j, (1 + εs) * Γ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ by
              obtain ⟨hi1, hij⟩ := Finset.mem_Icc.1 hi
              exact mul_nonneg (by linarith) (hΓpos i hi1 (by omega)).le)
        _ = (1 + εs) * ∑ i ∈ Finset.Icc 1 j, Γ i := (Finset.mul_sum _ _ _).symm
    have h1 : 0 ≤ 1 - εs := by linarith
    have hprev : (1 - εs) * ∑ i ∈ Finset.Icc 1 j, Γ i ≤ Γ j := by
      have hchain := schedB1_chain_le_pow (σ := fun i ↦ Γ (i + 1)) (n := j - 1) hε.le
        (fun i hi ↦ (hI (i + 1) (by omega) (by omega)).1)
      have hterm' : ∀ i ∈ Finset.Icc 1 j, Γ i ≤ εs ^ (j - i) * Γ j := by
        intro i hi
        obtain ⟨hi1, hij⟩ := Finset.mem_Icc.1 hi
        have h' : Γ (i - 1 + 1) ≤ εs ^ (j - i) * Γ (i - 1 + (j - i) + 1) :=
          hchain (j - i) (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega, show i - 1 + (j - i) + 1 = j by omega] at h'
      have hle' : ∑ i ∈ Finset.Icc 1 j, Γ i ≤ (∑ d ∈ Finset.range j, εs ^ d) * Γ j := by
        rw [← schedB1_sum_Icc_pow_reflect, Finset.sum_mul]
        exact Finset.sum_le_sum hterm'
      calc (1 - εs) * ∑ i ∈ Finset.Icc 1 j, Γ i
          ≤ (1 - εs) * ((∑ d ∈ Finset.range j, εs ^ d) * Γ j) := mul_le_mul_of_nonneg_left hle' h1
        _ = ((1 - εs) * ∑ d ∈ Finset.range j, εs ^ d) * Γ j := by ring
        _ ≤ 1 * Γ j :=
            mul_le_mul_of_nonneg_right (schedB1_geom_range_le εs hε.le j) (hΓpos j hj hjm).le
        _ = Γ j := one_mul _
    calc (1 - εs) * ∑ i ∈ Finset.Icc 2 j, s i * sig (i - 1)
        ≤ (1 - εs) * ((1 + εs) * ∑ i ∈ Finset.Icc 1 j, Γ i) := mul_le_mul_of_nonneg_left hle h1
      _ = (1 + εs) * ((1 - εs) * ∑ i ∈ Finset.Icc 1 j, Γ i) := by ring
      _ ≤ (1 + εs) * Γ j := mul_le_mul_of_nonneg_left hprev (by linarith)

/-- The tilt of the first stage is `s*`. -/
private theorem sched_S4_tiltAlong_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) :
    tiltAlong P N1 k sig 1 = P.sStar := by rfl

/-- If `s l ≤ r s (l - 1)` with `0 ≤ r ≤ 1/2`, the tail `Σ_{j < l ≤ n} s l` is at most `2 r s j`. -/
private theorem sched_S4_geometric_tail {s : ℕ → ℝ} {r : ℝ} {j m : ℕ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hnn : ∀ l : ℕ, j ≤ l → l ≤ m → 0 ≤ s l)
    (hratio : ∀ l : ℕ, j + 1 ≤ l → l ≤ m → s l ≤ r * s (l - 1)) :
    ∀ n : ℕ, j ≤ n → n ≤ m → (∑ l ∈ Finset.Ioc j n, s l) ≤ 2 * r * s j := by
  have h1r : 0 < 1 - r := by linarith
  set c : ℝ := r / (1 - r) with hc
  have hc0 : 0 ≤ c := div_nonneg hr0 h1r.le
  have hc2 : c ≤ 2 * r := by
    rw [hc, div_le_iff₀ h1r]
    nlinarith
  have key : ∀ n : ℕ, j ≤ n → n ≤ m → (∑ l ∈ Finset.Ioc j n, s l) ≤ c * (s j - s n) := by
    intro n hjn
    induction n, hjn using Nat.le_induction with
    | base => intro _; simp
    | succ n hjn ih =>
      intro hnm
      have hnm' : n ≤ m := (Nat.le_succ n).trans hnm
      rw [Finset.sum_Ioc_succ_top hjn]
      have hih := ih hnm'
      have hrat := hratio (n + 1) (by omega) hnm
      rw [Nat.add_sub_cancel] at hrat
      have hstep : s (n + 1) + c * s (n + 1) ≤ c * s n := by
        have h1 : s (n + 1) + c * s (n + 1) = s (n + 1) / (1 - r) := by grind
        have h2 : c * s n = r * s n / (1 - r) := by ring
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hrat h1r.le
      linarith
  intro n hjn hnm
  have h := key n hjn hnm
  have hsn := hnn n hjn hnm
  have hsj := hnn j le_rfl (hjn.trans hnm)
  nlinarith

/-- Beyond some `Nstar`, the clock law with S3 and S5 implies the schedule fact S4. -/
theorem sched_S4_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ (sig : ℕ → ℝ) (m : ℕ), SchedClockLaw W P N1 sig (m - 1) →
        SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
        SchedS5 W P εs N1 k m →
        SchedS4 εs (tiltAlong P N1 k sig) m := by
  refine ⟨0, fun N1 _ k _ sig m _ h3 h5 ↦ ?_⟩
  obtain ⟨h3a, h3b, -⟩ := h3
  obtain ⟨h5a, -⟩ := h5
  set s := tiltAlong P N1 k sig
  have hs1 : s 1 = P.sStar := sched_S4_tiltAlong_one P N1 k sig
  have hnn : ∀ l : ℕ, 1 ≤ l → l ≤ m → 0 ≤ s l := by
    intro l h1 hlm
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, hs1]; exact hP.sStar_pos.le
    · exact (h3a l (by omega) hlm).1.le
  have hratio : ∀ l : ℕ, 2 ≤ l → l ≤ m → s l ≤ εs / 2 * s (l - 1) := by
    intro l h2 hlm
    rcases eq_or_lt_of_le h2 with h | h
    · subst h
      obtain ⟨hpos, -, -, -, -, hcv, -⟩ := h3a 2 le_rfl hlm
      have hC := hW.Cvth_gt
      change s 2 ≤ εs / 2 * s (2 - 1)
      rw [show (2 : ℕ) - 1 = 1 from rfl, hs1]
      nlinarith
    · obtain ⟨hpos, -, hvp, -⟩ := h3a l (by omega) hlm
      have hdec := h3b l (by omega) hlm
      obtain ⟨-, hL, -⟩ := h5a l (by omega) hlm
      have hL2 : 2 ≤ logGain P N1 k l := by nlinarith
      rw [hvp] at hdec
      nlinarith
  intro j n hj hjn hnm
  have h := sched_S4_geometric_tail (s := s) (r := εs / 2) (j := j) (m := m) (by linarith)
    (by linarith) (fun l hl hlm ↦ hnn l (hj.trans hl) hlm)
    (fun l hl hlm ↦ hratio l (by omega) hlm) n hjn hnm
  linarith

/-- For `j ≥ 2`, `N j = N (j - 1)^{Q j}`. -/
private theorem sched_S7_N_succ (P : DesignParams) (N1 : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    N P N1 j = N P N1 (j - 1) ^ Q P j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  rfl

/-- If `X^8 ≤ N1` with `X ≥ 0`, then `X ≤ N1^β`. -/
private theorem sched_S7_le_rpow_beta {X N1 : ℝ} (hX : 0 ≤ X) (h : X ^ 8 ≤ N1) : X ≤ N1 ^ beta := by
  have h8 : (X ^ 8) ^ beta = X := by
    rw [beta, show (1 : ℝ) / 8 = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hX (by norm_num)
  calc X = (X ^ 8) ^ beta := h8.symm
    _ ≤ N1 ^ beta := Real.rpow_le_rpow (by positivity) h (by rw [beta]; norm_num)

/-- From `a^2 ≤ b ≤ σ^2` with `σ > 0` and `a ≥ 0`, `a ≤ σ`. -/
private theorem sched_S7_sig_ge_of_sq {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (hab : a ^ 2 ≤ b)
    (hb : b ≤ σ ^ 2) : a ≤ σ := by nlinarith

/-- Beyond some `Nstar`, the clock law with S3 and S5 implies the schedule fact S7. -/
theorem sched_S7_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ (sig : ℕ → ℝ) (m : ℕ), SchedClockLaw W P N1 sig (m - 1) →
        SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
        SchedS5 W P εs N1 k m →
        SchedS7 W P εs N1 sig (rateAlong P N1 k sig) m := by
  have hc : 0 < W.cSig := Real.exp_pos _
  have hC : 0 < W.CSig := mul_pos (by linarith [hW.zetaHi_gt]) (Real.exp_pos _)
  have hA0 : 1 ≤ P.A0 := hP.one_le_A0
  set X1 : ℝ := W.CSig / (εs ^ 2 * W.cSig) with hX1
  set X2 : ℝ := P.A0 / (εs ^ 2 * W.cSig) with hX2
  set X3 : ℝ := max (1 / W.cSig) ((P.A0 / εs) ^ 2 / W.cSig)
  set X4 : ℝ := P.A0 ^ 3 / W.cSig with hX4
  have hX1n : 0 ≤ X1 := by positivity
  have hX2n : 0 ≤ X2 := by positivity
  have hX3n : 0 ≤ X3 := le_max_of_le_left (by positivity)
  have hX4n : 0 ≤ X4 := by positivity
  refine ⟨max 1 (max (X1 ^ 8) (max (X2 ^ 8) (max (X3 ^ 8) (X4 ^ 8)))), ?_⟩
  intro N1 hN1 k _ sig m hclk h3 h5
  have hN1one : 1 ≤ N1 := (le_max_left _ _).trans hN1
  have hb1 : X1 ≤ N1 ^ beta :=
    sched_S7_le_rpow_beta hX1n ((le_max_left _ _).trans ((le_max_right _ _).trans hN1))
  have hb2 : X2 ≤ N1 ^ beta :=
    sched_S7_le_rpow_beta hX2n
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN1)))
  have hb3 : X3 ≤ N1 ^ beta :=
    sched_S7_le_rpow_beta hX3n
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN1))))
  have hb4 : X4 ≤ N1 ^ beta :=
    sched_S7_le_rpow_beta hX4n
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN1))))
  obtain ⟨hsig0, hwin⟩ := hclk
  obtain ⟨h3a, -, -⟩ := h3
  obtain ⟨h5a, -⟩ := h5
  have hNge := schedB1_N_ge P N1 hN1one
  have hNbeta : ∀ l : ℕ, 1 ≤ l → N1 ^ beta ≤ N P N1 l ^ beta := fun l hl ↦
    Real.rpow_le_rpow (by linarith) (hNge l hl).2 (by rw [beta]; norm_num)
  have hfloor : ∀ l : ℕ, 1 ≤ l → l ≤ m - 1 → 0 < sig l ∧ W.cSig * N1 ^ beta ≤ sig l ^ 2 := by
    intro l hl hlm
    obtain ⟨hpos, hlo, -⟩ := hwin l hl hlm
    exact ⟨hpos, (mul_le_mul_of_nonneg_left (hNbeta l hl) hc.le).trans hlo⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj _
    obtain ⟨hone, _⟩ := hNge (j - 1) (by omega)
    have hnn : 0 ≤ N P N1 (j - 1) := zero_le_one.trans hone
    have hQ : 2 ≤ Q P j := by unfold Q; omega
    have hsq : N P N1 (j - 1) ^ beta * N P N1 (j - 1) ^ beta ≤ N P N1 j ^ beta := by
      rw [sched_S7_N_succ P N1 j hj, ← Real.mul_rpow hnn hnn, ← pow_two]
      exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hone hQ) (by rw [beta]; norm_num)
    have hx : X1 ≤ N P N1 (j - 1) ^ beta := hb1.trans (hNbeta (j - 1) (by omega))
    have hpos : 0 ≤ N P N1 (j - 1) ^ beta := Real.rpow_nonneg hnn _
    have hX1eq : εs ^ 2 * W.cSig * X1 = W.CSig := by
      rw [hX1]; field_simp
    calc W.CSig * N P N1 (j - 1) ^ beta = εs ^ 2 * W.cSig * X1 * N P N1 (j - 1) ^ beta := by
          rw [hX1eq]
      _ ≤ εs ^ 2 * W.cSig * N P N1 (j - 1) ^ beta * N P N1 (j - 1) ^ beta := by
          have := mul_le_mul_of_nonneg_right hx hpos
          have h0 : 0 ≤ εs ^ 2 * W.cSig := by positivity
          nlinarith
      _ ≤ εs ^ 2 * (W.cSig * N P N1 j ^ beta) := by
          have h0 : 0 ≤ εs ^ 2 * W.cSig := by positivity
          nlinarith
  · intro hm
    obtain ⟨-, hlo⟩ := hfloor 1 le_rfl (by omega)
    have hX2eq : εs ^ 2 * (W.cSig * X2) = P.A0 := by
      rw [hX2]; field_simp
    have : W.cSig * X2 ≤ sig 1 ^ 2 := (mul_le_mul_of_nonneg_left hb2 hc.le).trans hlo
    nlinarith
  · intro l hl hlm
    obtain ⟨hspos, hsle, -⟩ := h3a l hl hlm
    obtain ⟨-, hL, -⟩ := h5a l (by omega) hlm
    have hL2 : 2 ≤ logGain P N1 k l := by nlinarith
    obtain ⟨hσpos, hσlo⟩ := hfloor (l - 1) (by omega) (by omega)
    have hX3b : (P.A0 / εs) ^ 2 / W.cSig ≤ N1 ^ beta := (le_max_right _ _).trans hb3
    have hσ1 : P.A0 / εs ≤ sig (l - 1) := by
      refine sched_S7_sig_ge_of_sq hσpos (by positivity) ?_ hσlo
      have := mul_le_mul_of_nonneg_left hX3b hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hσ2 : 1 ≤ sig (l - 2) := by
      rcases eq_or_lt_of_le hl with h | h
      · subst h
        show 1 ≤ sig (2 - 2)
        rw [show (2 : ℕ) - 2 = 0 from rfl, hsig0, DesignParams.sigma0]
        exact Real.one_le_sqrt.2 hA0
      · obtain ⟨hp, hlo2⟩ := hfloor (l - 2) (by omega) (by omega)
        have hX3a : 1 / W.cSig ≤ N1 ^ beta := (le_max_left _ _).trans hb3
        refine sched_S7_sig_ge_of_sq hp zero_le_one ?_ hlo2
        have := mul_le_mul_of_nonneg_left hX3a hc.le
        rw [mul_one_div_cancel hc.ne'] at this
        simpa using this
    have hl1 : ¬ (l ≤ 1) := by omega
    have hU : TimeRegularity.unitU sig (rateAlong P N1 k sig) l =
        sig (l - 1) * (sig (l - 1) * Real.sin (tiltAlong P N1 k sig l)) := by
      simp [TimeRegularity.unitU, rateAlong, stageRate, tiltAlong]
    have hsdef : tiltAlong P N1 k sig l = logGain P N1 k l * sig (l - 2) / sig (l - 1) := by
      simp [tiltAlong, stageTilt, hl1]
    have hsin : 2 / Real.pi * tiltAlong P N1 k sig l ≤ Real.sin (tiltAlong P N1 k sig l) :=
      Real.mul_le_sin hspos.le (by linarith [Real.pi_gt_three])
    rw [hU]
    have hprod : 2 / Real.pi * (logGain P N1 k l * sig (l - 2)) ≤
        sig (l - 1) * Real.sin (tiltAlong P N1 k sig l) := by
      have h1 := mul_le_mul_of_nonneg_left hsin hσpos.le
      have h2 : sig (l - 1) * (2 / Real.pi * tiltAlong P N1 k sig l) =
          2 / Real.pi * (logGain P N1 k l * sig (l - 2)) := by
        rw [hsdef]
        field_simp
      linarith [h1, h2]
    have hLσ : 2 ≤ logGain P N1 k l * sig (l - 2) := by nlinarith
    have hpi : 1 ≤ 2 / Real.pi * 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    have hinner : 1 ≤ sig (l - 1) * Real.sin (tiltAlong P N1 k sig l) := by
      have : 2 / Real.pi * 2 ≤ 2 / Real.pi * (logGain P N1 k l * sig (l - 2)) :=
        mul_le_mul_of_nonneg_left hLσ (by positivity)
      linarith
    have hfin : P.A0 / εs ≤ sig (l - 1) * (sig (l - 1) * Real.sin (tiltAlong P N1 k sig l)) := by
      have := mul_le_mul hσ1 hinner zero_le_one hσpos.le
      simpa using this
    rw [div_le_iff₀ hε] at hfin
    linarith
  · intro _
    have hN1eq : N P N1 1 = N1 := rfl
    rw [hN1eq]
    constructor
    · have hX2eq : εs ^ 2 * (W.cSig * X2) = P.A0 := by
        rw [hX2]; field_simp
      calc P.A0 = εs ^ 2 * (W.cSig * X2) := hX2eq.symm
        _ ≤ εs ^ 2 * (W.cSig * N1 ^ beta) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hc.le) (by positivity)
    · have hX4eq : W.cSig * X4 = P.A0 ^ 3 := by
        rw [hX4]; field_simp
      calc P.A0 ^ 3 = W.cSig * X4 := hX4eq.symm
        _ ≤ W.cSig * N1 ^ beta := mul_le_mul_of_nonneg_left hb4 hc.le

open AffineCore TimeRegularity

/-- For `N1 ≥ 1`, `log N1 ≤ logGain j` for every `j ≥ 1`. -/
private theorem sched_S13_log_le_logGain (P : DesignParams) {N1 : ℝ} (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) : Real.log N1 ≤ logGain P N1 k j := by
  have hN : N1 ≤ N P N1 j := Construction.Cascade.OrderChoice.N1_le_N P hN1 hj
  have hlog : Real.log N1 ≤ Real.log (N P N1 j) :=
    Real.log_le_log (lt_of_lt_of_le one_pos hN1) hN
  have hlog0 : 0 ≤ Real.log (N P N1 j) := Real.log_nonneg (hN1.trans hN)
  have hcoef : (1 : ℝ) ≤ (k j : ℝ) + 5 + beta := by
    have : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
    unfold beta
    linarith
  unfold logGain
  calc Real.log N1 ≤ Real.log (N P N1 j) := hlog
    _ = 1 * Real.log (N P N1 j) := (one_mul _).symm
    _ ≤ ((k j : ℝ) + 5 + beta) * Real.log (N P N1 j) := mul_le_mul_of_nonneg_right hcoef hlog0

/-- For `j ≥ 2`, the steer weight is `logGain j (logGain j sig (j - 2) / sig (j - 1))`. -/
private theorem sched_S13_steerWeight_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ)
    {j : ℕ} (hj : 2 ≤ j) :
    steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) j =
      logGain P N1 k j * (logGain P N1 k j * sig (j - 2) / sig (j - 1)) := by
  have hjle : ¬ (j ≤ 1) := by omega
  simp [steerWeight, tiltAmpAlong, tiltAmplitude, stageTilt, hjle]

/-- Under the clock law and S1, the scales increase up to stage `m - 2`. -/
private theorem sched_S13_sig_mono {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {sig : ℕ → ℝ}
    {m : ℕ} (hε2 : εs ≤ 1 / 2) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS1 : SchedS1 εs sig m) :
    ∀ q : ℕ, q + 2 ≤ m → ∀ p : ℕ, p ≤ q → sig p ≤ sig q := by
  intro q
  induction q with
  | zero =>
    intro _ p hp
    have : p = 0 := by omega
    subst this
    exact le_rfl
  | succ q ih =>
    intro hq p hp
    rcases Nat.lt_or_ge p (q + 1) with hlt | hge
    · have hpq : sig p ≤ sig q := ih (by omega) p (by omega)
      have hstep := (hS1.1 (q + 1) (by omega) (by omega)).2
      have hpos : 0 < sig (q + 1) := (hclk.2 (q + 1) (by omega) (by omega)).1
      have : sig (q + 1 - 1) = sig q := by simp
      rw [this] at hstep
      have : εs * sig (q + 1) ≤ sig (q + 1) := by nlinarith
      exact hpq.trans (hstep.trans this)
    · have : p = q + 1 := by omega
      subst this
      exact le_rfl

/-- Beyond some `Nstar`, the clock law with S1 implies the schedule fact S13. -/
theorem sched_S13_of (W : StageWindows) (P : DesignParams)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
      ∀ (sig : ℕ → ℝ) (m : ℕ), SchedClockLaw W P N1 sig (m - 1) → SchedS1 εs sig m →
        sched_S13 P εs N1 k sig (tiltAmpAlong P N1 k sig) m := by
  refine ⟨max 1 (Real.exp εs⁻¹), ?_⟩
  intro N1 hN1 k _hk sig m hclk hS1 j hj2 hjm
  have hN1' : 1 ≤ N1 := (le_max_left _ _).trans hN1
  have hlogN1 : εs⁻¹ ≤ Real.log N1 := by
    have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hN1)
    rwa [Real.log_exp] at h
  set Lj : ℝ := logGain P N1 k j with hLj
  have hL : εs⁻¹ ≤ Lj := hlogN1.trans (sched_S13_log_le_logGain P hN1' k (by omega))
  have hinv : 2 ≤ εs⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hL1 : 1 ≤ Lj := by linarith
  have hεL : 1 ≤ εs * Lj ^ 2 := by
    have h1 : 1 ≤ εs * Lj := by
      have := mul_le_mul_of_nonneg_left hL hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at this
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (εs * Lj) * Lj := mul_le_mul h1 hL1 zero_le_one (zero_le_one.trans h1)
      _ = εs * Lj ^ 2 := by ring
  have hbpos : 0 < sig (j - 1) := (hclk.2 (j - 1) (by omega) (by omega)).1
  have hsw := sched_S13_steerWeight_eq P N1 k sig hj2
  refine ⟨?_, ?_⟩
  · rw [hsw]
    field_simp
    rw [hLj]
    ring
  · intro p hpj
    rw [hsw]
    have hrhs : εs * (Lj * (Lj * sig (j - 2) / sig (j - 1))) =
        (εs * Lj ^ 2 * sig (j - 2)) / sig (j - 1) := by ring
    rw [hrhs]
    unfold clockQuot
    apply div_le_div_of_nonneg_right _ hbpos.le
    have hmono : sig p ≤ sig (j - 2) :=
      sched_S13_sig_mono hε2 hclk hS1 (j - 2) (by omega) p (by omega)
    have hnonneg : 0 ≤ sig (j - 2) := by
      rcases Nat.lt_or_ge (j - 2) 1 with h0 | h1
      · have : j - 2 = 0 := by omega
        rw [this, hclk.1]
        exact Real.sqrt_nonneg _
      · exact (hclk.2 (j - 2) h1 (by omega)).1.le
    calc sig p ≤ sig (j - 2) := hmono
      _ = 1 * sig (j - 2) := (one_mul _).symm
      _ ≤ εs * Lj ^ 2 * sig (j - 2) := mul_le_mul_of_nonneg_right hεL hnonneg

end ScheduleItemsS1
end StageAux
end Skeleton
end AffineCore
