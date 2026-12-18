/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Threshold
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# A threshold on the first frequency exists

For valid windows, an admissible design, every `ε > 0` and every master sequence `K` there is a
threshold `N_*` such that `Largeness W P ε N₁ K` holds for every `N₁ ≥ N_*`
(`ThresholdExists.proof`). Each clause of `Largeness` compares a quantity built from the letters
with a function of `N₁` that tends to infinity, either at the first stage or along the whole tower
`N_{m+2} = N_{m+1}^(Q_{m+2})`. The proof turns each clause into a statement that holds eventually
along `atTop` and intersects them, so `N_*` is never computed.

The helpers reduce the tower clauses (`StagesSq`, `StagesLog`, `StagesGauge`, `StagesCell`, the
level gain, the letter and clock envelopes) to finitely many conditions on `N₁` alone.
-/

public section

noncomputable section
open Real Set Filter Topology Asymptotics

namespace AffineCore.Interface.ThresholdExists

open AffineCore

/-- For an admissible design, every tower exponent `Q_m = q₀ + m` is at least `2`. -/
private theorem two_le_Q {P : DesignParams} (hP : P.Admissible) (m : ℕ) :
    (2 : ℝ) ≤ (Q P m : ℝ) := by
  have h : 200 ≤ P.q0 := hP.q0_large
  have : (200 : ℝ) ≤ (P.q0 : ℝ) := by exact_mod_cast h
  simp only [Q, Nat.cast_add]
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- For an admissible design, every `Q_m` is at least `200`. -/
private theorem twoHundred_le_Q {P : DesignParams} (hP : P.Admissible) (m : ℕ) :
    (200 : ℝ) ≤ (Q P m : ℝ) := by
  have h : 200 ≤ P.q0 := hP.q0_large
  have : (200 : ℝ) ≤ (P.q0 : ℝ) := by exact_mod_cast h
  simp only [Q, Nat.cast_add]
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- For an admissible design, every `Q_m` is positive. -/
private theorem Q_pos {P : DesignParams} (hP : P.Admissible) (m : ℕ) :
    (0 : ℝ) < (Q P m : ℝ) :=
  lt_of_lt_of_le (by norm_num) (two_le_Q hP m)

/-- The exponents step by one: `Q_{m+1} = Q_m + 1`. -/
private theorem Q_succ (P : DesignParams) (m : ℕ) : (Q P (m + 1) : ℝ) =
    (Q P m : ℝ) + 1 := by
  simp only [Q, Nat.cast_add, Nat.cast_one]; ring

/-- For an admissible design, the base frequency `N₀` is at least `1`. -/
private theorem one_le_N0 {P : DesignParams} (hP : P.Admissible) : (1 : ℝ) ≤ P.N0 := by
  have hA : (0 : ℝ) < Real.sqrt P.A0 / 2 := by
    have := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hP.one_le_A0)
    linarith
  have h : 1 ≤ datumN0 P.A0 := Nat.one_le_ceil_iff.mpr hA
  change (1 : ℝ) ≤ (datumN0 P.A0 : ℝ)
  exact_mod_cast h

/-- For `log N₁ ≥ 1`, every `log N_{j+1}` is at least `1` and at least `log N₁`. -/
private theorem log_N_ge {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hy : 1 ≤ Real.log N1) :
    ∀ j : ℕ, 1 ≤ Real.log (N P N1 (j + 1)) ∧ Real.log N1 ≤ Real.log (N P N1 (j + 1)) := by
  intro j
  induction j with
  | zero => exact ⟨hy, le_rfl⟩
  | succ k ih =>
    rw [Skeleton.StageAux.ScheduleAux.log_N_add_two]
    have hQ := two_le_Q hP (k + 2)
    constructor <;> nlinarith [ih.1, ih.2]

/-- For `log N₁ ≥ 1`, every stage has `m² ≤ log N_m`. -/
private theorem stagesSq_of {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hy : 1 ≤ Real.log N1) :
    StagesSq P N1 := by
  have key : ∀ j : ℕ, ((j : ℝ) + 1) ^ 2 ≤ Real.log (N P N1 (j + 1)) := by
    intro j
    induction j with
    | zero => rw [zero_add, Construction.Cascade.OrderChoice.N_one]; simpa using hy
    | succ k ih =>
      rw [Skeleton.StageAux.ScheduleAux.log_N_add_two]
      have hQ := twoHundred_le_Q hP (k + 2)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith [ih, hQ, hk]
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simpa using key j

/-- If `10 log Q₂ ≤ log N₁ - 10 log log N₁`, then `(log N_m)^10 ≤ N_{m-1}` along the tower. -/
private theorem stagesLog_of {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (h1 : 1 < N1)
    (hy : 1 ≤ Real.log N1)
    (h7 : 10 * Real.log (Q P 2 : ℝ) ≤ Real.log N1 - 10 * Real.log (Real.log N1)) :
    StagesLog P N1 := by
  have key : ∀ j : ℕ, Real.log (N P N1 (j + 2)) ^ 10 ≤ N P N1 (j + 1) := by
    intro j
    induction j with
    | zero =>
      rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, Construction.Cascade.OrderChoice.N_one]
      have hQ := Q_pos hP 2
      have hy0 : 0 < Real.log N1 := by linarith
      have hpos : 0 < (Q P 2 : ℝ) * Real.log N1 := mul_pos hQ hy0
      rw [← Real.log_le_log_iff (pow_pos hpos 10) (by linarith), Real.log_pow,
        Real.log_mul hQ.ne' hy0.ne']
      push_cast
      linarith
    | succ k ih =>
      rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, Skeleton.StageAux.ScheduleAux.log_N_add_two,
          Construction.Cascade.OrderChoice.N_succ_succ]
      change ((Q P (k + 3) : ℝ) * ((Q P (k + 2) : ℝ) * Real.log (N P N1 (k + 1)))) ^ 10
        ≤ N P N1 (k + 1) ^ Q P (k + 2)
      set a : ℝ := (Q P (k + 2) : ℝ) * Real.log (N P N1 (k + 1)) with ha
      have hL := (log_N_ge hP hy k).1
      have hQ2 := two_le_Q hP (k + 2)
      have hQa : (Q P (k + 2) : ℝ) ≤ a := by nlinarith
      have ha1 : 1 ≤ a := by linarith
      have hQ3 : (Q P (k + 3) : ℝ) ≤ a ^ 2 := by
        rw [show k + 3 = (k + 2) + 1 from rfl, Q_succ]; nlinarith
      calc ((Q P (k + 3) : ℝ) * a) ^ 10 ≤ (a ^ 2 * a) ^ 10 := by
            gcongr
        _ = a ^ 30 := by ring
        _ ≤ a ^ (10 * Q P (k + 2)) := by
            apply pow_le_pow_right₀ ha1
            have : 200 ≤ P.q0 := hP.q0_large
            unfold Q; omega
        _ = (a ^ 10) ^ Q P (k + 2) := by rw [pow_mul]
        _ ≤ N P N1 (k + 1) ^ Q P (k + 2) := by
            gcongr
            rw [ha, ← Skeleton.StageAux.ScheduleAux.log_N_add_two]
            exact ih
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  simpa using key j

/-- The gauge `Π_{j+1}` is nonnegative. -/
private theorem gaugePi_nonneg (P : DesignParams) (N1 : ℝ) (j : ℕ) :
    0 ≤ gaugePi P N1 (j + 1) := by
  change 0 ≤ N P N1 j ^ 4 * Real.log (N P N1 (j + 1)) ^ 10
  positivity

/-- The real power `x^5` agrees with the natural power. -/
private theorem rpow_five (x : ℝ) : x ^ (5 : ℝ) = x ^ 5 := by norm_num

/-- From `StagesLog` and a first-stage condition on `log N₀`, every gauge satisfies
`Π_m ≤ N_m^(5/Q_m)`. -/
private theorem stagesGauge_of {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (h1 : 1 < N1)
    (hy : 1 ≤ Real.log N1)
    (h7 : 4 * Real.log P.N0 ≤ 5 * Real.log N1 / (Q P 1 : ℝ) - 10 * Real.log (Real.log N1))
    (hlog : StagesLog P N1) : StagesGauge P N1 := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  cases j with
  | zero =>
    change P.N0 ^ 4 * Real.log N1 ^ 10 ≤ N1 ^ ((5 : ℝ) / (Q P 1 : ℝ))
    have hN0 := one_le_N0 hP
    have hQ := Q_pos hP 1
    have hN1 : 0 < N1 := by linarith
    have hL : 0 < P.N0 ^ 4 * Real.log N1 ^ 10 := by positivity
    rw [← Real.log_le_log_iff hL (Real.rpow_pos_of_pos hN1 _),
        Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow hN1]
    push_cast
    have : (5 : ℝ) / (Q P 1 : ℝ) * Real.log N1 = 5 * Real.log N1 / (Q P 1 : ℝ) := by ring
    linarith
  | succ k =>
    change N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10 ≤
        N P N1 (k + 2) ^ ((5 : ℝ) / (Q P (k + 2) : ℝ))
    have hl : Real.log (N P N1 (k + 2)) ^ 10 ≤ N P N1 (k + 1) := by
      simpa using hlog (k + 2) (by omega)
    have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k
    have hQ := Q_pos hP (k + 2)
    have e : (Q P (k + 2) : ℝ) * ((5 : ℝ) / (Q P (k + 2) : ℝ)) = 5 := by field_simp
    conv_rhs => rw [Construction.Cascade.OrderChoice.N_succ_succ,
        ← Real.rpow_natCast (N P N1 (k + 1)) (Q P (k + 2)),
      ← Real.rpow_mul (by linarith), e, rpow_five]
    calc N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10
        ≤ N P N1 (k + 1) ^ 4 * N P N1 (k + 1) := by gcongr
      _ = N P N1 (k + 1) ^ 5 := by ring

/-- If `C_cell ≤ s₀ (log N₁)^10`, then every inverse core size satisfies `ℓ_m⁻¹ ≤ Π_m`. -/
private theorem stagesCell_of {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (h1 : 1 < N1)
    (hy : 1 ≤ Real.log N1) (h5 : P.Cell ≤ P.s0 * Real.log N1 ^ 10) : StagesCell P N1 := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  cases j with
  | zero =>
    change (P.s0 / (P.Cell * P.N0))⁻¹ ≤ P.N0 ^ 4 * Real.log N1 ^ 10
    have hN0 := one_le_N0 hP
    have hs := hP.s0_pos
    have hN04 : P.N0 ≤ P.N0 ^ 4 := le_self_pow₀ hN0 (by norm_num)
    rw [inv_div, div_le_iff₀ hs]
    calc P.Cell * P.N0 ≤ (P.s0 * Real.log N1 ^ 10) * P.N0 ^ 4 := by
          apply mul_le_mul h5 hN04 (by linarith) (by positivity)
      _ = P.N0 ^ 4 * Real.log N1 ^ 10 * P.s0 := by ring
  | succ k =>
    change (N P N1 (k + 1) ^ (-(3 : ℝ)))⁻¹ ≤ N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10
    have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k
    have hL := (log_N_ge hP hy (k + 1)).1
    rw [Real.rpow_neg (by linarith), inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    calc N P N1 (k + 1) ^ 3 = N P N1 (k + 1) ^ 3 * 1 := by ring
      _ ≤ N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10 :=
          mul_le_mul (pow_le_pow_right₀ hx.le (by norm_num)) (one_le_pow₀ hL) zero_le_one
            (by positivity)

/-- From `StagesGauge`, every level gain `Π_m^5 N_m^(-7/8)` is at most `N₁^(-3/4)`. -/
private theorem levelGain_le {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (h1 : 1 < N1)
    (hg : StagesGauge P N1) (j : ℕ) :
    levelGain P N1 (j + 1) ≤ N1 ^ (-(3 / 4 : ℝ)) := by
  have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 j
  have hx0 : 0 < N P N1 (j + 1) := by linarith
  have hPi := gaugePi_nonneg P N1 j
  have hgj : gaugePi P N1 (j + 1) ≤ N P N1 (j + 1) ^ ((5 : ℝ) / (Q P (j + 1) : ℝ)) :=
    hg (j + 1) (by omega)
  have hQ := twoHundred_le_Q hP (j + 1)
  have hQ0 := Q_pos hP (j + 1)
  have hexp : (5 : ℝ) / (Q P (j + 1) : ℝ) * (5 : ℕ) ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ0]
    push_cast
    linarith
  have h5 : gaugePi P N1 (j + 1) ^ 5 ≤ N P N1 (j + 1) ^ (1 / 8 : ℝ) :=
    calc gaugePi P N1 (j + 1) ^ 5 ≤ (N P N1 (j + 1) ^ ((5 : ℝ) / (Q P (j + 1) : ℝ))) ^ 5 := by
          gcongr
      _ = N P N1 (j + 1) ^ ((5 : ℝ) / (Q P (j + 1) : ℝ) * (5 : ℕ)) :=
          (Real.rpow_mul_natCast hx0.le _ 5).symm
      _ ≤ N P N1 (j + 1) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hexp
  change gaugePi P N1 (j + 1) ^ 5 * N P N1 (j + 1) ^ (-(7 / 8 : ℝ)) ≤ N1 ^ (-(3 / 4 : ℝ))
  calc gaugePi P N1 (j + 1) ^ 5 * N P N1 (j + 1) ^ (-(7 / 8 : ℝ))
      ≤ N P N1 (j + 1) ^ (1 / 8 : ℝ) * N P N1 (j + 1) ^ (-(7 / 8 : ℝ)) := by
        gcongr
    _ = N P N1 (j + 1) ^ (-(3 / 4 : ℝ)) := by cas
    _ ≤ N1 ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith)
          (Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 j)) (by norm_num)

/-- Eventually `c log y ≤ ε y`, for `ε > 0`. -/
private theorem eventually_mul_log_le (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, c * Real.log y ≤ ε * y := by
  have h := Real.isLittleO_log_id_atTop.const_mul_left c
  filter_upwards [h.bound hε, eventually_ge_atTop 0] with y hy hy0
  calc c * Real.log y ≤ ‖c * Real.log y‖ := Real.le_norm_self _
    _ ≤ ε * ‖id y‖ := hy
    _ = ε * y := by rw [id, Real.norm_eq_abs, abs_of_nonneg hy0]

/-- Eventually `c ≤ a y^n`, for `a > 0` and `n ≠ 0`. -/
private theorem eventually_le_mul_pow (c a : ℝ) (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ y : ℝ in atTop, c ≤ a * y ^ n :=
  ((tendsto_pow_atTop hn).const_mul_atTop ha).eventually_ge_atTop c

/-- Eventually `a x^e < c`, for `e < 0` and `c > 0`. -/
private theorem eventually_mul_rpow_lt (a e c : ℝ) (he : e < 0) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, a * x ^ e < c := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ e) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := -e) (by linarith)
    simpa using this
  have h : Tendsto (fun x : ℝ ↦ a * x ^ e) atTop (𝓝 (a * 0)) := h0.const_mul a
  rw [mul_zero] at h
  exact Filter.Tendsto.eventually_lt_const hc h

/-- The real power `x^4` agrees with the natural power. -/
private theorem rpow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by norm_num

/-- If `C_Σ N₀^β ≤ N₀^4 (log N₁)^10` and `C_Σ ≤ N₁^(4-β)`, then `C_Σ N_{m-1}^β ≤ Π_m` at every
stage. -/
private theorem lettersA_of {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ}
    (h1 : 1 < N1) (hy : 1 ≤ Real.log N1)
    (hA1 : W.CSig * P.N0 ^ beta ≤ P.N0 ^ 4 * Real.log N1 ^ 10)
    (hA2 : W.CSig ≤ N1 ^ (4 - beta)) :
    ∀ m : ℕ, 1 ≤ m → W.CSig * N P N1 (m - 1) ^ beta ≤ gaugePi P N1 m := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  cases j with
  | zero => exact hA1
  | succ k =>
    change W.CSig * N P N1 (k + 1) ^ beta ≤ N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10
    have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k
    have hx0 : 0 < N P N1 (k + 1) := by linarith
    have hx1 := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 k)
    have hL := (log_N_ge hP hy (k + 1)).1
    have hb : 0 ≤ 4 - beta := by unfold beta; norm_num
    have hβ : 0 ≤ N P N1 (k + 1) ^ beta := Real.rpow_nonneg hx0.le _
    calc W.CSig * N P N1 (k + 1) ^ beta ≤ N1 ^ (4 - beta) * N P N1 (k + 1) ^ beta :=
          mul_le_mul_of_nonneg_right hA2 hβ
      _ ≤ N P N1 (k + 1) ^ (4 - beta) * N P N1 (k + 1) ^ beta :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hx1 hb) hβ
      _ = N P N1 (k + 1) ^ 4 * 1 := by cas
      _ ≤ N P N1 (k + 1) ^ 4 * Real.log (N P N1 (k + 2)) ^ 10 := by
          gcongr
          exact one_le_pow₀ hL

/-- If `c ≤ N₁^(4-e)` with `e ≤ 4`, then `c N_{j+1}^e ≤ Π_{j+2}`, since the gauge contains
`N_{j+1}^4`. -/
private theorem const_rpow_le_gaugePi {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (h1 : 1 < N1) (hy : 1 ≤ Real.log N1) {c e : ℝ} (he4 : e ≤ 4)
    (hc : c ≤ N1 ^ (4 - e)) (j : ℕ) :
    c * N P N1 (j + 1) ^ e ≤ gaugePi P N1 (j + 2) := by
  change c * N P N1 (j + 1) ^ e ≤ N P N1 (j + 1) ^ 4 * Real.log (N P N1 (j + 2)) ^ 10
  have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 j
  have hx0 : 0 < N P N1 (j + 1) := by linarith
  have hx1 := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 j)
  have hL := (log_N_ge hP hy (j + 1)).1
  have hβ : 0 ≤ N P N1 (j + 1) ^ e := Real.rpow_nonneg hx0.le _
  calc c * N P N1 (j + 1) ^ e ≤ N1 ^ (4 - e) * N P N1 (j + 1) ^ e :=
        mul_le_mul_of_nonneg_right hc hβ
    _ ≤ N P N1 (j + 1) ^ (4 - e) * N P N1 (j + 1) ^ e :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hx1 (by linarith)) hβ
    _ = N P N1 (j + 1) ^ 4 * 1 := by cas
    _ ≤ N P N1 (j + 1) ^ 4 * Real.log (N P N1 (j + 2)) ^ 10 := by
        gcongr
        exact one_le_pow₀ hL

/-- If `a ≤ d N₁` with `16 e ≥ 1`, then `a N_{j+1}^e ≤ d N_{j+2}^e`, one stage of the tower
absorbing the constant. -/
private theorem const_rpow_le_next {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (h1 : 1 < N1) {a d e : ℝ} (hd : 0 < d) (he : 1 ≤ 16 * e)
    (hB : a ≤ d * N1) (j : ℕ) :
    a * N P N1 (j + 1) ^ e ≤ d * N P N1 (j + 2) ^ e := by
  have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 j
  have hx0 : 0 < N P N1 (j + 1) := by linarith
  have hx1 := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 j)
  have hβ : 0 ≤ N P N1 (j + 1) ^ e := Real.rpow_nonneg hx0.le _
  have hQ := twoHundred_le_Q hP (j + 2)
  have hexp : e + 1 ≤ (Q P (j + 2) : ℝ) * e := by nlinarith
  calc a * N P N1 (j + 1) ^ e ≤ d * N1 * N P N1 (j + 1) ^ e := mul_le_mul_of_nonneg_right hB hβ
    _ ≤ d * N P N1 (j + 1) * N P N1 (j + 1) ^ e := by gcongr
    _ = d * N P N1 (j + 1) ^ (e + 1) := by rw [Real.rpow_add_one hx0.ne']; ring
    _ ≤ d * N P N1 (j + 1) ^ ((Q P (j + 2) : ℝ) * e) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hexp) hd.le
    _ = d * N P N1 (j + 2) ^ e := by
        rw [Construction.Cascade.OrderChoice.N_succ_succ,
            ← Real.rpow_natCast (N P N1 (j + 1)) (Q P (j + 2)),
          ← Real.rpow_mul hx0.le]

/-- The clock envelope of stage `0` is `σ₀`. -/
private theorem cascadeClockEnv_zero (W : StageWindows) (P : DesignParams) (N1 : ℝ) :
    Cascade.cascadeClockEnv W P N1 0 = P.sigma0 := by rfl

/-- The clock envelope of stage `j + 1` is `√C_Σ N_{j+1}^(β/2)`. -/
private theorem cascadeClockEnv_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (j : ℕ) :
    Cascade.cascadeClockEnv W P N1 (j + 1) = Real.sqrt W.CSig * N P N1 (j + 1) ^ (beta / 2) := by
  rfl

/-- Every gauge `Π_{j+1}` is at least `1`, and `Π_{j+2} ≥ N₁^4`. -/
private theorem gaugePi_ge {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (h1 : 1 < N1)
    (hy : 1 ≤ Real.log N1) (j : ℕ) :
    1 ≤ gaugePi P N1 (j + 1) ∧ N1 ^ 4 ≤ gaugePi P N1 (j + 2) := by
  have hL := (log_N_ge hP hy j).1
  have hL2 := (log_N_ge hP hy (j + 1)).1
  constructor
  · change 1 ≤ N P N1 j ^ 4 * Real.log (N P N1 (j + 1)) ^ 10
    have hN : 1 ≤ N P N1 j := by
      cases j with
      | zero => exact one_le_N0 hP
      | succ k => exact (Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k).le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) (one_le_pow₀ hL)
  · change N1 ^ 4 ≤ N P N1 (j + 1) ^ 4 * Real.log (N P N1 (j + 2)) ^ 10
    have hx1 := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 j)
    calc N1 ^ 4 = N1 ^ 4 * 1 := by ring
      _ ≤ N P N1 (j + 1) ^ 4 * Real.log (N P N1 (j + 2)) ^ 10 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hx1 4) (one_le_pow₀ hL2) zero_le_one
            (by positivity)

/-- For `x ≥ 1` with `x^(1/10) ≥ 100/3`, `3 (log x)² ≤ x^(7/10)`. -/
private theorem log_sq_le_rpow {x : ℝ} (hx : 1 ≤ x)
    (hb : (100 : ℝ) / 3 ≤ x ^ ((1 : ℝ) / 10)) :
    3 * Real.log x ^ 2 ≤ x ^ ((7 : ℝ) / 10) := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl : Real.log x ≤ x ^ ((3 : ℝ) / 10) / (3 / 10) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hp0 : 0 ≤ x ^ ((3 : ℝ) / 10) := Real.rpow_nonneg hx0.le _
  have hsq : Real.log x ^ 2 ≤ (x ^ ((3 : ℝ) / 10) / (3 / 10)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hmul : x ^ ((3 : ℝ) / 10) * x ^ ((3 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) =
      x ^ ((7 : ℝ) / 10) := by
    cas
  nlinarith [hmul, hsq, hb, hp0, mul_nonneg hp0 hp0]

/-- If `Q₂ ≤ log N₁` and `log N₁ ≥ 2`, then `Q_{j+2} ≤ log N_{j+1}` along the tower. -/
private theorem Q_le_logN {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hQ2 : (Q P 2 : ℝ) ≤ Real.log N1) (hy2 : 2 ≤ Real.log N1) :
    ∀ j : ℕ, (Q P (j + 2) : ℝ) ≤ Real.log (N P N1 (j + 1)) := by
  have hy : 1 ≤ Real.log N1 := by linarith
  intro j
  cases j with
  | zero => exact hQ2
  | succ k =>
    rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, show k + 1 + 2 = (k + 2) + 1 from rfl,
        Q_succ]
    have hL := (log_N_ge hP hy k).2
    have hQ := two_le_Q hP (k + 2)
    nlinarith

/-- If `1280 log Q₂ ≤ log N₁` and `1280 ≤ log N₁`, then `1280 log Q_{j+2} ≤ log N_{j+1}` along the
tower. -/
private theorem logQ_le_logN {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hA : 1280 * Real.log (Q P 2 : ℝ) ≤ Real.log N1)
    (hB : 1280 ≤ Real.log N1) :
    ∀ j : ℕ, 1280 * Real.log (Q P (j + 2) : ℝ) ≤ Real.log (N P N1 (j + 1)) := by
  have hy : 1 ≤ Real.log N1 := by linarith
  intro j
  cases j with
  | zero => exact hA
  | succ k =>
    rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, show k + 1 + 2 = (k + 2) + 1 from rfl,
        Q_succ]
    have hL := (log_N_ge hP hy k).2
    have hQ := two_le_Q hP (k + 2)
    have hlog : Real.log ((Q P (k + 2) : ℝ) + 1) ≤ (Q P (k + 2) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Q P (k + 2) : ℝ) + 1 by linarith)
      linarith
    nlinarith

/-- The base case `320 Q₂ log log N₁ ≤ log N₁` propagates along the tower to
`320 Q_{j+2} log log N_{j+1} ≤ log N_{j+1}`. -/
private theorem tail_ratio {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hbase : 320 * (Q P 2 : ℝ) * Real.log (Real.log N1) ≤ Real.log N1)
    (hA : 1280 * Real.log (Q P 2 : ℝ) ≤ Real.log N1) (hB : 1280 ≤ Real.log N1) :
    ∀ j : ℕ, 320 * (Q P (j + 2) : ℝ) * Real.log (Real.log (N P N1 (j + 1))) ≤
      Real.log (N P N1 (j + 1)) := by
  have hy : 1 ≤ Real.log N1 := by linarith
  intro j
  induction j with
  | zero => exact hbase
  | succ k ih =>
    have hQ := twoHundred_le_Q hP (k + 2)
    have hL1 := (log_N_ge hP hy k).1
    have hlogQ := logQ_le_logN hP hA hB k
    rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, show k + 1 + 2 = (k + 2) + 1 from rfl,
        Q_succ]
    set Q₀ : ℝ := (Q P (k + 2) : ℝ)
    set L : ℝ := Real.log (N P N1 (k + 1))
    have hQ0 : 0 < Q₀ := by linarith
    have hL0 : 0 < L := by linarith
    rw [Real.log_mul hQ0.ne' hL0.ne']
    have hlq0 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by linarith)
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have ha : (Q₀ + 1) * (Real.log Q₀ + Real.log L) ≤ 2 * Q₀ * (Real.log Q₀ + Real.log L) := by
      nlinarith
    have hb : Q₀ * (1280 * Real.log Q₀) ≤ Q₀ * L := mul_le_mul_of_nonneg_left hlogQ hQ0.le
    have hc : 200 * L ≤ Q₀ * L := mul_le_mul_of_nonneg_right hQ hL0.le
    nlinarith [ha, hb, hc, ih]

/-- Eventually `c log x ≤ d x^r`, for `d, r > 0`. -/
private theorem eventually_mul_log_le_rpow (c d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ d * x ^ r := by
  have hc1 : 0 < |c| + 1 := by positivity
  have h := (isLittleO_log_rpow_atTop hr).def (div_pos hd hc1)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hxr] at hx
  calc c * Real.log x ≤ |c| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
    _ ≤ (|c| + 1) * Real.log x := by nlinarith
    _ ≤ (|c| + 1) * (d / (|c| + 1) * x ^ r) := mul_le_mul_of_nonneg_left hx hc1.le
    _ = d * x ^ r := by field_simp

/-- The tilt condition along the tower: the first-stage bound and `16 √C_Σ ≤ √c_Σ N₁^8` give
`(k_max + 5 + β) log N_m σ̄_{m-2} ≤ √c_Σ N_{m-1}^(β/2)` for every `m ≥ 2`, with `σ̄` the clock
envelope `Cascade.cascadeClockEnv`. -/
private theorem tilt {P : DesignParams} (hP : P.Admissible) {W : StageWindows} {N1 : ℝ}
    (h1 : 1 < N1) (hy : 1 ≤ Real.log N1) (hQ2 : (Q P 2 : ℝ) ≤ Real.log N1) (hy2 : 2 ≤ Real.log N1)
    (hbase : ((((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * ((Q P 2 : ℝ) * Real.log N1)) * P.sigma0
      ≤ Real.sqrt W.cSig * N1 ^ (beta / 2))
    (hbig : 16 * Real.sqrt W.CSig ≤ Real.sqrt W.cSig * N1 ^ (8 : ℝ)) :
    ∀ m : ℕ, 2 ≤ m →
      (((Q P m / 120 : ℕ) : ℝ) + 5 + beta) * Real.log (N P N1 m) *
          Cascade.cascadeClockEnv W P N1 (m - 2) ≤
        Real.sqrt W.cSig * N P N1 (m - 1) ^ (beta / 2) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  cases k with
  | zero =>
    change (((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log (N P N1 (0 + 2)) *
        Cascade.cascadeClockEnv W P N1 0 ≤ Real.sqrt W.cSig * N P N1 1 ^ (beta / 2)
    rw [Skeleton.StageAux.ScheduleAux.log_N_add_two, cascadeClockEnv_zero,
        Construction.Cascade.OrderChoice.N_one]
    exact hbase
  | succ k =>
    change (((Q P (k + 3) / 120 : ℕ) : ℝ) + 5 + beta) * Real.log (N P N1 (k + 3)) *
        Cascade.cascadeClockEnv W P N1 (k + 1) ≤
      Real.sqrt W.cSig * N P N1 (k + 2) ^ (beta / 2)
    rw [show k + 3 = (k + 1) + 2 from rfl, Skeleton.StageAux.ScheduleAux.log_N_add_two,
        show k + 1 + 1 = k + 2 from rfl,
      Skeleton.StageAux.ScheduleAux.log_N_add_two, cascadeClockEnv_succ,
      show (k + 1) + 2 = (k + 2) + 1 from rfl, Q_succ]
    set x : ℝ := N P N1 (k + 1)
    set L : ℝ := Real.log x with hLdef
    set Q₂ : ℝ := (Q P (k + 2) : ℝ) with hQdef
    have hx : 1 < x := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k
    have hx0 : 0 < x := by linarith
    have hxN1 : N1 ≤ x := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 k)
    have hL1 : 1 ≤ L := (log_N_ge hP hy k).1
    have hL0 : 0 ≤ L := by linarith
    have hQL : Q₂ ≤ L := Q_le_logN hP hQ2 hy2 k
    have hQ200 : 200 ≤ Q₂ := twoHundred_le_Q hP (k + 2)
    have hfloor : (((Q P (k + 2) + 1) / 120 : ℕ) : ℝ) ≤ Q₂ + 1 := by
      have : ((Q P (k + 2) + 1) / 120 : ℕ) ≤ Q P (k + 2) + 1 := Nat.div_le_self _ _
      rw [hQdef]; exact_mod_cast this
    have hc8 : (((Q P (k + 2) + 1) / 120 : ℕ) : ℝ) + 5 + beta ≤ 8 * L := by
      unfold beta at *; linarith
    have hQ3 : Q₂ + 1 ≤ 2 * L := by linarith
    have hs0 : 0 ≤ Real.sqrt W.CSig * x ^ (beta / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
    have hLx : L ≤ x := by have := Real.log_le_sub_one_of_pos hx0; rw [hLdef]; linarith
    have hA : ((((Q P (k + 2) + 1) / 120 : ℕ) : ℝ) + 5 + beta) * ((Q₂ + 1) * (Q₂ * L)) ≤
        8 * L * (2 * L * (L * L)) :=
      mul_le_mul hc8 (mul_le_mul hQ3 (mul_le_mul_of_nonneg_right hQL hL0)
        (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hL4 : L ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hL0 hLx 4
    have hbig' : 16 * Real.sqrt W.CSig ≤ Real.sqrt W.cSig * x ^ (8 : ℝ) :=
      hbig.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hxN1 (by norm_num))
        (Real.sqrt_nonneg _))
    have hexp : (8 : ℝ) + (4 + beta / 2) ≤ Q₂ * (beta / 2) := by unfold beta; linarith
    calc ((((Q P (k + 2) + 1) / 120 : ℕ) : ℝ) + 5 + beta) * ((Q₂ + 1) * (Q₂ * L)) *
          (Real.sqrt W.CSig * x ^ (beta / 2))
        ≤ 8 * L * (2 * L * (L * L)) * (Real.sqrt W.CSig * x ^ (beta / 2)) :=
          mul_le_mul_of_nonneg_right hA hs0
      _ = 16 * Real.sqrt W.CSig * (L ^ 4 * x ^ (beta / 2)) := by ring
      _ ≤ 16 * Real.sqrt W.CSig * (x ^ 4 * x ^ (beta / 2)) := by gcongr
      _ = 16 * Real.sqrt W.CSig * x ^ ((4 : ℝ) + beta / 2) := by
          rw [← rpow_four, ← Real.rpow_add hx0]
      _ ≤ Real.sqrt W.cSig * x ^ (8 : ℝ) * x ^ ((4 : ℝ) + beta / 2) :=
          mul_le_mul_of_nonneg_right hbig' (Real.rpow_nonneg hx0.le _)
      _ = Real.sqrt W.cSig * (x ^ (8 : ℝ) * x ^ ((4 : ℝ) + beta / 2)) := by ring
      _ = Real.sqrt W.cSig * x ^ ((8 : ℝ) + (4 + beta / 2)) := by rw [← Real.rpow_add hx0]
      _ ≤ Real.sqrt W.cSig * x ^ (Q₂ * (beta / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hexp)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt W.cSig * N P N1 (k + 2) ^ (beta / 2) := by
          rw [Construction.Cascade.OrderChoice.N_succ_succ,
              ← Real.rpow_natCast (N P N1 (k + 1)) (Q P (k + 2)),
            ← Real.rpow_mul hx0.le]

/-- The tail of `LargenessN3`: `160 Q_{l-1} log log N_{l-2} ≤ log N_{l-2}` for every `l ≥ 3`. -/
private theorem proof_n3Tail {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (h2 : 1 ≤ Real.log N1) (h5' : 320 * (Q P 2 : ℝ) * Real.log (Real.log N1) ≤ Real.log N1)
    (h23 : 1280 * Real.log (Q P 2 : ℝ) ≤ Real.log N1) (h24 : (1280 : ℝ) ≤ Real.log N1) :
    ∀ l : ℕ, 3 ≤ l → 160 * (Q P (l - 1) : ℝ) * Real.log (Real.log (N P N1 (l - 2))) ≤
      Real.log (N P N1 (l - 2)) := by
  intro l hl
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 3 := ⟨l - 3, by omega⟩
  change 160 * (Q P (j + 2) : ℝ) * Real.log (Real.log (N P N1 (j + 1))) ≤
      Real.log (N P N1 (j + 1))
  have ht := tail_ratio hP h5' h23 h24 j
  have hll0 : 0 ≤ Real.log (Real.log (N P N1 (j + 1))) :=
    Real.log_nonneg (log_N_ge hP h2 j).1
  have hQ0 : (0 : ℝ) ≤ (Q P (j + 2) : ℝ) := Nat.cast_nonneg _
  nlinarith [ht, mul_nonneg hQ0 hll0]

/-- `LargenessN6`: the first gauge bounds the duration of the first stage plus `C_T / σ₀`, once
`|A| + |B| ≤ N₀^4 (log N₁)^9` for the coefficients `A`, `B` of `log N₁` and `1`. -/
private theorem proof_n6 {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    (hsig : 0 < P.sigma0) (hsin : 0 < Real.sin P.sStar) (h2 : 1 ≤ Real.log N1)
    (h7 : |(((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) / (P.sigma0 * Real.sin P.sStar)| +
      |(2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0| ≤
        P.N0 ^ 4 * Real.log N1 ^ 9) :
    LargenessN6 W P N1 := by
  set A5 : ℝ := ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta)) / (P.sigma0 * Real.sin P.sStar) with hA5
  set B5 : ℝ := (2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 with hB5
  change ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
        / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10
  have e : ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta) * Real.log N1 + 2 + P.Lambda1⁻¹)
        / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 = A5 * Real.log N1 + B5 := by
    rw [hA5, hB5]; field_simp; ring
  rw [e]
  have hA : A5 * Real.log N1 ≤ |A5| * Real.log N1 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [h2])
  have hB : B5 ≤ |B5| * Real.log N1 := by
    calc B5 ≤ |B5| := le_abs_self _
      _ = |B5| * 1 := (mul_one _).symm
      _ ≤ |B5| * Real.log N1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hy9 : 0 ≤ Real.log N1 := by linarith only [h2]
  calc A5 * Real.log N1 + B5 ≤ (|A5| + |B5|) * Real.log N1 := by linarith only [hA, hB]
    _ ≤ P.N0 ^ 4 * Real.log N1 ^ 9 * Real.log N1 := mul_le_mul_of_nonneg_right h7 hy9
    _ = P.N0 ^ 4 * Real.log N1 ^ 10 := by ring

/-- The level-gain clause of `LargenessN8`: `7 K_0 δ_m ≤ s₀ / 2` for every stage `m ≥ 1`. -/
private theorem proof_levelGain {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} {K : ℕ → ℝ}
    (h1 : 1 < N1) (hgauge : StagesGauge P N1)
    (h17 : |7 * K 0| * N1 ^ (-(3 / 4 : ℝ)) < P.s0 / 2) :
    ∀ m : ℕ, 1 ≤ m → 7 * K 0 * levelGain P N1 m ≤ P.s0 / 2 := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hδ : 0 ≤ levelGain P N1 (j + 1) := by
    change 0 ≤ gaugePi P N1 (j + 1) ^ 5 * N P N1 (j + 1) ^ (-(7 / 8 : ℝ))
    exact mul_nonneg (pow_nonneg (gaugePi_nonneg P N1 j) 5)
        (Real.rpow_nonneg (by
      linarith only [Construction.Cascade.OrderChoice.one_lt_N_succ P h1 j]) _)
  calc 7 * K 0 * levelGain P N1 (j + 1)
      ≤ |7 * K 0| * levelGain P N1 (j + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hδ
    _ ≤ |7 * K 0| * N1 ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (levelGain_le hP h1 hgauge j) (abs_nonneg _)
    _ ≤ P.s0 / 2 := h17.le

/-- The `C_ψ` letter clause: `C_ψ + 2 C_W E_{m-1} ≤ Π_m` for every stage `m ≥ 2`. -/
private theorem proof_cpsiClock {W : StageWindows} {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (h1 : 1 < N1) (h2 : 1 ≤ Real.log N1)
    (h30 : |P.Cpsi| + |2 * W.CW * Real.sqrt W.CSig| ≤ N1 ^ (4 - beta / 2)) :
    ∀ m : ℕ, 2 ≤ m →
      P.Cpsi + 2 * W.CW * Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  change P.Cpsi + 2 * W.CW * Cascade.cascadeClockEnv W P N1 (k + 1) ≤ gaugePi P N1 (k + 2)
  rw [cascadeClockEnv_succ]
  have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 k
  have hp1 : 1 ≤ N P N1 (k + 1) ^ (beta / 2) :=
    Real.one_le_rpow hx.le (by unfold beta; norm_num)
  have hp0 : 0 ≤ N P N1 (k + 1) ^ (beta / 2) := by linarith only [hp1]
  calc P.Cpsi + 2 * W.CW * (Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2))
      ≤ |P.Cpsi| * N P N1 (k + 1) ^ (beta / 2)
          + |2 * W.CW * Real.sqrt W.CSig| * N P N1 (k + 1) ^ (beta / 2) := by
        have h1' : P.Cpsi ≤ |P.Cpsi| * N P N1 (k + 1) ^ (beta / 2) := by
          calc P.Cpsi ≤ |P.Cpsi| := le_abs_self _
            _ = |P.Cpsi| * 1 := (mul_one _).symm
            _ ≤ |P.Cpsi| * N P N1 (k + 1) ^ (beta / 2) :=
              mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
        have h2' : 2 * W.CW * (Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2))
            ≤ |2 * W.CW * Real.sqrt W.CSig| * N P N1 (k + 1) ^ (beta / 2) := by
          rw [show 2 * W.CW * (Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2))
              = (2 * W.CW * Real.sqrt W.CSig) * N P N1 (k + 1) ^ (beta / 2) by ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hp0
        linarith only [h1', h2']
    _ = (|P.Cpsi| + |2 * W.CW * Real.sqrt W.CSig|) * N P N1 (k + 1) ^ (beta / 2) := by ring
    _ ≤ gaugePi P N1 (k + 2) :=
        const_rpow_le_gaugePi hP h1 h2 (by unfold beta; norm_num) h30 k

/-- The clock-product clause `LargenessAfterLanding`: `C_W E_{m-1} E_m ≤ ε N_m^β` for every
stage `m ≥ 1`. -/
private theorem proof_afterLanding {W : StageWindows} {P : DesignParams} (hP : P.Admissible)
    {ε N1 : ℝ} (hε : 0 < ε) (h1 : 1 < N1)
    (h31 : W.CW * P.sigma0 * Real.sqrt W.CSig ≤ ε * N1 ^ (beta / 2))
    (h32 : W.CW * Real.sqrt W.CSig * Real.sqrt W.CSig ≤ ε * N1) :
    Cascade.LargenessAfterLanding W P ε N1 := by
  change ∀ m : ℕ, 1 ≤ m →
    W.CW * Cascade.cascadeClockEnv W P N1 (m - 1) * Cascade.cascadeClockEnv W P N1 m ≤
      ε * N P N1 m ^ beta
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hx := Construction.Cascade.OrderChoice.one_lt_N_succ P h1 j
  have hx0 : 0 < N P N1 (j + 1) := by linarith only [hx]
  have hsplit : N P N1 (j + 1) ^ beta = N P N1 (j + 1) ^ (beta / 2) * N P N1 (j + 1) ^
      (beta / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hq0 : 0 ≤ N P N1 (j + 1) ^ (beta / 2) := Real.rpow_nonneg hx0.le _
  cases j with
  | zero =>
    change W.CW * Cascade.cascadeClockEnv W P N1 0 * Cascade.cascadeClockEnv W P N1 1 ≤
      ε * N P N1 1 ^ beta
    rw [cascadeClockEnv_zero, cascadeClockEnv_succ, hsplit]
    calc W.CW * P.sigma0 * (Real.sqrt W.CSig * N P N1 1 ^ (beta / 2))
        = (W.CW * P.sigma0 * Real.sqrt W.CSig) * N P N1 1 ^ (beta / 2) := by ring
      _ ≤ (ε * N1 ^ (beta / 2)) * N P N1 1 ^ (beta / 2) := mul_le_mul_of_nonneg_right h31 hq0
      _ = ε * (N P N1 1 ^ (beta / 2) * N P N1 1 ^ (beta / 2)) := by
          rw [Construction.Cascade.OrderChoice.N_one]; ring
  | succ k =>
    change W.CW * Cascade.cascadeClockEnv W P N1 (k + 1) *
        Cascade.cascadeClockEnv W P N1 (k + 2) ≤ ε * N P N1 (k + 2) ^ beta
    rw [cascadeClockEnv_succ, cascadeClockEnv_succ, hsplit]
    have core : W.CW * Real.sqrt W.CSig * Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2)
        ≤ ε * N P N1 (k + 2) ^ (beta / 2) :=
      const_rpow_le_next hP h1 hε (by unfold beta; norm_num) h32 k
    calc W.CW * (Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2))
          * (Real.sqrt W.CSig * N P N1 (k + 2) ^ (beta / 2))
        = (W.CW * Real.sqrt W.CSig * Real.sqrt W.CSig * N P N1 (k + 1) ^ (beta / 2))
          * N P N1 (k + 2) ^ (beta / 2) := by ring
      _ ≤ (ε * N P N1 (k + 2) ^ (beta / 2)) * N P N1 (k + 2) ^ (beta / 2) :=
          mul_le_mul_of_nonneg_right core hq0
      _ = ε * (N P N1 (k + 2) ^ (beta / 2) * N P N1 (k + 2) ^ (beta / 2)) := by ring

/-- The first letter clause: `C_Σ N_{m-1}^β ≤ Π_m`, `E_{m-1} ≤ Π_m` and `1 ≤ Π_m` for `m ≥ 1`. -/
private theorem proof_letters {W : StageWindows} {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (h1 : 1 < N1) (h2 : 1 ≤ Real.log N1)
    (h16 : W.CSig ≤ N1 ^ (4 - beta)) (h21 : W.CSig * P.N0 ^ beta ≤ P.N0 ^ 4 * Real.log N1 ^ 10)
    (h26 : P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10)
    (h27 : Real.sqrt W.CSig ≤ N1 ^ (4 - beta / 2)) :
    ∀ m : ℕ, 1 ≤ m → W.CSig * N P N1 (m - 1) ^ beta ≤ gaugePi P N1 m ∧
      Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m ∧ 1 ≤ gaugePi P N1 m := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  refine ⟨lettersA_of hP h1 h2 h21 h16 (j + 1) (by omega), ?_, (gaugePi_ge hP h1 h2 j).1⟩
  cases j with
  | zero => exact h26
  | succ k =>
    change Cascade.cascadeClockEnv W P N1 (k + 1) ≤ gaugePi P N1 (k + 2)
    rw [cascadeClockEnv_succ]
    exact const_rpow_le_gaugePi hP h1 h2 (by unfold beta; norm_num) h27 k

/-- The `ζ` letter clause: `max(ζ_hi, (1 + ε) ζ_lo⁻¹) E_{m-1} ≤ Π_m` for every stage `m ≥ 1`. -/
private theorem proof_zetaClock {W : StageWindows} {P : DesignParams} (hP : P.Admissible)
    {ε N1 : ℝ} (h1 : 1 < N1) (h2 : 1 ≤ Real.log N1)
    (h38 : max W.zetaHi ((1 + ε) * W.zetaLo⁻¹) * P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10)
    (h39 : max W.zetaHi ((1 + ε) * W.zetaLo⁻¹) * Real.sqrt W.CSig ≤ N1 ^ (4 - beta / 2)) :
    ∀ m : ℕ, 1 ≤ m → max W.zetaHi ((1 + ε) * W.zetaLo⁻¹) *
      Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  cases j with
  | zero => exact h38
  | succ k =>
    change max W.zetaHi ((1 + ε) * W.zetaLo⁻¹) * Cascade.cascadeClockEnv W P N1 (k + 1) ≤
      gaugePi P N1 (k + 2)
    rw [cascadeClockEnv_succ, ← mul_assoc]
    exact const_rpow_le_gaugePi hP h1 h2 (by unfold beta; norm_num) h39 k

end AffineCore.Interface.ThresholdExists

namespace AffineCore.Interface

set_option maxHeartbeats 400000 in
-- `filter_upwards` over 42 eventual facts, then 61 `norm_num`/`linarith`/`positivity` calls
open Interface.ThresholdExists in
/-- For valid windows, an admissible design, `ε > 0` and any master sequence `K`, some `N_*` makes
`Largeness W P ε N₁ K` true for all `N₁ ≥ N_*`. The forty-two eventual facts are intersected along
`atTop` and `Filter.eventually_atTop` gives the threshold. -/
theorem ThresholdExists.proof : ThresholdExists := by
  intro W _ P hP ε hε K
  have hs0 : 0 < P.s0 := hP.s0_pos
  have hN0 : (1 : ℝ) ≤ P.N0 := one_le_N0 hP
  have hQ1 : (0 : ℝ) < (Q P 1 : ℝ) := Q_pos hP 1
  have hC : (4 : ℝ) ≤ P.Cell := hP.four_le_Cell
  have hl1 : (0 : ℝ) < P.s0 / (P.Cell * P.N0) / 2 := by positivity
  have hb0 : (0 : ℝ) < beta := by unfold beta; norm_num
  have hb5 : (0 : ℝ) < 5 + beta := by unfold beta; norm_num
  have hcs : 0 < W.cSig := Real.exp_pos _
  have hsig : 0 < P.sigma0 := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hP.one_le_A0)
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (lt_trans hP.sStar_lt_one (by linarith [Real.pi_gt_three]))
  set A5 : ℝ := ((((Q P 1 / 120 : ℕ) : ℝ) + 5 + beta)) / (P.sigma0 * Real.sin P.sStar) with hA5
  set B5 : ℝ := (2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar) + W.CT / P.sigma0 with hB5
  set c4 : ℝ := max W.zetaHi ((1 + ε) * W.zetaLo⁻¹)
  have f0 : ∀ᶠ N1 : ℝ in atTop, Real.exp 1 < N1 := eventually_gt_atTop _
  have f1 : ∀ᶠ N1 : ℝ in atTop, 1 < N1 := eventually_gt_atTop 1
  have f2 : ∀ᶠ N1 : ℝ in atTop, 1 ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have f3 : ∀ᶠ N1 : ℝ in atTop, (Q P 3 : ℝ) ^ 3 ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f4 : ∀ᶠ N1 : ℝ in atTop, max (max ε⁻¹ W.CK) 2 ≤ (5 + beta) * Real.log N1 :=
    (Real.tendsto_log_atTop.const_mul_atTop hb5).eventually_ge_atTop _
  have f5 : ∀ᶠ N1 : ℝ in atTop, 320 * (Q P 2 : ℝ) * Real.log (Real.log N1) ≤ 1 * Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_mul_log_le _ 1 one_pos)
  have f6 : ∀ᶠ N1 : ℝ in atTop, P.Cpsi + 2 * W.CW * P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f7 : ∀ᶠ N1 : ℝ in atTop, |A5| + |B5| ≤ P.N0 ^ 4 * Real.log N1 ^ 9 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f8 : ∀ᶠ N1 : ℝ in atTop, P.Cell ≤ P.s0 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually (eventually_le_mul_pow _ _ hs0 (by norm_num))
  have f9 : ∀ᶠ N1 : ℝ in atTop, 1 ≤ P.N0 ^ 4 * P.sigma0 * Real.sin P.sStar * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f10 : ∀ᶠ N1 : ℝ in atTop, 10 * Real.log (Real.log N1) ≤ 1 / 2 * Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_mul_log_le 10 _ (by norm_num))
  have f11 : ∀ᶠ N1 : ℝ in atTop, 2 * (10 * Real.log (Q P 2 : ℝ)) ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f12 : ∀ᶠ N1 : ℝ in atTop, 10 * Real.log (Real.log N1) ≤ 5 / (Q P 1 : ℝ) / 2 * Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_mul_log_le 10 _ (by positivity))
  have f13 : ∀ᶠ N1 : ℝ in atTop, 4 * Real.log P.N0 ≤ 5 / (Q P 1 : ℝ) / 2 * Real.log N1 ^ 1 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) one_ne_zero)
  have f14 : ∀ᶠ N1 : ℝ in atTop, K 0 ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f15 : ∀ᶠ N1 : ℝ in atTop, max (P.A0 ^ 3) (P.A0 / ε ^ 2) ≤ W.cSig * N1 ^ beta :=
    ((tendsto_rpow_atTop hb0).const_mul_atTop hcs).eventually_ge_atTop _
  have f16 : ∀ᶠ N1 : ℝ in atTop, W.CSig ≤ N1 ^ (4 - beta) :=
    (tendsto_rpow_atTop (by unfold beta; norm_num)).eventually_ge_atTop _
  have f17 : ∀ᶠ N1 : ℝ in atTop, |7 * K 0| * N1 ^ (-(3 / 4 : ℝ)) < P.s0 / 2 :=
    eventually_mul_rpow_lt _ _ _ (by norm_num) (half_pos hs0)
  have f18 : ∀ᶠ N1 : ℝ in atTop, Real.sqrt W.CSig * N1 ^ (-(47 : ℝ) / 16) <
      P.s0 / (P.Cell * P.N0) / 2 :=
    eventually_mul_rpow_lt _ _ _ (by norm_num) hl1
  have f19 : ∀ᶠ N1 : ℝ in atTop, W.zetaHi * Real.sqrt W.CSig * N1 ^ (-(31 : ℝ) / 16) < P.s0 :=
    eventually_mul_rpow_lt _ _ _ (by norm_num) hs0
  have f20 : ∀ᶠ N1 : ℝ in atTop, 2 * W.CSig < N1 := eventually_gt_atTop _
  have f21 : ∀ᶠ N1 : ℝ in atTop, W.CSig * P.N0 ^ beta ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f22 : ∀ᶠ N1 : ℝ in atTop, 4 * W.CSig ≤ ε * W.cSig * N1 ^ 1 :=
    eventually_le_mul_pow _ _ (mul_pos hε hcs) one_ne_zero
  have f23 : ∀ᶠ N1 : ℝ in atTop, 1280 * Real.log (Q P 2 : ℝ) ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f24 : ∀ᶠ N1 : ℝ in atTop, (1280 : ℝ) ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f25 : ∀ᶠ N1 : ℝ in atTop, 4 * Real.log W.CSig ≤ Real.log (Real.log N1) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop _)
  have f26 : ∀ᶠ N1 : ℝ in atTop, P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f27 : ∀ᶠ N1 : ℝ in atTop, Real.sqrt W.CSig ≤ N1 ^ (4 - beta / 2) :=
    (tendsto_rpow_atTop (by unfold beta; norm_num)).eventually_ge_atTop _
  have f28 : ∀ᶠ N1 : ℝ in atTop, W.CT ≤ 1 * N1 ^ 4 :=
    eventually_le_mul_pow _ 1 one_pos (by norm_num)
  have f29 : ∀ᶠ N1 : ℝ in atTop, (100 : ℝ) / 3 ≤ N1 ^ ((1 : ℝ) / 10) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have f30 : ∀ᶠ N1 : ℝ in atTop, |P.Cpsi| + |2 * W.CW * Real.sqrt W.CSig| ≤ N1 ^ (4 - beta / 2) :=
    (tendsto_rpow_atTop (by unfold beta; norm_num)).eventually_ge_atTop _
  have f31 : ∀ᶠ N1 : ℝ in atTop, W.CW * P.sigma0 * Real.sqrt W.CSig ≤ ε * N1 ^ (beta / 2) :=
    ((tendsto_rpow_atTop (by unfold beta; norm_num)).const_mul_atTop hε).eventually_ge_atTop _
  have f32 : ∀ᶠ N1 : ℝ in atTop, W.CW * Real.sqrt W.CSig * Real.sqrt W.CSig ≤ ε * N1 ^ 1 :=
    eventually_le_mul_pow _ _ hε one_ne_zero
  have f33 : ∀ᶠ N1 : ℝ in atTop, 2 * P.Cpsi ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f34 : ∀ᶠ N1 : ℝ in atTop, W.CT ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f35 : ∀ᶠ N1 : ℝ in atTop, CPi W * P.sigma0 ^ 2 ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f36 : ∀ᶠ N1 : ℝ in atTop, (Q P 2 : ℝ) ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f37 : ∀ᶠ N1 : ℝ in atTop, (2 : ℝ) ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have f38 : ∀ᶠ N1 : ℝ in atTop, c4 * P.sigma0 ≤ P.N0 ^ 4 * Real.log N1 ^ 10 :=
    Real.tendsto_log_atTop.eventually
      (eventually_le_mul_pow _ _ (by positivity) (by norm_num))
  have f39 : ∀ᶠ N1 : ℝ in atTop, c4 * Real.sqrt W.CSig ≤ N1 ^ (4 - beta / 2) :=
    (tendsto_rpow_atTop (by unfold beta; norm_num)).eventually_ge_atTop _
  have f40 : ∀ᶠ N1 : ℝ in atTop,
      ((((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * (Q P 2 : ℝ) * P.sigma0) * Real.log N1
      ≤ Real.sqrt W.cSig * N1 ^ (beta / 2) :=
    eventually_mul_log_le_rpow _ _ _ (Real.sqrt_pos.mpr hcs)
      (by unfold beta; norm_num)
  have f41 : ∀ᶠ N1 : ℝ in atTop, 16 * Real.sqrt W.CSig ≤ Real.sqrt W.cSig * N1 ^ (8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop
      (Real.sqrt_pos.mpr hcs)).eventually_ge_atTop _
  have hall : ∀ᶠ N1 : ℝ in atTop, Largeness W P ε N1 K := by
    filter_upwards [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
      f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36,
      f37, f38, f39, f40, f41] with N1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
        h38 h39 h40 h41
    rw [pow_one] at h13 h22 h32
    have hN7a : 10 * Real.log (Q P 2 : ℝ) ≤ Real.log N1 - 10 * Real.log (Real.log N1) := by
      linarith only [h10, h11]
    have hN7b : 4 * Real.log P.N0 ≤ 5 * Real.log N1 / (Q P 1 : ℝ) -
        10 * Real.log (Real.log N1) := by
      have e : 5 * Real.log N1 / (Q P 1 : ℝ)
          = 5 / (Q P 1 : ℝ) / 2 * Real.log N1 + 5 / (Q P 1 : ℝ) / 2 * Real.log N1 := by ring
      rw [e]
      linarith only [h12, h13]
    have hlog : StagesLog P N1 := stagesLog_of hP h1 h2 hN7a
    have hgauge : StagesGauge P N1 := stagesGauge_of hP h1 h2 hN7b hlog
    have hN1pos : 0 < N1 := by linarith only [h1]
    have hN1one : 1 ≤ N1 := h1.le
    have hPi1 : gaugePi P N1 1 = P.N0 ^ 4 * Real.log N1 ^ 10 := rfl
    have h5' : 320 * (Q P 2 : ℝ) * Real.log (Real.log N1) ≤ Real.log N1 := by linarith only [h5]
    refine ⟨h0, h3, h4, ⟨?_, h25⟩, ⟨?_, h6⟩,
        ⟨stagesCell_of hP h1 h2 h8, ?_, ?_, ?_⟩, ?_,
      ⟨hgauge, hlog⟩, ⟨h14, ?_, ?_⟩,
        ⟨h15, ⟨h1.le, h18, h19, ?_⟩, stagesSq_of hP h2, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact proof_n3Tail hP h2 h5' h23 h24
    · rw [hPi1]; exact h33
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      cases j with
      | zero => rw [hPi1]; exact h34
      | succ k =>
        have := (gaugePi_ge hP h1 h2 k).2
        linarith only [this, h28]
    · rw [hPi1]; linarith only [h9]
    · rw [hPi1]; exact h35
    · exact proof_n6 hsig hsin h2 h7
    · exact proof_levelGain hP h1 hgauge h17
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hx1 := Construction.Cascade.OrderChoice.N1_le_N P h1.le (Nat.le_add_left 1 j)
      refine log_sq_le_rpow (le_trans hN1one hx1) (h29.trans ?_)
      exact Real.rpow_le_rpow hN1pos.le hx1 (by norm_num)
    · have hQ2 := twoHundred_le_Q hP 2
      have hexp : (49 : ℝ) / 16 + 1 ≤ (47 : ℝ) / 16 * (Q P 2 : ℝ) := by linarith only [hQ2]
      have hpow : (0 : ℝ) < N1 ^ ((49 : ℝ) / 16) := Real.rpow_pos_of_pos hN1pos _
      calc 2 * W.CSig * N1 ^ ((49 : ℝ) / 16) < N1 * N1 ^ ((49 : ℝ) / 16) :=
            mul_lt_mul_of_pos_right h20 hpow
        _ = N1 ^ ((49 : ℝ) / 16 + 1) := by rw [Real.rpow_add_one hN1pos.ne']; ring
        _ ≤ N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1.le hexp
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      exact Q_le_logN hP h36 h37 j
    · exact proof_letters hP h1 h2 h16 h21 h26 h27
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      change 4 * W.CSig * N P N1 (j + 1) ^ beta ≤ ε * W.cSig * N P N1 (j + 2) ^ beta
      exact const_rpow_le_next hP h1 (mul_pos hε hcs)
          (by unfold beta; norm_num) h22 j
    · exact proof_cpsiClock hP h1 h2 h30
    · exact proof_zetaClock hP h1 h2 h38 h39
    · exact proof_afterLanding hP hε h1 h31 h32
    · have hb : ((((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * ((Q P 2 : ℝ) * Real.log N1)) * P.sigma0
          ≤ Real.sqrt W.cSig * N1 ^ (beta / 2) := by
        have e : ((((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * ((Q P 2 : ℝ) * Real.log N1)) * P.sigma0
            = ((((Q P 2 / 120 : ℕ) : ℝ) + 5 + beta) * (Q P 2 : ℝ) * P.sigma0) *
              Real.log N1 := by ring
        rw [e]; exact h40
      exact tilt hP h1 h2 h36 h37 hb h41
  obtain ⟨Nstar, hN⟩ := Filter.eventually_atTop.mp hall
  exact ⟨Nstar, hN⟩

end AffineCore.Interface
