/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.LemmaS.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2
import CAS.CEGA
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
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
# The schedule fact S8

`sched_S8_of`: beyond the threshold `e^{thresholdS8}` on `N1`, the clock law with S2, S3 and S5
implies the schedule fact S8 on the gauges `Π`: each steered rate `X j` is at most `εs^{j + 1 - i}`
times the gauge, the base quantities are small against `Π 1`, and the gauges increase. The steered
rates `rateX` grow by at least `1/εs` per stage (`rateX_ratio`) and lie between `23/24` and `1`
times `logGain^2 sig` (`rateX_two_ge`, `rateX_two_le`). `blockI`, `blockIp_one`, `blockIp_two` and
`blockII` are the groups of inequalities that make up S8.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS2c

open ScheduleAux ScheduleAuxS2 TheoremA

/-- The constant `1 + |Cpsi| + 2 CW + zetaHi` of the gauge bounds. -/
def bigK (W : LemmaSWindows) (P : DesignParams) : ℝ := 1 + |P.Cpsi| + 2 * W.CW + W.zetaHi

/-- The constant that bounds the base quantities against the first gauge. -/
def bigK1 (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  P.A0 + |P.Cpsi| + 2 * W.CW * P.sigma0 + 1 + W.zetaHi + W.zetaHi * P.sigma0

/-- The threshold on `log N1` for S8. -/
def thresholdS8 (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (max (max 1 (bigK W P * W.CSig / εs)) (max (4 * W.CSig) (W.CW * W.CSig / εs)))
    (max (max ((W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig / εs) ^ 16) (bigK1 W P / εs))
      (max P.N0 (max P.Lambda1 ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 / εs))))

/-- For valid windows, `bigK ≥ 1`. -/
private theorem one_le_bigK {W : LemmaSWindows} (hW : W.Valid) (P : DesignParams) :
    1 ≤ bigK W P := by
  unfold bigK
  have := CW_pos hW
  have := zetaHi_pos hW
  have := abs_nonneg P.Cpsi
  linarith

/-- Beyond the S8 threshold, `N1` and `log N1` dominate each of the constants of the threshold. -/
private theorem thresholds {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1) :
    1 ≤ N1 ∧ 1 ≤ Real.log N1 ∧ Real.log N1 ≤ N1 ∧
    bigK W P * W.CSig / εs ≤ N1 ∧ 4 * W.CSig ≤ N1 ∧ W.CW * W.CSig / εs ≤ N1 ∧
    (W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig / εs) ^ 16 ≤ N1 ∧ bigK1 W P / εs ≤ Real.log N1 ∧
    P.N0 ≤ N1 ∧ P.Lambda1 ≤ Real.log N1 ∧ (Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 / εs ≤ Real.log N1 := by
  set T := thresholdS8 W P εs with hT
  have hT1 : 1 ≤ T := by
    simp only [hT, thresholdS8]
    exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  obtain ⟨h1, hlog⟩ := first_carrier_large (zero_le_one.trans hT1) hN
  have hlogle : Real.log N1 ≤ N1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
    linarith
  have e1 : bigK W P * W.CSig / εs ≤ T :=
    le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have e2 : 4 * W.CSig ≤ T := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have e3 : W.CW * W.CSig / εs ≤ T := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have e4 : (W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig / εs) ^ 16 ≤ T :=
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have e5 : bigK1 W P / εs ≤ T := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have e6 : P.N0 ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have e7 : P.Lambda1 ≤ T :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have e8 : (Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 / εs ≤ T :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  exact ⟨h1, hT1.trans hlog, hlogle, e1.trans (hlog.trans hlogle), e2.trans (hlog.trans hlogle),
    e3.trans (hlog.trans hlogle), e4.trans (hlog.trans hlogle), e5.trans hlog,
    e6.trans (hlog.trans hlogle), e7.trans hlog, e8.trans hlog⟩

/-- `Π (i + 1) = N i^4 (log N (i + 1))^{10}`. -/
theorem gaugePi_succ (P : DesignParams) (N1 : ℝ) (i : ℕ) :
    gaugePi P N1 (i + 1) = N P N1 i ^ 4 * Real.log (N P N1 (i + 1)) ^ 10 := by rfl

/-- With `log N1 ≥ 1`, `N i^4 ≤ Π (i + 1)` and `Π (i + 1) ≥ 0`. -/
private theorem N4_le_gaugePi (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1)
    (hx : 1 ≤ Real.log N1) (i : ℕ) :
    N P N1 i ^ 4 ≤ gaugePi P N1 (i + 1) ∧ 0 ≤ gaugePi P N1 (i + 1) := by
  rw [gaugePi_succ]
  have hl : 1 ≤ Real.log (N P N1 (i + 1)) :=
    hx.trans (log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega))
  have hl10 : 1 ≤ Real.log (N P N1 (i + 1)) ^ 10 := one_le_pow₀ hl
  have hN : 0 ≤ N P N1 i ^ 4 := pow_nonneg (zero_le_one.trans (one_le_N P N1 h0 h1 i)) 4
  constructor
  · calc N P N1 i ^ 4 = N P N1 i ^ 4 * 1 := (mul_one _).symm
      _ ≤ N P N1 i ^ 4 * Real.log (N P N1 (i + 1)) ^ 10 := mul_le_mul_of_nonneg_left hl10 hN
  · exact mul_nonneg hN (zero_le_one.trans hl10)

/-- `x^β ≤ x` for `x ≥ 1`. -/
private theorem rpow_beta_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ beta ≤ x := by
  have : x ^ beta ≤ x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [beta])
  rwa [Real.rpow_one] at this

/-- Beyond `bigK CSig / εs ≤ N1`, `bigK CSig N (i + 1)^β ≤ εs Π (i + 2)`. -/
private theorem master {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} (hW : W.Valid)
    (hε : 0 < εs)
    (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (hx : 1 ≤ Real.log N1) (hN : bigK W P * W.CSig / εs ≤ N1)
    (i : ℕ) :
    bigK W P * (W.CSig * N P N1 (i + 1) ^ beta) ≤ εs * gaugePi P N1 (i + 2) := by
  have hy1 : 1 ≤ N P N1 (i + 1) := one_le_N P N1 h0 h1 (i + 1)
  have hyN : N1 ≤ N P N1 (i + 1) :=
    Construction.Cascade.OrderChoice.N1_le_N P h1 (Nat.le_add_left 1 i)
  set y := N P N1 (i + 1) with hy
  have hβ : y ^ beta ≤ y := rpow_beta_le_self hy1
  have hK := one_le_bigK hW P
  have hC := CSig_pos hW
  have hKC : bigK W P * W.CSig ≤ εs * N1 := by rw [div_le_iff₀ hε] at hN; linarith
  obtain ⟨hG, -⟩ := N4_le_gaugePi P N1 h0 h1 hx (i + 1)
  have hyy : 1 ≤ y * y := by nlinarith
  have hy4 : y * y ≤ y ^ 4 := by nlinarith
  calc bigK W P * (W.CSig * y ^ beta) ≤ bigK W P * (W.CSig * y) := by gcongr
    _ = (bigK W P * W.CSig) * y := by ring
    _ ≤ (εs * N1) * y := by gcongr
    _ ≤ (εs * y) * y := by gcongr
    _ = εs * (y * y) := by ring
    _ ≤ εs * y ^ 4 := by gcongr
    _ ≤ εs * gaugePi P N1 (i + 2) := by gcongr

/-- The first block of S8: the scale terms against the gauges and the lower bounds on the tilt terms
by `CK`. -/
private theorem blockI {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2)
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS1 : SchedS1 εs sig m) (hS5 : SchedS5 W P εs N1 k m) (i : ℕ) (him : i + 2 ≤ m) :
    1 ≤ εs * (tiltAlong P N1 k sig (i + 2) * sig (i + 1)) ∧
    sig (i + 1) ≤ gaugePi P N1 (i + 2) ∧
    sig (i + 1) ^ 2 ≤ εs * gaugePi P N1 (i + 2) ∧
    W.CSig * N P N1 (i + 1) ^ beta ≤ εs * gaugePi P N1 (i + 2) ∧
    P.Cpsi + 2 * W.CW * sig (i + 1) ≤ gaugePi P N1 (i + 2) ∧
    sig (i + 1) * ell P N1 (i + 2) ≤ 1 / 4 ∧
    W.CW * sig (i + 1) ≤ εs * gaugePi P N1 (i + 2) ∧
    W.zetaHi * sig (i + 1) ≤ εs * gaugePi P N1 (i + 2) ∧
    W.CK ≤ tiltAlong P N1 k sig (i + 2) * sig (i + 1) ∧
    W.CK ^ 2 ≤ tiltAlong P N1 k sig (i + 2) ^ 2 * gaugePi P N1 (i + 2) ∧
    W.zetaHi * W.CK ≤ tiltAlong P N1 k sig (i + 2) * gaugePi P N1 (i + 2) := by
  obtain ⟨h1, hx, -, hNK, hN4, -, -, -, -, -, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hC := CSig_pos hW
  have hCW := CW_pos hW
  have hζ := zetaHi_pos hW
  have hCK := CK_pos hW
  have hK1 := one_le_bigK hW P
  set y := N P N1 (i + 1)
  set S := sig (i + 1)
  set G := gaugePi P N1 (i + 2)
  set s := tiltAlong P N1 k sig (i + 2)
  set L := logGain P N1 k (i + 2)
  have hy1 : 1 ≤ y := one_le_N P N1 h0 h1 (i + 1)
  have hypos : 0 < y := zero_lt_one.trans_le hy1
  have hyN : N1 ≤ y := Construction.Cascade.OrderChoice.N1_le_N P h1 (Nat.le_add_left 1 i)
  have hSge1 : 1 ≤ S := hS1.2.1 (i + 1) (by omega)
  have hS''ge1 : 1 ≤ sig i := hS1.2.1 i (by omega)
  have hSpos : 0 < S := zero_lt_one.trans_le hSge1
  have hwin : S ^ 2 ≤ W.CSig * y ^ beta := (hclk.2 (i + 1) (by omega) (by omega)).2.2
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hyβ : y ^ beta ≤ y := rpow_beta_le_self hy1
  have hyβ0 : 0 ≤ y ^ beta := Real.rpow_nonneg hypos.le _
  have hCyβ : 0 ≤ W.CSig * y ^ beta := mul_nonneg hC.le hyβ0
  have hM := master hW hε h0 h1 hx hNK i
  obtain ⟨-, hG0⟩ := N4_le_gaugePi P N1 h0 h1 hx (i + 1)
  have hεG : εs * G ≤ G := by nlinarith
  have hCM : W.CSig * y ^ beta ≤ εs * G := by nlinarith
  have hS2G : S ^ 2 ≤ εs * G := hwin.trans hCM
  obtain ⟨hLpos, hεL, -, hCKL, -, -⟩ := hS5.1 (i + 2) (by omega) him
  have hid : s * S = L * sig i := tilt_mul_clock hclk (i + 2) (by omega) him
  have hsS : 0 < s * S := by
    rw [hid]; exact mul_pos hLpos (zero_lt_one.trans_le hS''ge1)
  have hspos : 0 < s := by
    rcases lt_or_ge 0 s with h' | h'
    · exact h'
    · exact absurd hsS (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h' hSpos.le))
  refine ⟨?_, ?_, ?_, hCM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hid]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (εs * L) * sig i := mul_le_mul hεL hS''ge1 zero_le_one (zero_le_one.trans hεL)
      _ = εs * (L * sig i) := by ring
  · exact hS2.trans (hS2G.trans hεG)
  · exact hS2G
  · have h2 : P.Cpsi + 2 * W.CW * S ≤ bigK W P * S ^ 2 := by
      have ha : P.Cpsi ≤ |P.Cpsi| * S ^ 2 := by
        have := le_abs_self P.Cpsi
        have : |P.Cpsi| * 1 ≤ |P.Cpsi| * S ^ 2 :=
          mul_le_mul_of_nonneg_left (hSge1.trans hS2) (abs_nonneg _)
        linarith
      have hb : 2 * W.CW * S ≤ 2 * W.CW * S ^ 2 := by nlinarith
      have hc : 0 ≤ (1 + W.zetaHi) * S ^ 2 := by positivity
      unfold bigK
      nlinarith
    have h3 : bigK W P * S ^ 2 ≤ bigK W P * (W.CSig * y ^ beta) :=
      mul_le_mul_of_nonneg_left hwin (zero_le_one.trans hK1)
    exact h2.trans (h3.trans (hM.trans hεG))
  · have hell : ell P N1 (i + 2) = y ^ (-(3 : ℝ)) := by rfl
    rw [hell]
    have hSy : S ≤ W.CSig * y := hS2.trans (hwin.trans (mul_le_mul_of_nonneg_left hyβ hC.le))
    have hneg0 : 0 ≤ y ^ (-(3 : ℝ)) := Real.rpow_nonneg hypos.le _
    calc S * y ^ (-(3 : ℝ)) ≤ (W.CSig * y) * y ^ (-(3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hSy hneg0
      _ = W.CSig * y ^ (-(2 : ℝ)) := by cas
      _ ≤ W.CSig * y ^ (-(1 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      _ = W.CSig / y := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 4 := by rw [div_le_iff₀ hypos]; linarith
  · have : W.CW * S ≤ bigK W P * (W.CSig * y ^ beta) := by
      have ha : W.CW * S ≤ W.CW * (W.CSig * y ^ beta) :=
        mul_le_mul_of_nonneg_left (hS2.trans hwin) hCW.le
      have hb : W.CW * (W.CSig * y ^ beta) ≤ bigK W P * (W.CSig * y ^ beta) := by
        apply mul_le_mul_of_nonneg_right _ hCyβ
        unfold bigK
        have := abs_nonneg P.Cpsi
        linarith
      exact ha.trans hb
    exact this.trans hM
  · have : W.zetaHi * S ≤ bigK W P * (W.CSig * y ^ beta) := by
      have ha : W.zetaHi * S ≤ W.zetaHi * (W.CSig * y ^ beta) :=
        mul_le_mul_of_nonneg_left (hS2.trans hwin) hζ.le
      have hb : W.zetaHi * (W.CSig * y ^ beta) ≤ bigK W P * (W.CSig * y ^ beta) := by
        apply mul_le_mul_of_nonneg_right _ hCyβ
        unfold bigK
        have := abs_nonneg P.Cpsi
        linarith
      exact ha.trans hb
    exact this.trans hM
  · rw [hid]
    calc W.CK ≤ L := hCKL
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * sig i := mul_le_mul_of_nonneg_left hS''ge1 hLpos.le
  · have h9 : W.CK ≤ s * S := by
      rw [hid]
      calc W.CK ≤ L := hCKL
        _ = L * 1 := (mul_one L).symm
        _ ≤ L * sig i := mul_le_mul_of_nonneg_left hS''ge1 hLpos.le
    have : W.CK ^ 2 ≤ (s * S) ^ 2 := pow_le_pow_left₀ hCK.le h9 2
    calc W.CK ^ 2 ≤ (s * S) ^ 2 := this
      _ = s ^ 2 * S ^ 2 := by ring
      _ ≤ s ^ 2 * G := mul_le_mul_of_nonneg_left (hS2G.trans hεG) (sq_nonneg _)
  · have h9 : W.CK ≤ s * S := by
      rw [hid]
      calc W.CK ≤ L := hCKL
        _ = L * 1 := (mul_one L).symm
        _ ≤ L * sig i := mul_le_mul_of_nonneg_left hS''ge1 hLpos.le
    calc W.zetaHi * W.CK ≤ W.zetaHi * (s * S) := mul_le_mul_of_nonneg_left h9 hζ.le
      _ = s * (W.zetaHi * S) := by ring
      _ ≤ s * (εs * G) := by
          apply mul_le_mul_of_nonneg_left _ hspos.le
          have ha : W.zetaHi * S ≤ W.zetaHi * (W.CSig * y ^ beta) :=
            mul_le_mul_of_nonneg_left (hS2.trans hwin) hζ.le
          have hb : W.zetaHi * (W.CSig * y ^ beta) ≤ bigK W P * (W.CSig * y ^ beta) := by
            apply mul_le_mul_of_nonneg_right _ hCyβ
            unfold bigK
            have := abs_nonneg P.Cpsi
            linarith
          exact (ha.trans hb).trans hM
      _ ≤ s * G := mul_le_mul_of_nonneg_left hεG hspos.le

/-- Beyond the S8 threshold, `CW sig 0 sig 1 ≤ εs N 1^β`. -/
private theorem blockIp_one {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig : ℕ → ℝ} {m : ℕ}
    (hW : W.Valid) (hε : 0 < εs)
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS2 : SchedS2 W P N1 sig m) (hm : 2 ≤ m) :
    W.CW * sig 0 * sig 1 ≤ εs * N P N1 1 ^ beta := by
  obtain ⟨h1, -, -, -, -, -, hT16, -, -, -, -⟩ := thresholds hN
  have hC := CSig_pos hW
  have hCW := CW_pos hW
  have h1pos : 0 < N1 := zero_lt_one.trans_le h1
  have hσ0 : sig 0 = Real.sqrt P.A0 := clock_zero hclk
  obtain ⟨_, -, hσ1⟩ := hS2 1 le_rfl hm
  have hN1 : N P N1 1 = N1 := rfl
  rw [hN1] at hσ1 ⊢
  set T := W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig / εs with hT
  have hT0 : 0 ≤ T := by positivity
  have hb : beta / 2 = ((16 : ℕ) : ℝ)⁻¹ := by norm_num [beta]
  have hroot : T ≤ N1 ^ (beta / 2) := by
    have := Real.rpow_le_rpow (pow_nonneg hT0 16) hT16 (by norm_num [beta] : (0 : ℝ) ≤ beta / 2)
    rwa [hb, Real.pow_rpow_inv_natCast hT0 (by norm_num), ← hb] at this
  have hK : W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig ≤ εs * N1 ^ (beta / 2) := by
    have : T * εs ≤ N1 ^ (beta / 2) * εs := mul_le_mul_of_nonneg_right hroot hε.le
    have hTe : T * εs = W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig := by grind
    linarith
  have hsplit : N1 ^ beta = N1 ^ (beta / 2) * N1 ^ (beta / 2) := by cas
  have hpow0 : 0 ≤ N1 ^ (beta / 2) := Real.rpow_nonneg h1pos.le _
  rw [hσ0, hsplit]
  calc W.CW * Real.sqrt P.A0 * sig 1
      ≤ W.CW * Real.sqrt P.A0 * (Real.sqrt W.CSig * N1 ^ (beta / 2)) :=
        mul_le_mul_of_nonneg_left hσ1 (by positivity)
    _ = (W.CW * Real.sqrt P.A0 * Real.sqrt W.CSig) * N1 ^ (beta / 2) := by ring
    _ ≤ (εs * N1 ^ (beta / 2)) * N1 ^ (beta / 2) := mul_le_mul_of_nonneg_right hK hpow0
    _ = εs * (N1 ^ (beta / 2) * N1 ^ (beta / 2)) := by ring

/-- Beyond the S8 threshold, `CW sig (i + 1) sig (i + 2) ≤ εs N (i + 2)^β`. -/
private theorem blockIp_two {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig : ℕ → ℝ} {m : ℕ}
    (hP : P.Admissible) (hε : 0 < εs)
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1) (hS2 : SchedS2 W P N1 sig m) (i : ℕ)
    (him : i + 3 ≤ m) :
    W.CW * sig (i + 1) * sig (i + 2) ≤ εs * N P N1 (i + 2) ^ beta := by
  obtain ⟨h1, -, -, -, -, hN3, -, -, -, -, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  -- `CSig > 0`, since `0 < sig (i + 1) ≤ √CSig N^(β/2)`.
  obtain ⟨hs1, -, hσ1'⟩ := hS2 (i + 1) (by omega) (by omega)
  have hC : 0 < W.CSig := by
    by_contra hneg
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hneg), zero_mul] at hσ1'
    linarith
  -- For `CW ≤ 0` the left side is nonpositive.
  rcases le_or_gt W.CW 0 with hCW0 | hCW
  · have hs2 := (hS2 (i + 2) (by omega) him).1
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hCW0 hs1.le) hs2.le).trans
      (mul_nonneg hε.le (Real.rpow_nonneg (zero_le_one.trans (one_le_N P N1 h0 h1 (i + 2))) _))
  set y := N P N1 (i + 1) with hy
  have hy1 : 1 ≤ y := one_le_N P N1 h0 h1 (i + 1)
  have hypos : 0 < y := zero_lt_one.trans_le hy1
  have hyN : N1 ≤ y := Construction.Cascade.OrderChoice.N1_le_N P h1 (Nat.le_add_left 1 i)
  set q : ℝ := (Q P (i + 2) : ℝ) with hq
  have hq17 : (17 : ℝ) ≤ q := by
    have hQ : P.q0 + 2 ≤ Q P (i + 2) := q0_add_two_le_Q P i
    have hq0 := hP.q0_large
    have : (202 : ℕ) ≤ Q P (i + 2) := by omega
    have : (202 : ℝ) ≤ q := by rw [hq]; exact_mod_cast this
    linarith
  obtain ⟨-, -, hσ1⟩ := hS2 (i + 1) (by omega) (by omega)
  obtain ⟨-, -, hσ2⟩ := hS2 (i + 2) (by omega) him
  have e1 : N P N1 (i + 2) ^ (beta / 2) = y ^ (q * (beta / 2)) := N_add_two_rpow P N1 i hypos.le _
  have e2 : N P N1 (i + 2) ^ beta = y ^ (q * beta) := N_add_two_rpow P N1 i hypos.le _
  rw [e1] at hσ2
  rw [e2]
  have hz0 : 0 ≤ y ^ (q * (beta / 2)) := Real.rpow_nonneg hypos.le _
  have hb0 : 0 ≤ y ^ (beta / 2) := Real.rpow_nonneg hypos.le _
  have hkey : W.CW * W.CSig * y ^ (beta / 2) ≤ εs * y ^ (q * (beta / 2)) := by
    have hexp : y ^ (1 + beta / 2) ≤ y ^ (q * (beta / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num [beta]; linarith)
    have hsplit : y ^ (1 + beta / 2) = y * y ^ (beta / 2) := by
      rw [Real.rpow_add hypos, Real.rpow_one]
    have hKC : W.CW * W.CSig ≤ εs * y := by
      rw [div_le_iff₀ hε] at hN3
      nlinarith
    calc W.CW * W.CSig * y ^ (beta / 2) ≤ (εs * y) * y ^ (beta / 2) :=
          mul_le_mul_of_nonneg_right hKC hb0
      _ = εs * y ^ (1 + beta / 2) := by rw [hsplit]; ring
      _ ≤ εs * y ^ (q * (beta / 2)) := mul_le_mul_of_nonneg_left hexp hε.le
  have hsq : y ^ (q * beta) = y ^ (q * (beta / 2)) * y ^ (q * (beta / 2)) := by cas
  rw [hsq]
  have hσ2' : 0 ≤ sig (i + 2) := (hS2 (i + 2) (by omega) him).1.le
  calc W.CW * sig (i + 1) * sig (i + 2)
      ≤ W.CW * (Real.sqrt W.CSig * y ^ (beta / 2)) * (Real.sqrt W.CSig * y ^ (q * (beta / 2))) := by
        gcongr
    _ = (W.CW * (Real.sqrt W.CSig * Real.sqrt W.CSig) * y ^ (beta / 2)) * y ^ (q * (beta / 2)) := by
        ring
    _ = (W.CW * W.CSig * y ^ (beta / 2)) * y ^ (q * (beta / 2)) := by grind
    _ ≤ (εs * y ^ (q * (beta / 2))) * y ^ (q * (beta / 2)) := mul_le_mul_of_nonneg_right hkey hz0
    _ = εs * (y ^ (q * (beta / 2)) * y ^ (q * (beta / 2))) := by ring

/-- The second block of S8: the base quantities `A0`, `Cpsi`, `CW sigma0`, `zetaHi sigma0` and
`sigma0^2` are small against `Π 1`. -/
private theorem blockII {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2)
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1) :
    (P.A0 ≤ εs * gaugePi P N1 1 ∧ P.Cpsi + 2 * W.CW * P.sigma0 ≤ gaugePi P N1 1 ∧
      1 ≤ gaugePi P N1 1 ∧ W.zetaHi ≤ gaugePi P N1 1 ∧
      W.CW * P.sigma0 ≤ εs * gaugePi P N1 1 ∧ P.Cpsi ≤ εs * gaugePi P N1 1) ∧
    (W.zetaHi * P.sigma0 ≤ εs * gaugePi P N1 1 ∧ P.sigma0 ^ 2 ≤ εs * gaugePi P N1 1) ∧
    P.sigma0 ≤ gaugePi P N1 1 := by
  obtain ⟨_, hx, -, -, -, -, -, hK1, -, -, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hCW := CW_pos hW
  have hζ := zetaHi_pos hW
  have hσ0 : 1 ≤ P.sigma0 := one_le_sigma0 hP
  have hA0 : 1 ≤ P.A0 := hP.one_le_A0
  have habs := le_abs_self P.Cpsi
  have habs0 := abs_nonneg P.Cpsi
  set G := gaugePi P N1 1
  set x := Real.log N1 with hxdef
  have hGx : x ≤ G := by
    have hG1 : G = P.N0 ^ 4 * x ^ 10 := rfl
    rw [hG1]
    have hx10 : x ≤ x ^ 10 := le_self_pow₀ hx (by norm_num)
    have hN04 : 1 ≤ P.N0 ^ 4 := one_le_pow₀ h0
    calc x = 1 * x := (one_mul x).symm
      _ ≤ P.N0 ^ 4 * x ^ 10 := mul_le_mul hN04 hx10 (zero_le_one.trans hx) (zero_le_one.trans hN04)
  have hKx : bigK1 W P ≤ εs * x := by rwa [div_le_iff₀' hε] at hK1
  have hKG : bigK1 W P ≤ εs * G := hKx.trans (mul_le_mul_of_nonneg_left hGx hε.le)
  have hεG : εs * G ≤ G := by nlinarith
  have hb : bigK1 W P = P.A0 + |P.Cpsi| + 2 * W.CW * P.sigma0 + 1 + W.zetaHi +
      W.zetaHi * P.sigma0 :=
    rfl
  have hCWσ : 0 ≤ W.CW * P.sigma0 := by positivity
  have hζσ : 0 ≤ W.zetaHi * P.sigma0 := by positivity
  have hσsq : P.sigma0 ^ 2 = P.A0 := by
    change Real.sqrt P.A0 ^ 2 = P.A0
    exact Real.sq_sqrt (by linarith)
  have hσA : P.sigma0 ≤ P.sigma0 ^ 2 := by nlinarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- Beyond the S8 threshold, `Π 1 ≤ Π j` for `j ≥ 1`. -/
private theorem gaugePi_one_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    (hP : P.Admissible) (hN : Real.exp (thresholdS8 W P εs) ≤ N1) (j : ℕ) (hj : 1 ≤ j) :
    gaugePi P N1 1 ≤ gaugePi P N1 j := by
  obtain ⟨h1, _, -, -, -, -, -, -, hN0, -, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [gaugePi_succ, gaugePi_succ]
  have hNi : P.N0 ≤ N P N1 i := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi]; exact le_rfl
    · exact hN0.trans (Construction.Cascade.OrderChoice.N1_le_N P h1 hi)
  have hlog : Real.log (N P N1 1) ≤ Real.log (N P N1 (i + 1)) :=
    log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
  have hl0 : 0 ≤ Real.log (N P N1 1) := log_N_nonneg P N1 h0 h1 1
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans h0) hNi 4)
    (pow_le_pow_left₀ hl0 hlog 10) (pow_nonneg hl0 10)
    (pow_nonneg (zero_le_one.trans (one_le_N P N1 h0 h1 i)) 4)

/-- Beyond the S8 threshold, the gauges increase. -/
private theorem gaugePi_le_succ {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    (hP : P.Admissible) (hN : Real.exp (thresholdS8 W P εs) ≤ N1) (j : ℕ) (hj : 1 ≤ j) :
    gaugePi P N1 j ≤ gaugePi P N1 (j + 1) := by
  obtain ⟨h1, _, -, -, -, -, -, -, hN0, -, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [gaugePi_succ, gaugePi_succ]
  have hNi : N P N1 i ≤ N P N1 (i + 1) := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi]; exact hN0
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact N_succ_le P N1 h0 h1 i'
  have hlog : Real.log (N P N1 (i + 1)) ≤ Real.log (N P N1 (i + 1 + 1)) :=
    log_N_succ_le P N1 h0 h1 i
  have hl0 : 0 ≤ Real.log (N P N1 (i + 1)) := log_N_nonneg P N1 h0 h1 (i + 1)
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one_le_N P N1 h0 h1 i)) hNi 4)
    (pow_le_pow_left₀ hl0 hlog 10) (pow_nonneg hl0 10)
    (pow_nonneg (zero_le_one.trans (one_le_N P N1 h0 h1 (i + 1))) 4)

/-- For `j ≥ 2`, the rate is nonnegative and at most the steered rate `rateX`. -/
private theorem rate_le_rateX {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hε2 : εs ≤ 1 / 2) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hS5 : SchedS5 W P εs N1 k m) (j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m) :
    0 ≤ rateAlong P N1 k sig j ∧
    rateAlong P N1 k sig j ≤ rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) j := by
  obtain ⟨hs0, hsε, -, -, -, -, -⟩ := hS3.1 j hj hjm
  obtain ⟨hLpos, hεL, -, -, -, -⟩ := hS5.1 j (by omega) hjm
  have hL1 : 1 ≤ logGain P N1 k j := by nlinarith
  have hσ : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
  have hsin : 0 < Real.sin (tiltAlong P N1 k sig j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hΓ : 0 ≤ rateAlong P N1 k sig j := by
    rw [rateAlong_eq]; exact (mul_pos hσ hsin).le
  refine ⟨hΓ, ?_⟩
  change rateAlong P N1 k sig j ≤ steerRateAlong P N1 k j * rateAlong P N1 k sig j
  rw [steerRateAlong_eq P N1 k j hj]
  exact le_mul_of_one_le_left hΓ hL1

/-- For the first stage with `Lambda1 ≥ 1`, the rate is nonnegative and at most `rateX`. -/
private theorem rate_le_rateX_one {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {n : ℕ} (hP : P.Admissible) (hclk : SchedClockLaw W P N1 sig n)
    (hΛ : 1 ≤ P.Lambda1) :
    0 ≤ rateAlong P N1 k sig 1 ∧
    rateAlong P N1 k sig 1 ≤ rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 := by
  have hΓ : 0 ≤ rateAlong P N1 k sig 1 := by
    rw [rateAlong_one, clock_zero hclk]
    have hsin : 0 < Real.sin P.sStar :=
      Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
    exact mul_nonneg (Real.sqrt_nonneg _) hsin.le
  refine ⟨hΓ, ?_⟩
  change rateAlong P N1 k sig 1 ≤ steerRateAlong P N1 k 1 * rateAlong P N1 k sig 1
  rw [steerRateAlong_one]
  exact le_mul_of_one_le_left hΓ hΛ

/-- `rateX (i + 2) ≤ logGain (i + 2)^2 sig i`. -/
private theorem rateX_two_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS5 : SchedS5 W P εs N1 k m) (i : ℕ) (him : i + 2 ≤ m) :
    rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i + 2) ≤
      logGain P N1 k (i + 2) ^ 2 * sig i := by
  obtain ⟨hLpos, -, -, -, -, -⟩ := hS5.1 (i + 2) (by omega) him
  obtain ⟨-, hup⟩ := rate_window hclk (i + 2) (by omega) him hLpos.le
  have e : i + 2 - 2 = i := by omega
  rw [e] at hup
  change steerRateAlong P N1 k (i + 2) * rateAlong P N1 k sig (i + 2) ≤ _
  rw [steerRateAlong_eq P N1 k (i + 2) (by omega)]
  calc logGain P N1 k (i + 2) * rateAlong P N1 k sig (i + 2)
      ≤ logGain P N1 k (i + 2) * (logGain P N1 k (i + 2) * sig i) :=
        mul_le_mul_of_nonneg_left hup hLpos.le
    _ = logGain P N1 k (i + 2) ^ 2 * sig i := by ring

/-- `rateX (i + 2) ≥ 23/24 logGain (i + 2)^2 sig i`. -/
private theorem rateX_two_ge {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hε2 : εs ≤ 1 / 2) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hS5 : SchedS5 W P εs N1 k m) (i : ℕ) (him : i + 2 ≤ m) :
    23 / 24 * (logGain P N1 k (i + 2) ^ 2 * sig i) ≤
      rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i + 2) := by
  obtain ⟨hLpos, -, -, -, -, -⟩ := hS5.1 (i + 2) (by omega) him
  obtain ⟨hs0, hsε, -, -, -, -, -⟩ := hS3.1 (i + 2) (by omega) him
  obtain ⟨hlow, -⟩ := rate_window hclk (i + 2) (by omega) him hLpos.le
  have e : i + 2 - 2 = i := by omega
  rw [e] at hlow
  have hσ : 0 ≤ sig i := by
    have := clock_pred_two_nonneg hclk (i + 2) (by omega) him
    rwa [e] at this
  set s := tiltAlong P N1 k sig (i + 2)
  set L := logGain P N1 k (i + 2)
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hcoef : (23 : ℝ) / 24 ≤ 1 - s ^ 2 / 6 := by linarith
  have hLσ : 0 ≤ L * sig i := mul_nonneg hLpos.le hσ
  change 23 / 24 * (L ^ 2 * sig i) ≤ steerRateAlong P N1 k (i + 2) * rateAlong P N1 k sig (i + 2)
  rw [steerRateAlong_eq P N1 k (i + 2) (by omega)]
  calc 23 / 24 * (L ^ 2 * sig i) = L * (23 / 24 * (L * sig i)) := by ring
    _ ≤ L * ((1 - s ^ 2 / 6) * (L * sig i)) := by cas
    _ ≤ L * rateAlong P N1 k sig (i + 2) := mul_le_mul_of_nonneg_left hlow hLpos.le

/-- `0 ≤ rateX 1 ≤ Lambda1 sig 0`. -/
private theorem rateX_one_le {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {n : ℕ} (hP : P.Admissible) (hclk : SchedClockLaw W P N1 sig n) :
    0 ≤ rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 ∧
    rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 ≤ P.Lambda1 * sig 0 := by
  have hσ0 : 0 ≤ sig 0 := by rw [clock_zero hclk]; exact Real.sqrt_nonneg _
  have hΛ := hP.Lambda1_pos
  have hsin0 : 0 ≤ Real.sin P.sStar :=
    (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith [hP.sStar_lt_one, Real.pi_gt_three])).le
  have hsin1 : Real.sin P.sStar ≤ 1 := Real.sin_le_one _
  have hX : rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 =
      P.Lambda1 * (sig 0 * Real.sin P.sStar) := by rfl
  rw [hX]
  constructor
  · exact mul_nonneg hΛ.le (mul_nonneg hσ0 hsin0)
  · apply mul_le_mul_of_nonneg_left _ hΛ.le
    calc sig 0 * Real.sin P.sStar ≤ sig 0 * 1 := mul_le_mul_of_nonneg_left hsin1 hσ0
      _ = sig 0 := mul_one _

/-- For an admissible design and `k`, the log gain at least doubles from one stage to the next. -/
private theorem logGain_double {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hP : P.Admissible)
    (hk : KAdmissible P k) (h1 : 1 ≤ N1) (i : ℕ) (hi : 1 ≤ i) :
    2 * logGain P N1 k i ≤ logGain P N1 k (i + 1) := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  apply logGain_succ_ge P N1 k hk h0 h1 2 (by norm_num) i hi
  have hQ : (2 : ℝ) ≤ (Q P i : ℝ) := by
    have : 2 ≤ Q P i := by unfold Q; have := hP.q0_large; omega
    exact_mod_cast this
  have hQs : (Q P (i + 1) : ℝ) = (Q P i : ℝ) + 1 := by
    rw [Q_succ]; push_cast; ring
  rw [hQs]
  unfold beta
  nlinarith

/-- The steered rates grow by at least `1/εs` per stage: `rateX i ≤ εs rateX (i + 1)`. -/
private theorem rateX_ratio {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2)
    (hk : KAdmissible P k) (hN : Real.exp (thresholdS8 W P εs) ≤ N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) (hS1 : SchedS1 εs sig m)
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hS5 : SchedS5 W P εs N1 k m) (i : ℕ) (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ≤
      εs * rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i + 1) := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, hΛ1, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have _hW := hW
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · have hi1 : i = 1 := by omega
    subst hi1
    obtain ⟨-, hX1⟩ := rateX_one_le (k := k) hP hclk
    have hX2 := rateX_two_ge hε2 hclk hS3 hS5 0 (by omega)
    obtain ⟨hL2pos, hεL2, h5log, -, -, -⟩ := hS5.1 2 (by omega) (by omega)
    have hlog2 : Real.log N1 ≤ Real.log (N P N1 2) := log_N1_le_log_N P N1 h0 h1 2 (by omega)
    have hσ0 : 0 ≤ sig 0 := by rw [clock_zero hclk]; exact Real.sqrt_nonneg _
    set L := logGain P N1 k 2
    have hΛL : P.Lambda1 ≤ εs * (23 / 24 * L ^ 2) := by nlinarith
    calc rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 ≤ P.Lambda1 * sig 0 := hX1
      _ ≤ (εs * (23 / 24 * L ^ 2)) * sig 0 := mul_le_mul_of_nonneg_right hΛL hσ0
      _ = εs * (23 / 24 * (L ^ 2 * sig 0)) := by ring
      _ ≤ εs * rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (0 + 2) :=
          mul_le_mul_of_nonneg_left hX2 hε.le
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    have hup := rateX_two_le hclk hS5 i' (by omega)
    have hlo := rateX_two_ge hε2 hclk hS3 hS5 (i' + 1) (by omega)
    obtain ⟨-, hsep⟩ := hS1.1 (i' + 1) (by omega) (by omega)
    have e : i' + 1 - 1 = i' := by omega
    rw [e] at hsep
    obtain ⟨hLpos, -, -, -, -, -⟩ := hS5.1 (i' + 2) (by omega) (by omega)
    have hdbl := logGain_double hP hk h1 (i' + 2) (by omega)
    have hσ1 : 0 ≤ sig (i' + 1) := (SchedClockLaw.pos hclk (j := i' + 1) (by omega) (by omega)).le
    set L := logGain P N1 k (i' + 2)
    set L' := logGain P N1 k (i' + 2 + 1)
    have hLL : L ^ 2 ≤ 23 / 24 * L' ^ 2 := by nlinarith
    calc rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i' + 2) ≤ L ^ 2 * sig i' := hup
      _ ≤ L ^ 2 * (εs * sig (i' + 1)) := mul_le_mul_of_nonneg_left hsep (sq_nonneg _)
      _ = εs * (L ^ 2 * sig (i' + 1)) := by ring
      _ ≤ εs * (23 / 24 * L' ^ 2 * sig (i' + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          exact mul_le_mul_of_nonneg_right hLL hσ1
      _ = εs * (23 / 24 * (L' ^ 2 * sig (i' + 1))) := by ring
      _ ≤ εs * rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i' + 1 + 2) :=
          mul_le_mul_of_nonneg_left hlo hε.le

/-- If `X i ≤ εs X (i + 1)`, then `X i ≤ εs^n X (i + n)`. -/
private theorem chain_of_ratio {X : ℕ → ℝ} {εs : ℝ} {m : ℕ} (hε : 0 ≤ εs)
    (hratio : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → X i ≤ εs * X (i + 1)) :
    ∀ n i : ℕ, 1 ≤ i → i + n ≤ m → X i ≤ εs ^ n * X (i + n) := by
  intro n
  induction n with
  | zero => intro i _ _; simp
  | succ n ih =>
    intro i hi hin
    have h1 := hratio i hi (by omega)
    have h2 := ih (i + 1) (by omega) (by omega)
    have e : i + 1 + n = i + (n + 1) := by omega
    rw [e] at h2
    calc X i ≤ εs * X (i + 1) := h1
      _ ≤ εs * (εs ^ n * X (i + (n + 1))) := mul_le_mul_of_nonneg_left h2 hε
      _ = εs ^ (n + 1) * X (i + (n + 1)) := by rw [pow_succ]; ring

/-- For `εs ≤ 1/2`, `Σ_{1 ≤ i ≤ j + 1} εs^{j + 2 - i}` lies in `[0, 1]`. -/
private theorem geom_tail_le_one {εs : ℝ} (hε : 0 ≤ εs) (hε2 : εs ≤ 1 / 2) :
    ∀ j : ℕ, (∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 2 - i)) ≤ 1 ∧
      0 ≤ ∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 2 - i) := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
    norm_num
    exact ⟨by linarith, hε⟩
  | succ j ih =>
    obtain ⟨ih1, _⟩ := ih
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1 + 1)]
    have hlast : εs ^ (j + 1 + 2 - (j + 1 + 1)) = εs := by norm_num
    have hsum : (∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 1 + 2 - i)) =
        εs * ∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 2 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show j + 1 + 2 - i = (j + 2 - i) + 1 by omega, pow_succ]
      ring
    rw [hlast, hsum]
    constructor
    · nlinarith
    · positivity

/-- `rateX (j + 1) ≤ εs Π j`. -/
private theorem rateX_top {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs)
    (hN : Real.exp (thresholdS8 W P εs) ≤ N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) (hS1 : SchedS1 εs sig m)
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hS5 : SchedS5 W P εs N1 k m) (j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m) :
    rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (j + 1) ≤ εs * gaugePi P N1 j := by
  obtain ⟨h1, hx, -, hNK, -, -, -, -, -, -, hQ4⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hC := CSig_pos hW
  have hK1 := one_le_bigK hW P
  rcases Nat.lt_or_ge j 2 with hlt | hge
  · have hj1 : j = 1 := by omega
    subst hj1
    have hup := rateX_two_le hclk hS5 0 (by omega)
    obtain ⟨-, -, h2⟩ := hS3.2.2 2 (by omega) hjm
    obtain ⟨-, hL2⟩ := h2 le_rfl
    have e21 : N P N1 (2 - 1) = N1 := rfl
    rw [e21] at hL2
    have hσ0 : sig 0 = Real.sqrt P.A0 := clock_zero hclk
    obtain ⟨hL2pos, -, -, -, -, -⟩ := hS5.1 2 (by omega) hjm
    set x := Real.log N1 with hxdef
    set L := logGain P N1 k 2 with hL
    have hG : gaugePi P N1 1 = P.N0 ^ 4 * x ^ 10 := rfl
    have hA : 0 ≤ Real.sqrt P.A0 := Real.sqrt_nonneg _
    have hQx : (Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 ≤ εs * x := by rwa [div_le_iff₀' hε] at hQ4
    have hLsq : L ^ 2 ≤ (Q P 2 : ℝ) ^ 4 * x ^ 2 := by
      have := pow_le_pow_left₀ hL2pos.le hL2 2
      calc L ^ 2 ≤ ((Q P 2 : ℝ) ^ 2 * x) ^ 2 := this
        _ = (Q P 2 : ℝ) ^ 4 * x ^ 2 := by ring
    have hx3 : x ^ 3 ≤ x ^ 10 := pow_le_pow_right₀ hx (by norm_num)
    have hN04 : 1 ≤ P.N0 ^ 4 := one_le_pow₀ h0
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hup' : rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 2 ≤ L ^ 2 * sig 0 := hup
    rw [hσ0] at hup'
    change rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 2 ≤ εs * gaugePi P N1 1
    rw [hG]
    calc rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 2 ≤ L ^ 2 * Real.sqrt P.A0 := hup'
      _ ≤ ((Q P 2 : ℝ) ^ 4 * x ^ 2) * Real.sqrt P.A0 := mul_le_mul_of_nonneg_right hLsq hA
      _ = ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) * x ^ 2 := by ring
      _ ≤ (εs * x) * x ^ 2 := mul_le_mul_of_nonneg_right hQx (sq_nonneg _)
      _ = εs * (1 * x ^ 3) := by ring
      _ ≤ εs * (P.N0 ^ 4 * x ^ 10) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          exact mul_le_mul hN04 hx3 (pow_nonneg hx0 3) (zero_le_one.trans hN04)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have hup := rateX_two_le hclk hS5 (i + 1) (by omega)
    obtain ⟨-, hLsq3, h3⟩ := hS3.2.2 (i + 3) (by omega) (by omega)
    obtain ⟨hQ3, -⟩ := h3 (by omega)
    have e31 : i + 3 - 1 = i + 2 := by omega
    rw [e31] at hQ3
    have hlog3 : Real.log (N P N1 (i + 3)) = (Q P (i + 3) : ℝ) * Real.log (N P N1 (i + 2)) :=
      log_N_add_two P N1 (i + 1)
    set y := N P N1 (i + 1) with hy
    set ly := Real.log (N P N1 (i + 2)) with hly
    set L := logGain P N1 k (i + 3) with hL
    have hy1 : 1 ≤ y := one_le_N P N1 h0 h1 (i + 1)
    have hypos : 0 < y := zero_lt_one.trans_le hy1
    have hyN : N1 ≤ y :=
      Construction.Cascade.OrderChoice.N1_le_N P h1 (Nat.le_add_left 1 i)
    have hly1 : 1 ≤ ly := hx.trans (log_N1_le_log_N P N1 h0 h1 (i + 2) (by omega))
    have hly0 : 0 ≤ ly := zero_le_one.trans hly1
    obtain ⟨hLpos, -, -, -, -, -⟩ := hS5.1 (i + 3) (by omega) (by omega)
    have hlogle : Real.log (N P N1 (i + 3)) ≤ ly ^ 2 := by
      rw [hlog3, sq]
      exact mul_le_mul_of_nonneg_right hQ3 hly0
    have hL4 : L ≤ ly ^ 4 := by
      have hl0 : 0 ≤ Real.log (N P N1 (i + 3)) := log_N_nonneg P N1 h0 h1 (i + 3)
      calc L ≤ Real.log (N P N1 (i + 3)) ^ 2 := hLsq3
        _ ≤ (ly ^ 2) ^ 2 := pow_le_pow_left₀ hl0 hlogle 2
        _ = ly ^ 4 := by ring
    have hL2 : L ^ 2 ≤ ly ^ 10 := by
      calc L ^ 2 ≤ (ly ^ 4) ^ 2 := pow_le_pow_left₀ hLpos.le hL4 2
        _ = ly ^ 8 := by ring
        _ ≤ ly ^ 10 := pow_le_pow_right₀ hly1 (by norm_num)
    have hSge1 : 1 ≤ sig (i + 1) := hS1.2.1 (i + 1) (by omega)
    have hwin : sig (i + 1) ^ 2 ≤ W.CSig * y ^ beta := (hclk.2 (i + 1) (by omega) (by omega)).2.2
    have hyβ : y ^ beta ≤ y := rpow_beta_le_self hy1
    have hσ : sig (i + 1) ≤ W.CSig * y := by
      have hS2 : sig (i + 1) ≤ sig (i + 1) ^ 2 := by nlinarith
      exact hS2.trans (hwin.trans (mul_le_mul_of_nonneg_left hyβ hC.le))
    have hCε : W.CSig ≤ εs * y := by
      have hKC : bigK W P * W.CSig ≤ εs * N1 := by rw [div_le_iff₀ hε] at hNK; linarith
      nlinarith
    have hσ4 : sig (i + 1) ≤ εs * y ^ 4 := by
      have hy4 : y * y ≤ y ^ 4 := by
        have hyy : 1 ≤ y * y := by nlinarith
        calc y * y = (y * y) * 1 := (mul_one _).symm
          _ ≤ (y * y) * (y * y) := mul_le_mul_of_nonneg_left hyy (by positivity)
          _ = y ^ 4 := by ring
      calc sig (i + 1) ≤ W.CSig * y := hσ
        _ ≤ (εs * y) * y := mul_le_mul_of_nonneg_right hCε hypos.le
        _ = εs * (y * y) := by ring
        _ ≤ εs * y ^ 4 := mul_le_mul_of_nonneg_left hy4 hε.le
    have hG : gaugePi P N1 (i + 2) = y ^ 4 * ly ^ 10 := gaugePi_succ P N1 (i + 1)
    rw [show i + 2 + 1 = i + 1 + 2 by omega, hG]
    calc rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i + 1 + 2) ≤
          L ^ 2 * sig (i + 1) := hup
      _ ≤ ly ^ 10 * (εs * y ^ 4) :=
          mul_le_mul hL2 hσ4 (zero_le_one.trans hSge1) (pow_nonneg hly0 10)
      _ = εs * (y ^ 4 * ly ^ 10) := by ring

/-- For valid windows and an admissible design, beyond some `Nstar` the clock law with S2, S3 and S5
implies the schedule fact S8. -/
theorem sched_S8_of (W : LemmaSWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS1 εs sig m →
      SchedS2 W P N1 sig m →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
      SchedS5 W P εs N1 k m →
      SchedS8 W P εs N1 sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
        (steerRateAlong P N1 k) m := by
  refine ⟨Real.exp (thresholdS8 W P εs), fun N1 hN k hk sig m hclk hS1 hS2 hS3 hS5 ↦ ?_⟩
  obtain ⟨h1, hx, -⟩ := thresholds hN
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  refine ⟨?_, ?_, fun _ ↦ (blockII hW hP hε hε2 hN).1, fun j hj _ ↦ gaugePi_one_le hP hN j hj,
    fun j hj hjm ↦ (rate_le_rateX hε2 hclk hS3 hS5 j hj hjm).2,
    fun _ hΛ ↦ (rate_le_rateX_one hP hclk hΛ).2, ?_, ?_⟩
  · intro j hj2 hjm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have e : i + 2 - 1 = i + 1 := by omega
    rw [e]
    exact blockI hW hP hε hε2 hN hclk hS1 hS5 i hjm
  · intro j hj1 hjm
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · have hj : j = 1 := by omega
      subst hj
      exact blockIp_one hW hε hN hclk hS2 hjm
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have e : i + 2 - 1 = i + 1 := by omega
      rw [e]
      exact blockIp_two hP hε hN hS2 i (by omega)
  · intro j hj hjm
    have hratio : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
        rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ≤
          εs * rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (i + 1) :=
      fun i hi him ↦ rateX_ratio hW hP hε hε2 hk hN hclk hS1 hS3 hS5 i hi him
    have hnn : ∀ i : ℕ, 1 ≤ i → i ≤ m →
        0 ≤ rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i := by
      intro i hi him
      rcases Nat.lt_or_ge i 2 with hlt | hge
      · have hi1 : i = 1 := by omega
        subst hi1
        exact (rateX_one_le (k := k) hP hclk).1
      · obtain ⟨hΓ, hle⟩ := rate_le_rateX hε2 hclk hS3 hS5 i hge him
        exact hΓ.trans hle
    have htop := rateX_top hW hP hε hN hclk hS1 hS3 hS5 j hj hjm
    obtain ⟨-, hG0⟩ := N4_le_gaugePi P N1 h0 h1 hx (j - 1)
    have ej : j - 1 + 1 = j := by omega
    rw [ej] at hG0
    have hεG : εs * gaugePi P N1 j ≤ gaugePi P N1 j := by nlinarith
    have hchain := chain_of_ratio hε.le hratio
    have hXi : ∀ i : ℕ, 1 ≤ i → i ≤ j + 1 →
        rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ≤
          εs ^ (j + 1 - i) * (εs * gaugePi P N1 j) := by
      intro i hi hij
      have := hchain (j + 1 - i) i hi (by omega)
      have e : i + (j + 1 - i) = j + 1 := by omega
      rw [e] at this
      exact this.trans (mul_le_mul_of_nonneg_left htop (pow_nonneg hε.le _))
    refine ⟨?_, htop, ?_, ?_⟩
    · have := hratio j hj hjm
      have hX0 := hnn (j + 1) (by omega) hjm
      nlinarith
    · intro i hi hij
      exact (hXi i hi hij).trans (mul_le_mul_of_nonneg_left hεG (pow_nonneg hε.le _))
    · intro n hn
      have hn0 : n ≠ 0 := by omega
      set G := gaugePi P N1 j
      have hterm : ∀ i ∈ Finset.Icc 1 (j + 1),
          rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ^ n ≤
            εs ^ (j + 2 - i) * G ^ n := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hX0 := hnn i hi.1 (by omega)
        have hb := hXi i hi.1 hi.2
        have e : εs ^ (j + 1 - i) * (εs * G) = εs ^ (j + 2 - i) * G := by
          rw [show j + 2 - i = (j + 1 - i) + 1 by omega, pow_succ]; ring
        rw [e] at hb
        have hq0 : 0 ≤ εs ^ (j + 2 - i) := pow_nonneg hε.le _
        have hq1 : εs ^ (j + 2 - i) ≤ 1 := pow_le_one₀ hε.le (by linarith)
        calc rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ^ n
            ≤ (εs ^ (j + 2 - i) * G) ^ n := pow_le_pow_left₀ hX0 hb n
          _ = (εs ^ (j + 2 - i)) ^ n * G ^ n := by rw [mul_pow]
          _ ≤ εs ^ (j + 2 - i) * G ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 hn0) (pow_nonneg hG0 n)
      obtain ⟨hgeom, -⟩ := geom_tail_le_one hε.le hε2 j
      calc (∑ i ∈ Finset.Icc 1 (j + 1), rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) i ^ n)
          ≤ ∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 2 - i) * G ^ n := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.Icc 1 (j + 1), εs ^ (j + 2 - i)) * G ^ n := by rw [Finset.sum_mul]
        _ ≤ 1 * G ^ n := mul_le_mul_of_nonneg_right hgeom (pow_nonneg hG0 n)
        _ = G ^ n := one_mul _
  · have hσ0 : sig 0 = P.sigma0 := clock_zero hclk
    refine ⟨fun _ ↦ ?_, fun j _ ↦ zero_lt_one.trans_le (one_le_N P N1 h0 h1 j), ?_,
      fun j hj _ ↦ gaugePi_le_succ hP hN j hj⟩
    · rw [hσ0]; exact (blockII hW hP hε hε2 hN).2.1
    · intro j hj hjm
      rcases Nat.lt_or_ge j 2 with hlt | hge
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [rateAlong_one, hσ0]
        have hσpos : 0 ≤ P.sigma0 := zero_le_one.trans (one_le_sigma0 hP)
        calc P.sigma0 * Real.sin P.sStar ≤ P.sigma0 * 1 :=
            mul_le_mul_of_nonneg_left (Real.sin_le_one _) hσpos
          _ = P.sigma0 := mul_one _
          _ ≤ gaugePi P N1 1 := (blockII hW hP hε hε2 hN).2.2
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
        obtain ⟨-, hSG, -⟩ := blockI hW hP hε hε2 hN hclk hS1 hS5 i hjm
        have hSpos : 0 ≤ sig (i + 1) := zero_le_one.trans (hS1.2.1 (i + 1) (by omega))
        rw [rateAlong_eq]
        have e : i + 2 - 1 = i + 1 := by omega
        rw [e]
        calc sig (i + 1) * Real.sin (tiltAlong P N1 k sig (i + 2)) ≤ sig (i + 1) * 1 :=
            mul_le_mul_of_nonneg_left (Real.sin_le_one _) hSpos
          _ = sig (i + 1) := mul_one _
          _ ≤ gaugePi P N1 (i + 2) := hSG

end ScheduleItemsS2c
end StageAux
end Skeleton
end AffineCore
