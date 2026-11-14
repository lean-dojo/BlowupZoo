/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamConvolution
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.LayerSup
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket
import BoussinesqBlowup.Layer.TimeRates.Force.Ends
import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Layer.TimeRates.Force.Total.Quadratic

/-!
# Time rates of the whole layer force

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_transport_aux_aω`: Arithmetic for
  `time_rates_force_good_transport_aux_glue`: the vorticity envelope size of the `i`-th time
  derivative of piece `jp ≤ Mβ`, times its vorticity scale `ν 2^jp`, is at most a gauge power times
  `N^β (N L (1 + Cbj lg^Cbj G))^i`.
* `time_rates_force_good_transport_aux_book`: The Leibniz bookkeeping of the transport term: the sum
  over the splittings of `j'` time derivatives, where the remainder factor costs `KT0 L^n1` and the
  realized piece `Gz0 (N L q₂)^(j' - n1)`, is at most `2^(k+2) (k + 1) KT0 Gz0 q₂^k X0^(k+1) L^j'
  N^(k+1)`.
* `time_rates_force_good_transport_aux_glue`: Plugs the constants of the transport term into the
  Leibniz sum: with the envelope sizes `Aω` of the piece, its time rows `Gz` built from them by the
  phase rate `Φ`, and the Taylor remainder factor `T2 = 4γ N^(-2β)`, the sum over the splittings of
  `j'` time derivatives is at most `L^j' N^(-1/4) / 16`.
* `time_rates_force_good_transport_aux_term`: One Leibniz term of the transport term.
* `time_rates_force_aux_slice`: A time derivative of a jointly smooth family is smooth in space, and
  at every point `x` the function `s ↦ F s x` is `C^n` within `[a, b]` at `t`.
* `time_rates_force_aux_sliceZero`: If a family vanishes outside a compact closed set `K` at every
  time of `[a, b]`, so does each of its time derivatives, which is then compactly supported.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Arithmetic for `time_rates_force_good_transport_aux_glue`: the vorticity envelope size of the
`i`-th time derivative of piece `jp ≤ Mβ`, times its vorticity scale `ν 2^jp`, is at most a gauge
power times `N^β (N L (1 + Cbj lg^Cbj G))^i`. -/
theorem time_rates_force_good_transport_aux_aω (i Mβ jp : ℕ) (N lg G L ν σ E₁ Cωi CωS Cbj β : ℝ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hG1 : 1 ≤ G) (hL : 1 ≤ L) (hν : ν ≤ N * G)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ G)
    (hE0 : 0 ≤ E₁) (hE : E₁ ≤ 2 * N ^ (-1 + β)) (hβ0 : 0 < β) (hβ : 2 * β ≤ 1) (hC0 : 0 ≤ Cωi)
    (hC : Cωi ≤ CωS)
    (hCb : 0 ≤ Cbj) (hjp : jp ≤ Mβ) :
    ν * 2 ^ jp * (((1 : ℕ) : ℝ) *
      (Cωi * lg ^ Cωi * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ * N ^ (2 * β * (i : ℝ)))) ≤
      (2 * 2 ^ Mβ * G * CωS * lg ^ CωS) * N ^ β * (N * L * (1 + Cbj * lg ^ Cbj * G)) ^ i := by
  have hNpos : 0 < N := by linarith
  have hlgpos : 0 < lg := by linarith
  have h1 : ν * 2 ^ jp ≤ N * G * 2 ^ Mβ :=
    mul_le_mul hν (pow_le_pow_right₀ (by norm_num) hjp) (by positivity) (by positivity)
  have h2 : Cωi * lg ^ Cωi ≤ CωS * lg ^ CωS :=
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hlg hC)
      (Real.rpow_nonneg hlgpos.le _) (hC0.trans hC)
  have hr₁ : 0 ≤ 1 + Cbj * lg ^ Cbj * G := by positivity
  have h3 : L + Cbj * lg ^ Cbj * L * σ ≤ L * (1 + Cbj * lg ^ Cbj * G) := by
    have : Cbj * lg ^ Cbj * L * σ ≤ Cbj * lg ^ Cbj * L * G :=
      mul_le_mul_of_nonneg_left hσ
        (by have : 0 ≤ lg ^ Cbj := Real.rpow_nonneg hlgpos.le _; positivity)
    nlinarith
  have h30 : 0 ≤ L + Cbj * lg ^ Cbj * L * σ := by positivity
  have h4 : (L + Cbj * lg ^ Cbj * L * σ) ^ i ≤ (L * (1 + Cbj * lg ^ Cbj * G)) ^ i :=
    pow_le_pow_left₀ h30 h3 i
  have h5 : N ^ (2 * β * (i : ℝ)) ≤ N ^ i := by
    rw [← Real.rpow_natCast N i]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have h6 : E₁ * N ^ (2 * β * (i : ℝ)) ≤ (2 * N ^ (-1 + β)) * N ^ i :=
    mul_le_mul hE h5 (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hNβ : N * N ^ (-1 + β) = N ^ β := by
    rw [show N * N ^ (-1 + β) = N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one],
        ← Real.rpow_add hNpos]
    norm_num
  calc ν * 2 ^ jp * (((1 : ℕ) : ℝ) *
      (Cωi * lg ^ Cωi * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ * N ^ (2 * β * (i : ℝ))))
      = (ν * 2 ^ jp) * (Cωi * lg ^ Cωi) * (L + Cbj * lg ^ Cbj * L * σ) ^ i *
        (E₁ * N ^ (2 * β * (i : ℝ))) := by
        ring
    _ ≤ (N * G * 2 ^ Mβ) * (CωS * lg ^ CωS) * (L * (1 + Cbj * lg ^ Cbj * G)) ^ i *
        ((2 * N ^ (-1 + β)) * N ^ i) := by
        have hc0 : 0 ≤ Cωi * lg ^ Cωi := mul_nonneg hC0 (Real.rpow_nonneg hlgpos.le _)
        have hE' : 0 ≤ E₁ * N ^ (2 * β * (i : ℝ)) := mul_nonneg hE0 (Real.rpow_nonneg hNpos.le _)
        have hA0 : 0 ≤ N * G * 2 ^ Mβ := by positivity
        have hB0 : 0 ≤ N * G * 2 ^ Mβ * (CωS * lg ^ CωS) :=
          mul_nonneg hA0 (mul_nonneg (hC0.trans hC) (Real.rpow_nonneg hlgpos.le _))
        have hC0' : 0 ≤ N * G * 2 ^ Mβ * (CωS * lg ^ CωS) * (L * (1 + Cbj * lg ^ Cbj * G)) ^ i :=
          mul_nonneg hB0 (pow_nonneg (mul_nonneg (by linarith) hr₁) i)
        exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hc0 hA0) h4 (pow_nonneg h30 i) hB0) h6
            hE' hC0'
    _ = (2 * 2 ^ Mβ * G * CωS * lg ^ CωS) * (N * N ^ (-1 + β)) *
        (N * L * (1 + Cbj * lg ^ Cbj * G)) ^ i := by
        rw [mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by rw [hNβ]

/-- The Leibniz bookkeeping of the transport term: the sum over the splittings of `j'` time
derivatives, where the remainder factor costs `KT0 L^n1` and the realized piece
`Gz0 (N L q₂)^(j' - n1)`, is at most `2^(k+2) (k + 1) KT0 Gz0 q₂^k X0^(k+1) L^j' N^(k+1)`. -/
theorem time_rates_force_good_transport_aux_book (k j' : ℕ) (hj : j' ≤ k) (N L KT0 Gz0 q₂ Λ X0 : ℝ)
    (KT Gz : ℕ → ℝ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hKT00 : 0 ≤ KT0) (hGz00 : 0 ≤ Gz0) (hq : 1 ≤ q₂) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ N * X0)
    (hX0 : 1 ≤ X0) (hKT : ∀ i1 ≤ j', KT i1 = KT0 * L ^ i1) (hGzn0 : ∀ i, 0 ≤ Gz i)
    (hGz : ∀ i2 ≤ j', Gz i2 ≤ Gz0 * (N * L * q₂) ^ i2) :
    ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ (k - j') * KT n1 *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))))) ≤
      2 ^ (k + 2) * ((k : ℝ) + 1) * KT0 * Gz0 * q₂ ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1) := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = KT0 * Gz0 * q₂ ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hterm : ∀ n1 ∈ Finset.range (j' + 1), KT n1 * (Gz (j' - n1) * Λ ^ (k - j' + 1)) ≤ Y := by
    intro n1 hn1
    have hn1' : n1 ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    rw [hKT n1 hn1']
    have h1 : Gz (j' - n1) ≤ Gz0 * (N * L * q₂) ^ (j' - n1) := hGz _ (Nat.sub_le _ _)
    have h2 : Λ ^ (k - j' + 1) ≤ (N * X0) ^ (k - j' + 1) := pow_le_pow_left₀ hΛ0 hΛ _
    calc KT0 * L ^ n1 * (Gz (j' - n1) * Λ ^ (k - j' + 1))
        ≤ KT0 * L ^ n1 * ((Gz0 * (N * L * q₂) ^ (j' - n1)) * (N * X0) ^ (k - j' + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg hΛ0 _) (by positivity))
            (by positivity)
      _ = KT0 * Gz0 * (q₂ ^ (j' - n1) * X0 ^ (k - j' + 1)) * (L ^ n1 * L ^ (j' - n1)) *
            (N ^ (j' - n1) * N ^ (k - j' + 1)) := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ = KT0 * Gz0 * (q₂ ^ (j' - n1) * X0 ^ (k - j' + 1)) * L ^ j' * N ^ (k - n1 + 1) := by
          have e1 : L ^ n1 * L ^ (j' - n1) = L ^ j' := by rw [← pow_add]; congr 1; omega
          have e2 : N ^ (j' - n1) * N ^ (k - j' + 1) = N ^ (k - n1 + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [e1, e2]
      _ ≤ KT0 * Gz0 * (q₂ ^ k * X0 ^ (k + 1)) * L ^ j' * N ^ (k + 1) := by
          have ha : q₂ ^ (j' - n1) * X0 ^ (k - j' + 1) ≤ q₂ ^ k * X0 ^ (k + 1) :=
            mul_le_mul (pow_le_pow_right₀ hq (by omega)) (pow_le_pow_right₀ hX0 (by omega))
              (by positivity) (by positivity)
          have hb : N ^ (k - n1 + 1) ≤ N ^ (k + 1) := pow_le_pow_right₀ hN (by omega)
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity))
            hb (by positivity) (by positivity)
      _ = Y := by rw [hY]; ring
  have hm1 : ((k - j' : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by norm_num
  have hinner : ∀ n1 ∈ Finset.range (j' + 1),
      2 * (2 ^ (k - j') * KT n1 * ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))) ≤
        2 * 2 ^ (k - j') * ((k : ℝ) + 1) * Y := by
    intro n1 hn1
    have hA : 0 ≤ KT n1 := by
      rw [hKT n1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1))]; positivity
    have hB : 0 ≤ Gz (j' - n1) * Λ ^ (k - j' + 1) := mul_nonneg (hGzn0 _) (pow_nonneg hΛ0 _)
    calc 2 * (2 ^ (k - j') * KT n1 * ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))))
        = 2 * 2 ^ (k - j') * (((k - j' : ℕ) : ℝ) + 1) *
          (KT n1 * (Gz (j' - n1) * Λ ^ (k - j' + 1))) := by ring
      _ ≤ 2 * 2 ^ (k - j') * ((k : ℝ) + 1) * Y :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by positivity)) (hterm n1 hn1)
            (mul_nonneg hA hB) (by positivity)
  have hpow2 : (2 : ℝ) ^ j' * 2 ^ (k - j') = 2 ^ k := by rw [← pow_add]; congr 1; omega
  calc ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
          (2 * (2 ^ (k - j') * KT n1 *
            ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))))
      ≤ ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * 2 ^ (k - j') * ((k : ℝ) + 1) * Y) :=
        Finset.sum_le_sum fun n1 hn1 ↦ mul_le_mul_of_nonneg_left (hinner n1 hn1) (Nat.cast_nonneg _)
    _ = (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ)) *
        (2 * 2 ^ (k - j') * ((k : ℝ) + 1) * Y) := by
        rw [Finset.sum_mul]
    _ = 2 ^ j' * (2 * 2 ^ (k - j') * ((k : ℝ) + 1) * Y) := by
        have hch : (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ)) = 2 ^ j' := by
          have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose j'); push_cast at h; exact h
        rw [hch]
    _ = 2 ^ (k + 1) * ((k : ℝ) + 1) * Y := by rw [pow_succ, ← hpow2]; ring
    _ ≤ 2 ^ (k + 2) * ((k : ℝ) + 1) * Y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)) hY0
    _ = 2 ^ (k + 2) * ((k : ℝ) + 1) * KT0 * Gz0 * q₂ ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1) := by
        grind

/-- Final absorption for the transport term: when `k + 1 - 2βMβ ≤ -2 - 4β` and the gauge powers of
`log N` are absorbed by `N^(7/4)`, the bound of the Leibniz sum, with the Taylor remainder factor
`(4γ N^(-2β))^(Mβ+1)` and the envelope and phase constants of the piece, is at most
`L^j' N^(-1/4) / 16`. -/
private theorem time_rates_force_good_transport_aux_fin (k j' Mβ : ℕ) (hj : j' ≤ k)
    (N lg G Cg β L P γ CT Crp0 Lb1 Lbm CωS Cbj Cbk : ℝ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hGdef : G = lg ^ Cg) (hG1 : 1 ≤ G) (hβ0 : 0 < β)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) (hL : 1 ≤ L) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G)
    (hCT : 0 ≤ CT) (hCrp : 1 ≤ Crp0) (hLb1 : 1 ≤ Lb1) (hLbm : Lb1 ≤ Lbm) (hCωS : 0 ≤ CωS)
    (hCb0 : 0 ≤ Cbj)
    (hCbk : Cbj ≤ Cbk)
    (habs : 16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * CT * Crp0 * Lbm * 4 ^ (Mβ + 1) *
      (2 * 2 ^ Mβ) * CωS *
        (4 * Lbm + 1 + Cbk) ^ k * (2 * Lbm) ^ (k + 1)) *
        lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) ≤ N ^ (7 / 4 : ℝ)) :
    2 ^ (k + 2) * ((k : ℝ) + 1) * (CT * P ^ (Mβ + 2) * (4 * γ * N ^ (-(2 * β))) ^ (Mβ + 1)) *
        (Crp0 * Lb1 * (((j' : ℝ) + 1) * (2 * 2 ^ Mβ * G * CωS * lg ^ CωS) * N ^ β)) *
        (Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k *
          (Lb1 * (G ^ 2 + 1)) ^ (k + 1) *
        L ^ j' * N ^ (k + 1) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hlg0 : 0 ≤ lg := by linarith
  have hlgpos : 0 < lg := by linarith
  have hLbm0 : 0 ≤ Lbm := by linarith
  have hCbk0 : 0 ≤ Cbk := hCb0.trans hCbk
  have hGG' : G ≤ lg ^ |Cg| := by
    rw [hGdef]; exact Real.rpow_le_rpow_of_exponent_le hlg (le_abs_self _)
  have hpowlg : ∀ (a : ℝ) (n : ℕ), (lg ^ a) ^ n = lg ^ (a * n) := fun a n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0]
  have hlk1 : 1 ≤ lg ^ Cbk := Real.one_le_rpow hlg hCbk0
  have hlk0 : 0 ≤ lg ^ Cbk := zero_le_one.trans hlk1
  have hlj : lg ^ Cbj ≤ lg ^ Cbk := Real.rpow_le_rpow_of_exponent_le hlg hCbk
  have hG2 : G ^ 2 + 1 ≤ 2 * G ^ 2 := by nlinarith only [hG1]
  have hP2 : 1 + P ^ 2 ≤ 2 * G ^ 2 := by nlinarith only [hPG, hP1, hG1]
  have hG5 : 1 ≤ G ^ 5 := one_le_pow₀ hG1
  have hGle5 : G ≤ G ^ 5 := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have hq : Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G) ≤
      (4 * Lbm + 1 + Cbk) * (G ^ 5 * lg ^ Cbk) := by
    have s1 : Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) ≤ 4 * Lbm * (G ^ 5 * lg ^ Cbk) := by
      calc Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) ≤ Lbm * G * (2 * G ^ 2) * (2 * G ^ 2) := by gcongr
        _ = 4 * Lbm * (G ^ 5 * 1) := by ring
        _ ≤ 4 * Lbm * (G ^ 5 * lg ^ Cbk) := by gcongr
    have s2 : 1 + Cbj * lg ^ Cbj * G ≤ (1 + Cbk) * (G ^ 5 * lg ^ Cbk) := by
      have a : (1 : ℝ) ≤ G ^ 5 * lg ^ Cbk := one_le_mul_of_one_le_of_one_le hG5 hlk1
      have b : Cbj * lg ^ Cbj * G ≤ Cbk * (G ^ 5 * lg ^ Cbk) := by
        calc Cbj * lg ^ Cbj * G ≤ Cbk * lg ^ Cbk * G ^ 5 :=
              mul_le_mul (mul_le_mul hCbk hlj (Real.rpow_nonneg hlg0 _) hCbk0) hGle5 hG0
                (mul_nonneg hCbk0 hlk0)
          _ = Cbk * (G ^ 5 * lg ^ Cbk) := by ring
      linarith
    calc _ ≤ 4 * Lbm * (G ^ 5 * lg ^ Cbk) + (1 + Cbk) * (G ^ 5 * lg ^ Cbk) := add_le_add s1 s2
      _ = (4 * Lbm + 1 + Cbk) * (G ^ 5 * lg ^ Cbk) := by ring
  have hX : Lb1 * (G ^ 2 + 1) ≤ 2 * Lbm * G ^ 2 := by
    calc Lb1 * (G ^ 2 + 1) ≤ Lbm * (2 * G ^ 2) := by gcongr
      _ = 2 * Lbm * G ^ 2 := by ring
  have hNpart : (N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ β * N ^ (k + 1) ≤ N ^ (-(2 : ℝ)) := by
    have hex : -(2 * β) * ((Mβ : ℝ) + 1) + β + ((k : ℝ) + 1) ≤ -2 := by nlinarith only [hexpo, hβ0]
    rw [← Real.rpow_natCast (N ^ (-(2 * β))) (Mβ + 1), ← Real.rpow_mul hN0.le,
        ← Real.rpow_natCast N (k + 1),
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hN hex
  have hGpow : G ^ (Mβ + 2) * G ^ (Mβ + 1) * G * (G ^ 5) ^ k * (G ^ 2) ^ (k + 1) ≤
      lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6)) := by
    have h1 : G ^ (Mβ + 2) * G ^ (Mβ + 1) * G * (G ^ 5) ^ k * (G ^ 2) ^ (k + 1) =
        G ^ (2 * Mβ + 7 * k + 6) := by ring
    rw [h1]
    calc G ^ (2 * Mβ + 7 * k + 6) ≤
          (lg ^ |Cg|) ^ (2 * Mβ + 7 * k + 6) := pow_le_pow_left₀ hG0 hGG' _
      _ = lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6)) := by rw [hpowlg]; push_cast; ring_nf
  set Kc : ℝ := 2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * CT * Crp0 * Lbm * 4 ^ (Mβ + 1) *
      (2 * 2 ^ Mβ) * CωS *
    (4 * Lbm + 1 + Cbk) ^ k * (2 * Lbm) ^ (k + 1) with hKc
  have hjk : (j' : ℝ) + 1 ≤ (k : ℝ) + 1 := by cas
  have hmain : 2 ^ (k + 2) * ((k : ℝ) + 1) *
      (CT * P ^ (Mβ + 2) * (4 * γ * N ^ (-(2 * β))) ^ (Mβ + 1)) *
        (Crp0 * Lb1 * (((j' : ℝ) + 1) * (2 * 2 ^ Mβ * G * CωS * lg ^ CωS) * N ^ β)) *
        (Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k *
          (Lb1 * (G ^ 2 + 1)) ^ (k + 1) *
        L ^ j' * N ^ (k + 1) ≤
      Kc * lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) * L ^ j' * N ^ (-(2 : ℝ)) := by
    calc _ = (2 ^ (k + 2) * ((k : ℝ) + 1) * CT * Crp0 * Lb1 * ((j' : ℝ) + 1) * 4 ^
          (Mβ + 1) * (2 * 2 ^ Mβ) * CωS) *
          (P ^ (Mβ + 2) * γ ^ (Mβ + 1) * G) * lg ^ CωS *
          (Lb1 * γ * (G ^ 2 + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k *
            (Lb1 * (G ^ 2 + 1)) ^ (k + 1) * L ^ j' *
          ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ β * N ^ (k + 1)) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (2 ^ (k + 2) * ((k : ℝ) + 1) * CT * Crp0 * Lbm * ((k : ℝ) + 1) * 4 ^
          (Mβ + 1) * (2 * 2 ^ Mβ) * CωS) *
          (G ^ (Mβ + 2) * G ^ (Mβ + 1) * G) * lg ^ CωS *
          ((4 * Lbm + 1 + Cbk) * (G ^ 5 * lg ^ Cbk)) ^ k * (2 * Lbm * G ^ 2) ^ (k + 1) * L ^ j' *
            N ^ (-(2 : ℝ)) := by
          gcongr
      _ = Kc * (lg ^ CωS * (lg ^ Cbk) ^ k *
          (G ^ (Mβ + 2) * G ^ (Mβ + 1) * G * (G ^ 5) ^ k * (G ^ 2) ^ (k + 1))) *
          L ^ j' * N ^ (-(2 : ℝ)) := by rw [hKc, mul_pow, mul_pow, mul_pow (2 * Lbm)]; ring
      _ ≤ Kc * (lg ^ CωS * (lg ^ Cbk) ^ k * lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6))) * L ^ j' * N ^
          (-(2 : ℝ)) := by
          gcongr
      _ = Kc * lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) * L ^ j' * N ^
          (-(2 : ℝ)) := by
          rw [hpowlg, ← Real.rpow_add hlgpos, ← Real.rpow_add hlgpos]; ring_nf
  refine hmain.trans ?_
  have h74 : N ^ (7 / 4 : ℝ) * N ^ (-(2 : ℝ)) = N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  calc Kc * lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) * L ^ j' * N ^ (-(2 : ℝ))
      = (16 * Kc * lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k)) *
        (L ^ j' * N ^ (-(2 : ℝ))) / 16 := by ring
    _ ≤ N ^ (7 / 4 : ℝ) * (L ^ j' * N ^ (-(2 : ℝ))) / 16 := by
        have h := habs
        rw [hKc] at h ⊢
        gcongr
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by rw [← h74]; ring

/-- Plugs the constants of the transport term into the Leibniz sum: with the envelope sizes `Aω` of
the piece, its time rows `Gz` built from them by the phase rate `Φ`, and the Taylor remainder factor
`T2 = 4γ N^(-2β)`, the sum over the splittings of `j'` time derivatives is at most
`L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_transport_aux_glue (k j' Mβ jp : ℕ) (hj'k : j' ≤ k) (hjMβ : jp ≤ Mβ)
    (N lg G Cg β L P γ CT Crp0 CωS Cbj Cbk ν σ E₁ T2 Φ Λ MX Lb1 : ℝ) (Cω Aω Gz : ℕ → ℝ)
    (hN1 : 1 ≤ N) (hlog1 : 1 ≤ lg) (hGdef : G = lg ^ Cg) (hβ0 : 0 < β)
    (hβ80 : β ≤ 1 / 80)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G) (hCT0 : 0 ≤ CT) (hCrp1 : 1 ≤ Crp0) (hCω0 : ∀ i, 0 ≤ Cω i)
    (hCωle : ∀ i ≤ 2 * k + 2, Cω i ≤ CωS) (hCωS0 : 0 ≤ CωS) (hCb0 : 0 ≤ Cbj) (hCbjk : Cbj ≤ Cbk)
    (hνG : ν ≤ N * G) (hσ0 : 0 ≤ σ) (hσG : σ ≤ G) (hE0 : 0 ≤ E₁) (hE : E₁ ≤ 2 * N ^ (-1 + β))
    (hT20 : 0 ≤ T2) (hT2 : T2 = 4 * γ * N ^ (-(2 * β))) (hMXdef : MX = G ^ 2)
    (hLb1 : Lb1 = 2 ^ jp + 1)
    (hΦdef : Φ = N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2))
    (hΛdef : Λ = N * Lb1 * (MX + 1))
    (hAωdef : ∀ i, Aω i = ν * 2 ^ jp *
      (((1 : ℕ) : ℝ) * (Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ *
      N ^ (2 * β * (i : ℝ)))))
    (hGzdef : ∀ i2, Gz i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a))
    (hΦ0 : 0 ≤ Φ) (hAω0 : ∀ i, 0 ≤ Aω i) (hGz0 : ∀ i, 0 ≤ Gz i)
    (habs : 16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * CT * Crp0 * ((2 : ℝ) ^ Mβ + 1) * 4 ^ (Mβ + 1) *
      (2 * 2 ^ Mβ) * CωS *
        (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cbk) ^ k * (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1)) *
        lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) ≤ N ^ (7 / 4 : ℝ)) :
    ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ (k - j') * (CT * (P ^ (Mβ + 2) * L ^ n1) * T2 ^ (Mβ + 1)) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))))) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hGg1 : 1 ≤ G := by linarith
  have hNle0 : 0 ≤ N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlog0 : 0 ≤ lg := by linarith
  have hLb1ge : 1 ≤ Lb1 := by
    rw [hLb1]; have : (0 : ℝ) ≤ 2 ^ jp := pow_nonneg zero_le_two jp; linarith
  have hLb10 : 0 ≤ Lb1 := zero_le_one.trans hLb1ge
  have hMX0 : 0 ≤ MX := by rw [hMXdef]; positivity
  set r₁ : ℝ := 1 + Cbj * lg ^ Cbj * G with hr₁
  set W₀ : ℝ := 2 * 2 ^ Mβ * G * CωS * lg ^ CωS with hW₀
  have hW₀0 : 0 ≤ W₀ := by rw [hW₀]; have : 0 ≤ lg ^ CωS := Real.rpow_nonneg hlog0 _; positivity
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; have : 0 ≤ lg ^ Cbj := Real.rpow_nonneg hlog0 _; positivity
  have haω : ∀ i ≤ j', Aω i ≤ W₀ * N ^ β * (N * L * r₁) ^ i := by
    intro i hi
    have h := time_rates_force_good_transport_aux_aω i Mβ jp N lg G L (ν) (σ)
      (E₁) (Cω i) CωS (Cbj) β hN1 hlog1 hGg1 hL1 hνG hσ0 hσG hE0 hE hβ0
      (by linarith [hβ80]) (hCω0 i) (hCωle i (by omega)) hCb0 hjMβ
    rw [hAωdef i, hW₀, hr₁]
    exact h
  set q₁ : ℝ := Lb1 * γ * (MX + 1) * (1 + P ^ 2) with hq₁
  have hΦX : Φ ≤ N * L * q₁ := by
    rw [hΦdef, hq₁]
    have h1 : N ^ (1 - 2 * β) ≤ N := by
      conv_rhs => rw [← Real.rpow_one N]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ0])
    have h2 : L + P ^ 2 ≤ L * (1 + P ^ 2) := by
      have := le_mul_of_one_le_left (sq_nonneg P) hL1; linarith
    have hγ0 : 0 ≤ γ := by linarith
    calc N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2)
        ≤ N * Lb1 * γ * (MX + 1) * (L * (1 + P ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hLb10)
            hγ0) (by linarith)) h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hGz : ∀ i2 ≤ j', Gz i2 ≤ Crp0 * Lb1 * (((j' : ℝ) + 1) * W₀ * N ^ β) *
      (N * L * (q₁ + r₁)) ^ i2 := by
    intro i2 hi2
    have hY0' : 0 ≤ N * L * r₁ := mul_nonneg (mul_nonneg hNle0 hL0) hr₁0
    have hWβ : 0 ≤ W₀ * N ^ β := mul_nonneg hW₀0 (Real.rpow_nonneg hNle0 _)
    have h := time_rates_force_good_transport_aux_gz i2 Φ (W₀ * N ^ β) (N * L * q₁)
        (N * L * r₁) Aω hΦ0 hΦX
      hY0' hWβ hAω0 (fun i hi ↦ haω i (by omega))
    rw [hGzdef i2]
    have hC0 : 0 ≤ Crp0 * Lb1 := mul_nonneg (zero_le_one.trans hCrp1) hLb10
    refine (mul_le_mul_of_nonneg_left h hC0).trans ?_
    have hi2r : (i2 : ℝ) ≤ j' := by exact_mod_cast hi2
    have hi2' : (i2 : ℝ) + 1 ≤ (j' : ℝ) + 1 := by linarith
    have : ((i2 : ℝ) + 1) * (W₀ * N ^ β) * (N * L * q₁ + N * L * r₁) ^ i2 ≤
        (((j' : ℝ) + 1) * W₀ * N ^ β) * (N * L * (q₁ + r₁)) ^ i2 := by
      rw [show N * L * q₁ + N * L * r₁ = N * L * (q₁ + r₁) by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi2' hW₀0)
        (by positivity)) (by positivity)
    calc Crp0 * Lb1 * (((i2 : ℝ) + 1) * (W₀ * N ^ β) * (N * L * q₁ + N * L * r₁) ^ i2)
        ≤ Crp0 * Lb1 * ((((j' : ℝ) + 1) * W₀ * N ^ β) * (N * L * (q₁ + r₁)) ^ i2) :=
          mul_le_mul_of_nonneg_left this hC0
      _ = _ := by ring
  have hq₂1 : 1 ≤ q₁ + r₁ := by
    have hq₁0 : 0 ≤ q₁ := by rw [hq₁]; positivity
    have hr : 0 ≤ Cbj * lg ^ Cbj * G :=
      mul_nonneg (mul_nonneg hCb0 (Real.rpow_nonneg hlog0 _)) (by linarith)
    rw [hr₁]; linarith
  have hX01 : 1 ≤ Lb1 * (MX + 1) := one_le_mul_of_one_le_of_one_le hLb1ge (by linarith)
  have hbk := time_rates_force_good_transport_aux_book k j' hj'k N L
    (CT * P ^ (Mβ + 2) * T2 ^ (Mβ + 1)) (Crp0 * Lb1 * (((j' : ℝ) + 1) * W₀ * N ^ β))
    (q₁ + r₁) Λ (Lb1 * (MX + 1)) (fun i1 ↦ CT * (P ^ (Mβ + 2) * L ^ i1) * T2 ^ (Mβ + 1)) Gz hN1 hL1
    (mul_nonneg (mul_nonneg hCT0 (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _))
    (by have := hCrp1; positivity) hq₂1 (by rw [hΛdef]; positivity)
    (by rw [hΛdef]; exact le_of_eq (by ring)) hX01 (fun i1 _ ↦ by ring) hGz0 hGz
  refine hbk.trans ?_
  rw [hT2, hq₁, hr₁, hW₀, hMXdef]
  have hfin := time_rates_force_good_transport_aux_fin k j' Mβ hj'k N lg G Cg β L P γ CT
    (Crp0) Lb1 ((2 : ℝ) ^ Mβ + 1) CωS (Cbj) (Cbk) hN1 hlog1 hGdef hGg1 hβ0
    hexpo hL1 hP1 hPG hγ1 hγG hCT0 hCrp1 hLb1ge
    (by rw [hLb1]; linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjMβ]) hCωS0 hCb0 hCbjk
    habs
  exact le_trans (le_of_eq (by ring)) hfin

/-- One Leibniz term of the transport term. For `i1 ≤ j'`, the product of the `i1`-th time
derivative of the Taylor remainder `U - jet_Mβ U` of a background field and the `(j' - i1)`-th time
derivative of `∂_d Fr`, where `Fr` is supported in a ball of radius `ℓ₀ ≤ 1/4` with `C^n` rows
`Gz i2 Λ^n`, has `C^m` norm at most
`2^m CT Pb^(Mβ+2) Lr^i1 (4ℓ₀)^(Mβ+1) (m + 1) Gz(j' - i1) Λ^(m+1)`. -/
theorem time_rates_force_good_transport_aux_term {tIn τ : ℝ} (hab : tIn < τ) (Mβ m j' : ℕ)
    (hm : m ≤ Mβ + 1)
    (U : ℝ → R2 → ℝ) (hU : EnvSmooth (Icc tIn τ) U) (Pb Lr : ℝ) (hP1 : 1 ≤ Pb) (hL0 : 0 ≤ Lr)
    (hUb : ∀ i1 ≤ j', ∀ t ∈ Icc tIn τ, ∀ k' ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k' (fun y ↦
        iteratedDerivWithin i1 (fun s ↦ U s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (Pb ^ (k' + 1) * Lr ^ i1))
    (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (Fr : ℝ → R2 → ℝ) (hFrs : EnvSmooth (Icc tIn τ) Fr) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : 4 * ℓ₀ ≤ 1)
    (hFrsupp : ∀ s ∈ Icc tIn τ, Function.support (Fr s) ⊆ Metric.ball (0 : R2) ℓ₀)
    (Gz : ℕ → ℝ) (Λ : ℝ) (hGz0 : ∀ i, 0 ≤ Gz i) (hΛ : (2 * (2 * ℓ₀))⁻¹ ≤ Λ) {t : ℝ}
            (ht : t ∈ Icc tIn τ)
    (hcn : ∀ i2 ≤ j', ∀ n ≤ m + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fr s y) (Icc tIn τ) t) ≤ Gz i2 * Λ ^ n)
    (d : Fin 2) (i1 : ℕ) (hi1 : i1 ≤ j') :
    Analysis.cnorm m (fun x ↦
      iteratedDerivWithin i1 (fun s ↦ U s x - Analysis.taylorTrunc Mβ (U s) x) (Icc tIn τ) t *
        iteratedDerivWithin (j' - i1) (fun s ↦ pd d (Fr s) x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (2 ^ m * (CT * (Pb ^ (Mβ + 2) * Lr ^ i1) * (2 * (2 * ℓ₀)) ^ (Mβ + 1)) *
        (((m : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (m + 1)))) := by
  have hU' : UniqueDiffOn ℝ (Icc tIn τ) := uniqueDiffOn_Icc hab
  have h2ℓ : 2 * (2 * ℓ₀) ≤ 1 := by linarith
  have hℓ''pos : 0 < 2 * ℓ₀ := by linarith
  have hLsc1 : 1 ≤ (2 * (2 * ℓ₀))⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  obtain ⟨hTays, hTayd⟩ := timeRows_rowTh_taylor_aux_tayComm hab U hU Mβ
  set Un : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ U s y) (Icc tIn τ) t
  set Fn : R2 → ℝ := fun y ↦ iteratedDerivWithin (j' - i1) (fun s ↦ Fr s y) (Icc tIn τ) t
  have hUns : ContDiff ℝ ∞ Un := timeRows_mul_fun_aux_xsmooth hab _ hU i1 t ht
  have hFns : ContDiff ℝ ∞ Fn := timeRows_mul_fun_aux_xsmooth hab _ hFrs (j' - i1) t ht
  have hT : ∀ x, iteratedDerivWithin i1 (fun s ↦ U s x - Analysis.taylorTrunc Mβ (U s) x)
      (Icc tIn τ) t =
      Un x - Analysis.taylorTrunc Mβ Un x := by
    intro x
    have h1 : ContDiffWithinAt ℝ i1 (fun s ↦ U s x) (Icc tIn τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hU x) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ i1 (fun s ↦ Analysis.taylorTrunc Mβ (U s) x) (Icc tIn τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hTays x) t ht).of_le (by exact_mod_cast le_top)
    change iteratedDerivWithin i1 ((fun s ↦ U s x) - fun s ↦ Analysis.taylorTrunc Mβ (U s) x)
        (Icc tIn τ) t = _
    rw [iteratedDerivWithin_sub ht hU' h1 h2, hTayd i1 t ht x]
  have hG' : ∀ x, iteratedDerivWithin (j' - i1) (fun s ↦ pd d (Fr s) x) (Icc tIn τ) t =
      pd d Fn x := fun x ↦
    timeRows_Xt_aux_comm hab [d] Fr hFrs (j' - i1) t ht x
  have hfg :
      (fun x ↦ iteratedDerivWithin i1 (fun s ↦ U s x - Analysis.taylorTrunc Mβ (U s) x)
        (Icc tIn τ) t *
      iteratedDerivWithin (j' - i1) (fun s ↦ pd d (Fr s) x) (Icc tIn τ) t) =
      fun x ↦ (Un x - Analysis.taylorTrunc Mβ Un x) * pd d Fn x := by grind
  rw [hfg]
  obtain ⟨hRs, hRb⟩ := time_rates_force_good_transport_aux_remE Mβ CT hCT0 hCT Un hUns
      Pb (Lr ^ i1) hP1
    (pow_nonneg hL0 _) (fun k' hk' ↦ hUb i1 hi1 t ht k' hk') (2 * ℓ₀) hℓ''pos h2ℓ m hm
  have hFnsupp : tsupport Fn ⊆ Metric.ball (0 : R2) (2 * ℓ₀) :=
    (time_rates_force_good_transport_aux_suppT Fr ℓ₀ hFrsupp (j' - i1) ht).trans
      (Metric.closedBall_subset_ball (by linarith))
  have hKT0 : 0 ≤ CT * (Pb ^ (Mβ + 2) * Lr ^ i1) * (2 * (2 * ℓ₀)) ^ (Mβ + 1) := by positivity
  exact (cnorm_mul_pd_envelope_le m Fn (fun x ↦ Un x - Analysis.taylorTrunc Mβ Un x) (2 * ℓ₀) _
      ((2 * (2 * ℓ₀))⁻¹)
    (Gz (j' - i1)) Λ hFns hFnsupp hRs hKT0 hLsc1 hΛ (hGz0 _) hRb (hcn (j' - i1) (by omega)) d).2.2

/-- A time derivative of a jointly smooth family is smooth in space, and at every point `x` the
function `s ↦ F s x` is `C^n` within `[a, b]` at `t`. -/
theorem time_rates_force_aux_slice {a b : ℝ} (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : EnvSmooth (Icc a b) F)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) ∧
    ∀ x : R2, ContDiffWithinAt ℝ n (fun s ↦ F s x) (Icc a b) t :=
  ⟨timeRows_mul_fun_aux_xsmooth hab F hF n t ht,
    fun x ↦ ((timeRows_mul_fun_aux_tslice hab F hF x) t ht).of_le (by exact_mod_cast le_top)⟩

/-- If a family vanishes outside a compact closed set `K` at every time of `[a, b]`, so does each of
its time derivatives, which is then compactly supported. -/
theorem time_rates_force_aux_sliceZero {a b : ℝ} (F : ℝ → R2 → ℝ) {K : Set R2} (hK : IsCompact K)
    (hKc : IsClosed K)
    (hz : ∀ s ∈ Icc a b, ∀ x ∉ K, F s x = 0) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    (∀ x ∉ K, iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t = 0) ∧
    HasCompactSupport (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) := by
  have h0 : ∀ x ∉ K, iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t = 0 := by
    intro x hx
    have he : Set.EqOn (fun s ↦ F s x) (fun _ ↦ (0 : ℝ)) (Icc a b) := fun s hs ↦ hz s hs x hx
    rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_const]
    split_ifs <;> rfl
  exact ⟨h0, hasCompactSupport_of_eq_zero_off hK hKc h0⟩

end Layer
end BoussinesqBlowup
