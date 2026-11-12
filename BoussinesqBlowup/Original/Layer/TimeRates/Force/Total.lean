/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ParamConvolution
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.LayerSup
import BoussinesqBlowup.Original.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Ends
import BoussinesqBlowup.Original.Layer.TimeRates.Force.RXBrace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Total.Quadratic

/-!
# Time rates of the whole layer force

Bounds the time derivatives of the transport term of the good force, where the error of the
projected background velocity carries the piece (`time_rates_force_good_transport`). With the
smoothness and the quadratic term this gives the bound for the good force
(`time_rates_force_good`), and with the end terms and the corrector residual the bound for the
whole layer force (`time_rates_force`, threshold `NthrForce`, `nthrForce_spec`). The smoothness of
the terms and the quadratic term are in `BoussinesqBlowup.Layer.TimeRates.Force.Total.Quadratic`.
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

/-- Time rows of the transport term. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each piece
`1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the transport of the piece
by the Taylor remainder of the background velocity has `C^(m₀ - j')` norm plus velocity norm of its
vorticity part at most `L^j' N^(-1/4) / 8`. -/
private theorem time_rates_force_good_transport (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := taylor_rem_ball Mβ
  obtain ⟨Crp, hCrp1, hCrpm, N₁, hrp⟩ := timeRows_realPacket β Cg
  obtain ⟨Cω, hCω0, N₂, hkit⟩ := realPacket_pieces Pr β Cg (k + 1)
  obtain ⟨Cb, hCb1, hCbm, N₃, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨c, _, N₄, hpf⟩ := timeRows_phaseFactors β Cg
  have hexpo := m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  set CωS : ℝ := ∑ a ∈ Finset.range (2 * k + 3), Cω a with hCωS
  have hCωS0 : 0 ≤ CωS := Finset.sum_nonneg fun a _ ↦ hCω0 a
  have hCωle : ∀ a ≤ 2 * k + 2, Cω a ≤ CωS := fun a ha ↦ by
    rw [hCωS]; exact Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨N₅, hN₅f⟩ := polylog_absorb 8 Cg (2 * β) (by positivity)
  obtain ⟨N₆, hN₆f⟩ := polylog_absorb 1 Cg 1 one_pos
  obtain ⟨N₇, hN₇f⟩ :=
    polylog_absorb (16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * CT * Crp (2 * k + 2) *
        ((2 : ℝ) ^ Mβ + 1) *
      4 ^ (Mβ + 1) * (2 * 2 ^ Mβ) * CωS * (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cb k) ^ k *
        (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1)))
    (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cb k * k) (7 / 4) (by norm_num)
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆)) N₇, ?_⟩
  intro p hp hN κ B R K Nprev hG hS _ hA hP _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hN₇ : N₇ ≤ p.N := le_trans (le_max_right _ _) hN
  have hN' := le_trans (le_max_left _ _) hN
  have hNa := le_trans (le_max_left _ _) hN'
  have hNb := le_trans (le_max_right _ _) hN'
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hN₅ : N₅ ≤ p.N := le_trans (le_max_left _ _) hNb
  have hN₆ : N₆ ≤ p.N := le_trans (le_max_right _ _) hNb
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeData κ p B K j' L := bgTimeData_mono hBT hj'
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hGg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  set ℓ₀ : ℝ := p.gammaStar * p.ell with hℓ₀def
  set ℓ'' : ℝ := 2 * ℓ₀ with hℓ''def
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold LayerParams.ell; rw [hp]
  have hℓ₀pos : 0 < ℓ₀ := by
    rw [hℓ₀def, hell]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hNpos _)
  have hℓ''pos : 0 < ℓ'' := by rw [hℓ''def]; linarith
  have h4ℓ : 4 * ℓ'' ≤ 1 := by
    have h1 := hN₅f p.N hN₅
    have e1 : 4 * ℓ'' = (8 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ''def, hℓ₀def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 8 * p.gammaStar ≤ 8 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have h2ℓ : 2 * ℓ'' ≤ 1 := by linarith
  set Lsc : ℝ := (2 * ℓ'')⁻¹ with hLsc
  have hLsc1 : 1 ≤ Lsc := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLscN : Lsc ≤ p.N := by
    rw [hLsc, inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ₀ := by
      rw [hℓ₀def, hell]; exact le_mul_of_one_le_left (by positivity) hγ1
    rw [hℓ''def]; linarith
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCb1 j')
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h := (hamp p hp hN₃ R K Nprev hG hS hA j' L hBT').2 a ha s hs
    have h1 := hCbm a j' ha
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := h
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge p R K hS hG
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X :=
    (hpf p hp hN₄ R K Nprev hG hS hA j' L hBT' (p.gauge Cg ^ 2) hMX hL1).1
  obtain ⟨hΛ1, hΛN, hPcs⟩ := hkit p hp hN₂ R K Nprev hG hS hA j' L hBT' hNL bbar hbbar0 hB
  set P : Pres2 := pieceFam Pr p R Nprev jp jp with hPdef
  obtain ⟨-, hLP, -, hEsm, hsuppP, hθ0, hω0, hrows⟩ := hPcs jp hjp hjpM 1 P (Or.inl ⟨rfl, rfl⟩)
  set Aker : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
      lamPow p i with hAker
  have hRP := hrp p hp hN₁ R K Nprev hG hS hA j' L hBT' (p.gauge Cg ^ 2) hMX P (k + 1)
      (p.N ^ (2 * p.β))
    (fun i t ↦ ((1 : ℕ) : ℝ) * Aker i t) (fun i t ↦
      B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t)) hΛ1 hΛN
    hθ0 hω0 hEsm hrows hsuppP
  set Fθ : ℝ → R2 → ℝ := fun s x ↦ Pres2.realTh R.X p.N P s x with hFθ
  set Fω : ℝ → R2 → ℝ := fun s x ↦ Pres2.realOm R.X p.N P s x with hFω
  obtain ⟨hFθs, hFωs⟩ := time_rates_fields_aux_realSmooth R.X hXs p.N P hEsm
  have hFts := time_rates_force_good_transport_aux_realSupp R.X p.N P ℓ₀ hsuppP
  have hFθts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).1
  have hFωts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).2
  have hFθsupp : ∀ s ∈ Icc B.tIn B.τ, Function.support (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦
    (subset_tsupport _).trans (hFθts s hs)
  have hFωsupp : ∀ s ∈ Icc B.tIn B.τ, Function.support (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦
    (subset_tsupport _).trans (hFωts s hs)
  set Tc : Fin 2 → ℝ → R2 → ℝ :=
    fun d s x ↦ B.U s x d - Analysis.taylorTrunc Mβ (fun y ↦ B.U s y d) x with hTc
  have hUd : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y d) := fun d ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp_contDiffOn hwf.smoothU).congr fun z _ ↦ rfl
  have hTay : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Analysis.taylorTrunc Mβ (fun y ↦ B.U s y d) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc Mβ (fun y ↦ B.U s y d) x)
          (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc Mβ (fun y ↦
            iteratedDerivWithin n' (fun s ↦ B.U s y d) (Icc B.tIn B.τ) t) x :=
    fun d ↦ timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) Mβ
  have hTcs : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (Tc d) := fun d ↦ (hUd d).sub (hTay d).1
  have hfunθ : ∀ s x, Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Tc 0 s x * pd 0 (Fθ s) x + Tc 1 s x * pd 1 (Fθ s) x := by
    intro s x
    change (B.U s x - B.PMU p.M s x) 0 * pd 0 (Fθ s) x + (B.U s x - B.PMU p.M s x) 1 *
        pd 1 (Fθ s) x = _
    simp only [PiLp.sub_apply, hTc, PMU_apply_eq_taylorTrunc, hM]
  have hfunω : ∀ s x, Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x := by
    intro s x
    change (B.U s x - B.PMU p.M s x) 0 * pd 0 (Fω s) x + (B.U s x - B.PMU p.M s x) 1 *
        pd 1 (Fω s) x = _
    simp only [PiLp.sub_apply, hTc, PMU_apply_eq_taylorTrunc, hM]
  have hGθs : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd d (Fθ s) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn Fθ _ _ hFθs [d]).1
  have hGωs : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd d (Fω s) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn Fω _ _ hFωs [d]).1
  clear hrp hkit hamp hpf hPcs hEsm hFts
  set Lb1 : ℝ := (2 : ℝ) ^ jp + 1 with hLb1
  set MX : ℝ := p.gauge Cg ^ 2 with hMXdef
  set Λ : ℝ := p.N * Lb1 * (MX + 1) with hΛdef
  set Φ : ℝ := p.N ^ (1 - 2 * p.β) * Lb1 * p.gammaStar * (MX + 1) * (L + K.P ^ 2) with hΦdef
  set Aω : ℕ → ℝ := fun i ↦ B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t) with hAωdef
  set Gz : ℕ → ℝ := fun i2 ↦ Crp (2 * k + 2) * Lb1 *
      ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a) with hGzdef
  have hMX0 : 0 ≤ MX := by positivity
  have hLb1ge : (1 : ℝ) ≤ Lb1 := by
    rw [hLb1]; have : (0 : ℝ) ≤ 2 ^ jp := pow_nonneg zero_le_two jp; linarith
  have hLb10 : (0 : ℝ) ≤ Lb1 := zero_le_one.trans hLb1ge
  have hLθ : ((P.th.L : ℕ) : ℝ) + 1 ≤ Lb1 := by
    rw [hLb1]; exact_mod_cast Nat.add_le_add_right hLP.1 1
  have hLω : ((P.om.L : ℕ) : ℝ) + 1 ≤ Lb1 := by
    rw [hLb1]; exact_mod_cast Nat.add_le_add_right hLP.2 1
  have hAker0 : ∀ i, 0 ≤ Aker i t := fun i ↦ by
    have h := hθ0 i t; rw [Nat.cast_one, one_mul] at h; exact h
  have hAω0 : ∀ i, 0 ≤ Aω i := fun i ↦ hω0 i t
  have hνge : 1 ≤ B.nu κ p.N * 2 ^ jp := by
    have h3 : p.gauge Cg ≤ p.N := by
      have := hN₆f p.N hN₆; rw [one_mul, Real.rpow_one] at this; rwa [hGdef]
    exact time_rates_force_good_transport_aux_nu p.N (p.gauge Cg) κ B.Aflat jp hNpos hGg1 h3
        hG.kappa.1 hG.kappa.2.2
      hG.Aflat.1 hG.Aflat.2
  have hθω : ∀ i, ((1 : ℕ) : ℝ) * Aker i t ≤ Aω i := fun i ↦ by
    rw [hAωdef]; exact le_mul_of_one_le_left (by rw [Nat.cast_one, one_mul]; exact hAker0 i) hνge
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hGz0 : ∀ i2, 0 ≤ Gz i2 := fun i2 ↦ by
    rw [hGzdef]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (hCrp1 _)) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _) (hAω0 _))
  have hΛ1 : Lsc ≤ Λ := by
    rw [hΛdef]
    calc Lsc ≤ p.N := hLscN
      _ = p.N * 1 * 1 := by ring
      _ ≤ p.N * Lb1 * (MX + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLb1ge hNpos.le) (by linarith) zero_le_one
            (mul_nonneg hNpos.le hLb10)
  have hNle0 : 0 ≤ p.N := hNpos.le
  have hN12β : 0 ≤ p.N ^ (1 - 2 * p.β) := Real.rpow_nonneg hNle0 _
  have hΦr : ∀ Lr : ℝ, 0 ≤ Lr → Lr ≤ Lb1 →
      0 ≤ p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ∧
      p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ≤ Φ := by
    intro Lr hLr0 hLr
    have hγ0 : 0 ≤ p.gammaStar := by linarith
    have hLP0 : 0 ≤ L + K.P ^ 2 := by positivity
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN12β hLr0) hγ0) (by linarith)) hLP0, ?_⟩
    rw [hΦdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLr hN12β) hγ0) (by linarith)) hLP0
  have hLθ0 : (0 : ℝ) ≤ (P.th.L : ℝ) + 1 := by positivity
  have hLω0 : (0 : ℝ) ≤ (P.om.L : ℝ) + 1 := by positivity
  have hΛpow0 : ∀ n : ℕ, 0 ≤ (p.N * Lb1 * (MX + 1)) ^ n := fun n ↦
    pow_nonneg (mul_nonneg (mul_nonneg hNle0 hLb10) (by linarith)) n
  have hcnθ : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) ≤
        Gz i2 * Λ ^ n := by
    intro i2 hi2 n hn
    have h := (hRP i2 (by omega) n (by omega) t ht).1
    have hmaj := time_rates_force_good_transport_aux_cnmaj i2 n (Crp (i2 + n)) (Crp (2 * k + 2))
        ((P.th.L : ℝ) + 1) Lb1
      p.N MX _ Φ (fun i ↦ ((1 : ℕ) : ℝ) * Aker i t) Aω (zero_le_one.trans (hCrp1 _))
        (hCrpm _ _ (by omega)) hLθ0 hLθ
      hNle0 hMX0 (hΦr _ hLθ0 hLθ).1 (hΦr _ hLθ0 hLθ).2 (fun i ↦ by
        rw [Nat.cast_one, one_mul]; exact hAker0 i) hθω
    have hrhs0 : 0 ≤ (Crp (2 * k + 2) * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a)) *
        (p.N * Lb1 * (MX + 1)) ^ n :=
          mul_nonneg (by have := hGz0 i2; rwa [hGzdef] at this) (hΛpow0 n)
    have h' := cn_le_of_cnorm_le hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hmaj))
    rw [hGzdef, hΛdef]; exact h'
  have hcnω : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fω s y) (Icc B.tIn B.τ) t) ≤
        Gz i2 * Λ ^ n := by
    intro i2 hi2 n hn
    have h := (hRP i2 (by omega) n (by omega) t ht).2
    have hmaj := time_rates_force_good_transport_aux_cnmaj i2 n (Crp (i2 + n)) (Crp (2 * k + 2))
        ((P.om.L : ℝ) + 1) Lb1
      p.N MX _ Φ Aω Aω (zero_le_one.trans (hCrp1 _)) (hCrpm _ _ (by omega)) hLω0 hLω
      hNle0 hMX0 (hΦr _ hLω0 hLω).1 (hΦr _ hLω0 hLω).2 hAω0 (fun i ↦ le_rfl)
    have hrhs0 : 0 ≤ (Crp (2 * k + 2) * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a)) *
        (p.N * Lb1 * (MX + 1)) ^ n :=
          mul_nonneg (by have := hGz0 i2; rwa [hGzdef] at this) (hΛpow0 n)
    have h' := cn_le_of_cnorm_le hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hmaj))
    rw [hGzdef, hΛdef]; exact h'
  set bd : ℕ → ℝ := fun i1 ↦
      2 ^ (k - j') * (CT * (K.P ^ (Mβ + 2) * L ^ i1) * (2 * ℓ'') ^ (Mβ + 1)) *
      ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (k - j' + 1))) with hbddef
  have hbd0 : ∀ i1, 0 ≤ bd i1 := fun i1 ↦ by
    rw [hbddef]; have := hGz0 (j' - i1)
    have : 0 ≤ Λ ^ (k - j' + 1) := hΛpow0 _
    have : 0 ≤ (2 * ℓ'') ^ (Mβ + 1) := pow_nonneg (by linarith) _
    have : 0 ≤ K.P := by linarith
    positivity
  have hUb : ∀ (d : Fin 2), ∀ i1 ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ k' ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin i1 (fun s ↦ B.U s y d) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k' + 1) * L ^ i1) := by
    intro d i1 hi1 t ht k' hk'
    have hk'' : k' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
      rw [hM]; have : Mβ + 1 ≤ (Mβ + 1) * (2 * Mβ + 2) :=
        Nat.le_mul_of_pos_right _ (by omega); omega
    exact hBT'.dtU' i1 hi1 t ht d k' hk''
  have hTerm : ∀ (Fr : ℝ → R2 → ℝ), EnvSmooth (Icc B.tIn B.τ) Fr →
      (∀ s ∈ Icc B.tIn B.τ, Function.support (Fr s) ⊆ Metric.ball (0 : R2) ℓ₀) →
      (∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
        Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fr s y) (Icc B.tIn B.τ) t) ≤
          Gz i2 * Λ ^ n) →
      ∀ (d : Fin 2), ∀ i1 ≤ j', Analysis.cnorm (k - j') (fun x ↦
        iteratedDerivWithin i1 (fun s ↦ Tc d s x) (Icc B.tIn B.τ) t *
          iteratedDerivWithin (j' - i1) (fun s ↦ pd d (Fr s) x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (bd i1) :=
    fun Fr hFrs hFrsupp hcn d i1 hi1 ↦
      time_rates_force_good_transport_aux_term hab Mβ (k - j') j' (by omega) (fun s y ↦ B.U s y d)
        (hUd d) K.P L hP1 hL0
        (hUb d) CT hCT0 hCT Fr hFrs ℓ₀ hℓ₀pos (by rw [hℓ''def] at h4ℓ; linarith) hFrsupp Gz Λ hGz0
        (by simpa only [hLsc, hℓ''def] using hΛ1) ht hcn d i1 hi1
  have hsumθ := timeRows_rowOm_transport_aux_leib hab Tc (fun d s x ↦ pd d (Fθ s) x) hTcs hGθs
      j' (k - j') ht bd
    hbd0 (hTerm Fθ hFθs hFθsupp hcnθ)
  have hsumω := timeRows_rowOm_transport_aux_leib hab Tc (fun d s x ↦ pd d (Fω s) x) hTcs hGωs
      j' (k - j') ht bd
    hbd0 (hTerm Fω hFωs hFωsupp hcnω)
  clear hTerm hUb hcnθ hcnω hrows hRP hCT hsuppP hΦr
  set Tot : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * bd n1) with hTot
  have hTot0 : 0 ≤ Tot := by
    rw [hTot]; exact Finset.sum_nonneg fun n1 _ ↦ by have := hbd0 n1; positivity
  have hbook : Tot ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by
    have hE : max (envScale p R 1 t) 0 ≤ 2 * p.N ^ (-1 + p.β) := by
      refine max_le ?_ (by positivity)
      have h := (hA t ht).2
      unfold envScale LayerParams.thetaPark at *
      have : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
      rw [this, mul_one]; exact h
    have hσG : B.sigma κ ≤ p.gauge Cg := by
      unfold Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
            Real.sqrt_le_sqrt (mul_le_mul hG.kappa.2.1 hG.Aflat.2
              (by linarith [hG.Aflat.1]) (by linarith))
        _ = p.gauge Cg := Real.sqrt_mul_self (by linarith)
    have hνG : B.nu κ p.N ≤ p.N * p.gauge Cg := by
      unfold Background.nu
      refine mul_le_mul_of_nonneg_left ?_ hNle0
      calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := by
            refine Real.sqrt_le_sqrt ?_
            rw [div_eq_mul_inv]
            exact mul_le_mul hG.kappa.2.1
                ((inv_le_one₀ (by linarith [hG.Aflat.1])).2 hG.Aflat.1 |>.trans hGg1)
              (by have := hG.Aflat.1; positivity) (by linarith)
        _ = p.gauge Cg := Real.sqrt_mul_self (by linarith)
    have hg := time_rates_force_good_transport_aux_glue k j' Mβ jp hj'k hjMβ p.N (Real.log p.N)
        (p.gauge Cg) Cg p.β L K.P
      p.gammaStar CT (Crp (2 * k + 2)) CωS (Cb j') (Cb k) (B.nu κ p.N) (B.sigma κ)
        (max (envScale p R 1 t) 0) (2 * ℓ'')
      Φ Λ MX Lb1 Cω Aω Gz hN1 hlog1 rfl p.β_pos p.β_le (by rw [hp]; exact hexpo) hL1 hP1
        hG.P hγ1 hγG hCT0
      (hCrp1 _) hCω0 hCωle hCωS0 hCb0 (hCbm _ _ hj'k) hνG hσ0 hσG (le_max_right _ _)
        hE (by linarith)
      (by rw [hℓ''def, hℓ₀def, hell, hp]; ring) hMXdef hLb1 (by rw [hΦdef]) (by rw [hΛdef])
      (fun i ↦ by simp only [hAωdef, hAker, hbbar, lamPow]) (fun i2 ↦ by rw [hGzdef]) hΦ0 hAω0
        hGz0 (hN₇f p.N hN₇)
    simpa only [hTot, hbddef] using hg
  have hωfun : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) (Icc B.tIn B.τ) t) :=
    timeRows_mul_fun_aux_xsmooth hab (fun s x ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x)
      (by exact ((hTcs 0).mul (hGωs 0)).add ((hTcs 1).mul (hGωs 1))) j' t ht
  have hωsupp : tsupport (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) ℓ'' := by
    refine (time_rates_force_good_transport_aux_suppT (fun s x ↦
        Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) ℓ₀
      (fun s hs x hx ↦ ?_) j' ht).trans (Metric.closedBall_subset_ball (by rw [hℓ''def]; linarith))
    by_contra hxb
    apply hx
    have hz : ∀ d : Fin 2, pd d (Fω s) x = 0 := fun d ↦
      image_eq_zero_of_notMem_tsupport fun h ↦
        hxb (((tsupport_iteratedPartialDeriv_subset [d] _).trans (hFωts s hs)) h)
    change Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x = 0
    rw [hz 0, hz 1, mul_zero, mul_zero, add_zero]
  rw [hm0]
  have hθ' := hsumθ
  have hω' := hsumω
  simp only [hfunθ, hfunω]
  have hvel := velCnorm_biotSavart_le _ hωfun ℓ'' hℓ''pos hωsupp (k - j') Tot hTot0 hω'
  have hfin : Tot + 2 * (2 * ℓ'' * Tot) ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8 := by
    have h1 : 2 * (2 * ℓ'' * Tot) = (4 * ℓ'') * Tot := by ring
    have h2 : (4 * ℓ'') * Tot ≤ 1 * Tot := mul_le_mul_of_nonneg_right h4ℓ hTot0
    rw [h1]; linarith
  calc _ ≤ ENNReal.ofReal Tot + ENNReal.ofReal (2 * (2 * ℓ'' * Tot)) := add_le_add hθ' hvel
    _ = ENNReal.ofReal (Tot + 2 * (2 * ℓ'' * Tot)) :=
      (ENNReal.ofReal_add hTot0 (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

/-- The `n`-th time derivative of a sum of seven jointly smooth families is the sum of their `n`-th
time derivatives, grouped as the seven terms of the good force. -/
private theorem time_rates_force_good_aux_idw7 {a b : ℝ} (hab : a < b)
    (f1 f2 f3 f4 f5 f6 f7 : ℝ → R2 → ℝ)
    (h1 : EnvSmooth (Icc a b) f1) (h2 : EnvSmooth (Icc a b) f2) (h3 : EnvSmooth (Icc a b) f3)
    (h4 : EnvSmooth (Icc a b) f4)
    (h5 : EnvSmooth (Icc a b) f5) (h6 : EnvSmooth (Icc a b) f6) (h7 : EnvSmooth (Icc a b) f7)
    (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin n (fun s ↦
      ((((f1 s x + f2 s x) + f3 s x) + (f4 s x + f5 s x)) + f6 s x) + f7 s x) (Icc a b) t =
      ((((iteratedDerivWithin n (fun s ↦ f1 s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ f2 s x) (Icc a b) t) +
        iteratedDerivWithin n (fun s ↦ f3 s x) (Icc a b) t) +
        (iteratedDerivWithin n (fun s ↦ f4 s x) (Icc a b) t +
          iteratedDerivWithin n (fun s ↦ f5 s x) (Icc a b) t)) +
        iteratedDerivWithin n (fun s ↦ f6 s x) (Icc a b) t) + iteratedDerivWithin n (fun s ↦
          f7 s x) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have sl : ∀ f : ℝ → R2 → ℝ, EnvSmooth (Icc a b) f →
      ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ f s x) (Icc a b) t := fun f hf ↦
    ((timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (by exact_mod_cast le_top)
  have c1 := sl f1 h1
  have c2 := sl f2 h2
  have c3 := sl f3 h3
  have c4 := sl f4 h4
  have c5 := sl f5 h5
  have c6 := sl f6 h6
  have c7 := sl f7 h7
  rw [iteratedDerivWithin_fun_add ht hU ((((c1.add c2).add c3).add (c4.add c5)).add c6) c7,
    iteratedDerivWithin_fun_add ht hU (((c1.add c2).add c3).add (c4.add c5)) c6,
    iteratedDerivWithin_fun_add ht hU ((c1.add c2).add c3) (c4.add c5),
    iteratedDerivWithin_fun_add ht hU (c1.add c2) c3, iteratedDerivWithin_fun_add ht hU c1 c2,
    iteratedDerivWithin_fun_add ht hU c4 c5]

/-- A time derivative of a jointly smooth family whose slices are supported in a fixed closed ball
is smooth and compactly supported in space. -/
private theorem time_rates_force_good_aux_cs {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f) (ρ : ℝ)
    (hρ : ∀ s ∈ Icc a b, tsupport (fun x ↦ f s x) ⊆ Metric.closedBall (0 : R2) ρ) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) ∧
      HasCompactSupport (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) := by
  refine ⟨timeRows_mul_fun_aux_xsmooth hab f hf n t ht,
      hasCompactSupport_of_eq_zero_off (isCompact_closedBall (0 : R2) ρ)
    Metric.isClosed_closedBall fun x hx ↦ ?_⟩
  have h0 : ∀ s ∈ Icc a b, f s x = (fun _ ↦ (0 : ℝ)) s := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ s hs h)
  rw [iteratedDerivWithin_congr h0 ht]
  simp

/-- The budget of the good force: five shares `c/8` and two shares `c/16` add up to at most `c`. -/
private theorem time_rates_force_good_aux_sum (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) +
      ENNReal.ofReal (c / 16) + ENNReal.ofReal (c / 16) +
      ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) ≤ ENNReal.ofReal c := by
  have h8 : 0 ≤ c / 8 := by positivity
  have h16 : 0 ≤ c / 16 := by positivity
  rw [← ENNReal.ofReal_add h8 h8, ← ENNReal.ofReal_add (by positivity) h8,
      ← ENNReal.ofReal_add (by positivity) h16,
    ← ENNReal.ofReal_add (by positivity) h16, ← ENNReal.ofReal_add (by positivity) h8,
      ← ENNReal.ofReal_add (by positivity) h8]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Time rows of the good force of a piece. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each piece
`1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the good force has
`C^(m₀ - j')` norm plus velocity norm of its vorticity part at most `L^j' N^(-1/4)`. It adds the
bounds of the seven terms, quadratic, the two leaks, the two halves of the brace term, transport and
`RX`. -/
private theorem time_rates_force_good (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨N₀, hsm⟩ := time_rates_force_good_smooth Pr β Cg
  obtain ⟨N₁, hq⟩ := time_rates_force_good_quad Pr β Cg
  obtain ⟨N₂, hl⟩ := time_rates_force_good_leak Pr β Cg
  obtain ⟨N₃, hb⟩ := time_rates_force_good_brace Pr β Cg
  obtain ⟨N₄, htr⟩ := time_rates_force_good_transport Pr β Cg
  obtain ⟨N₅, hrx⟩ := time_rates_force_good_RX Pr β Cg
  refine ⟨max (max (max N₀ N₁) (max N₂ N₃)) (max N₄ N₅), ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩, hN₄, hN₅⟩ := hN
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hwf := hS.wf
  have hNpos : 0 < p.N := p.N_pos
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hBg.P_le
  have hc0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)
  have hjp0 : jp ≠ 0 := by omega
  obtain ⟨s1, o1, s2, o2, s3, o3, s4a, o4a, s4b, o4b, s5, o5, s6, o6, ρ, hρ⟩ :=
    hsm p hp hN₀ R K Nprev hG hS hGl hA hP hramp hburn jp hjp1 hjpM
  have r1 := timeRows_mul_fun_aux_xsmooth hab _ s1 j' t ht
  have r2 := timeRows_mul_fun_aux_xsmooth hab _ s2 j' t ht
  have r3 := timeRows_mul_fun_aux_xsmooth hab _ s3 j' t ht
  have r4a := timeRows_mul_fun_aux_xsmooth hab _ s4a j' t ht
  have r4b := timeRows_mul_fun_aux_xsmooth hab _ s4b j' t ht
  have r5 := timeRows_mul_fun_aux_xsmooth hab _ s5 j' t ht
  have r6 := timeRows_mul_fun_aux_xsmooth hab _ s6 j' t ht
  have q1 := time_rates_force_good_aux_cs hab _ o1 ρ (fun s hs ↦ (hρ s hs).1) j' t ht
  have q2 := time_rates_force_good_aux_cs hab _ o2 ρ (fun s hs ↦ (hρ s hs).2.1) j' t ht
  have q3 := time_rates_force_good_aux_cs hab _ o3 ρ (fun s hs ↦ (hρ s hs).2.2.1) j' t ht
  have q4a := time_rates_force_good_aux_cs hab _ o4a ρ (fun s hs ↦ (hρ s hs).2.2.2.1) j' t ht
  have q4b := time_rates_force_good_aux_cs hab _ o4b ρ (fun s hs ↦ (hρ s hs).2.2.2.2.1) j' t ht
  have q5 := time_rates_force_good_aux_cs hab _ o5 ρ (fun s hs ↦ (hρ s hs).2.2.2.2.2.1) j' t ht
  have q6 := time_rates_force_good_aux_cs hab _ o6 ρ (fun s hs ↦ (hρ s hs).2.2.2.2.2.2) j' t ht
  have eT :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) = fun x ↦
      ((((iteratedDerivWithin j' (fun s ↦ Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
        (Icc B.tIn B.τ) t +
          iteratedDerivWithin j' (fun s ↦
            Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦
          Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        (iteratedDerivWithin j' (fun s ↦
          advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y) (B.Th s) x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin j' (fun s ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
            (fun y ↦ B.Th s y - B.PMTh p.M s y) x) (Icc B.tIn B.τ) t)) +
        iteratedDerivWithin j' (fun s ↦
          Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp s x)
          (Icc B.tIn B.τ) t := by
    funext x
    rw [← time_rates_force_good_aux_idw7 hab _ _ _ _ _ _ _ s1 s2 s3 s4a s4b s5 s6 j' t ht x]
    refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
    show FgoodTh Pr p R Nprev jp s x = _
    rw [← (brace_split p R (pieceFam Pr p R Nprev jp) jp hwf s hs x).1]
    simp only [FgoodTh, hjp0, ite_false, Def46.FgTh]
  have eO :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) = fun x ↦
      ((((iteratedDerivWithin j' (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
        (Icc B.tIn B.τ) t +
          iteratedDerivWithin j' (fun s ↦
            Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦
          Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        (iteratedDerivWithin j' (fun s ↦
          advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y) (B.Om s) x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin j' (fun s ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
            (fun y ↦ B.Om s y - B.PMOm p.M s y) x) (Icc B.tIn B.τ) t)) +
        iteratedDerivWithin j' (fun s ↦
          Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x)
          (Icc B.tIn B.τ) t := by
    funext x
    rw [← time_rates_force_good_aux_idw7 hab _ _ _ _ _ _ _ o1 o2 o3 o4a o4b o5 o6 j' t ht x]
    refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
    show FgoodOm Pr p R Nprev jp s x = _
    rw [← (brace_split p R (pieceFam Pr p R Nprev jp) jp hwf s hs x).2]
    simp only [FgoodOm, hjp0, ite_false, Def46.FgOm]
  have b1 := hq p hp hN₁ R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm t
      ht jp hjp1 hjpM
  obtain ⟨b2, b3, b4a⟩ := hl p hp hN₂ R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm
      t ht jp hjp1 hjpM
  have b4b := hb p hp hN₃ R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm t
      ht jp hjp1 hjpM
  have b5 := htr p hp hN₄ R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm t
      ht jp hjp1 hjpM
  have b6 := hrx p hp hN₅ R K Nprev hG hS hGl hA hP hramp hburn j L hBg hNL j' hj' hj'm t
      ht jp hjp1 hjpM
  rw [eT, eO]
  refine (add_le_add (cnorm_add_seven_le r1 r2 r3 r4a r4b r5 r6)
      (velCnorm_biotSavart_add_seven_le q1 q2 q3 q4a q4b q5 q6)).trans ?_
  refine le_trans (le_of_eq ?_)
      ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4a) b4b)
    b5) b6).trans (time_rates_force_good_aux_sum _ hc0))
  ring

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

/-- The vorticity of the insertion force, the good force of piece 0, vanishes outside the ball of
radius `γ* ℓ` at every time of the stage. -/
private theorem time_rates_force_aux_insZero (Pr : Profiles) (Cg : ℝ) (p : LayerParams) {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hG : GaugeHyp κ p B K Nprev Cg)
    (hS : S4Hyp R p K)
    (hramp3 : ∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), FgoodOm Pr p R Nprev 0 t x = 0 := by
  intro x hx
  have hfun : FgoodOm Pr p R Nprev 0 t = Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t := by
    rfl
  rw [hfun, (insertionForce_real Pr p R Nprev t).2]
  obtain ⟨cθ, cω, -, -, -, hsupp, -, -⟩ :=
    insertionForce_coef_bounds Pr Cg p R K Nprev hG hS hramp3 t ht 0
  change (insertionForce Pr p R Nprev).om.g 1 0 t x * Real.cos (Pres2.phase R.X p.N 1 0 t x) = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h)), zero_mul]

/-- Above a threshold, the temperature and vorticity residuals of the zero mean correction are
jointly smooth on the stage interval, and the vorticity residual vanishes outside the union of the
closed ball of radius `max(γ* ℓ, P)` and the support of the bump `χ_c`. -/
private theorem time_rates_force_aux_corr (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → PotentialTheoryR2 →
      EnvSmooth (Icc B.tIn B.τ) (corrResTh Pr p R Nprev) ∧
      EnvSmooth (Icc B.tIn B.τ) (corrResOm Pr p R Nprev) ∧
      ∀ s ∈ Icc B.tIn B.τ,
        ∀ x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc,
        corrResOm Pr p R Nprev s x = 0 := by
  obtain ⟨N0, h0⟩ := layer_cut_smooth_aux_real Pr β Cg
  obtain ⟨N1, h1⟩ := layer_cut_smooth Pr β Cg
  refine ⟨max N0 N1, fun p hpβ hpN κ B R K Nprev hG hH hGl hP ↦ ?_⟩
  obtain ⟨⟨hθs, -⟩, ⟨hΩs, -⟩⟩ := h0 p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH
  obtain ⟨-, -, huext⟩ := h1 p hpβ ((le_max_right _ _).trans hpN) R K Nprev hG hH
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  obtain ⟨hTh, hU, hOm, -, -, -, -⟩ := piece_jointSmooth_auxBg hwf
  have hsub : Icc B.tIn B.τ ×ˢ (univ : Set R2) ⊆ Iic B.τ ×ˢ univ :=
    Set.prod_mono Icc_subset_Iic_self subset_rfl
  have hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ uLayer Pr p R Nprev t x i))
      (Icc B.tIn B.τ ×ˢ univ) := by
    intro i
    refine ((huext i).mono hsub).congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    change uLayer Pr p R Nprev t x i = if B.tIn ≤ t then uLayer Pr p R Nprev t x i else 0
    rw [ite_eq_left ht.1]
  have hsuppω : ∀ t ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
      omegaPieces Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hs, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
    have hx' : x ∉ seedSupp Pr p R t := fun h ↦ hx (Metric.ball_subset_closedBall (hball h))
    unfold omegaPieces
    apply Finset.sum_eq_zero
    intro j _
    unfold Pres2.realOm
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro q _
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [(piece_succ Pr p R Nprev).1]
      change (0 : ℝ) * _ = 0
      exact zero_mul _
    · have hsub' := (hs j hj0 l q).2.1
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hsub' h)), zero_mul]
  have hOmK : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) K.P, B.Om t x = 0 :=
    fun t ht x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.omSupp t ht h)
  have hker := Kit.paramKernel_contDiffOn (P := ℝ)
      (E := ℝ) (Icc B.tIn B.τ) (convex_Icc _ _) isClosed_Icc hUq
    (fun _ ↦ (1 : ℝ)) (locallyIntegrable_const 1) (omegaPieces Pr p R Nprev)
      (p.gammaStar * p.ell) hΩs hsuppω
  have hct : ContDiffOn ℝ ∞ (fun t ↦ ∫ y, omegaPieces Pr p R Nprev t y) (Icc B.tIn B.τ) := by
    have hι : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc B.tIn B.τ) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have h := hker.comp hι (fun t ht ↦ ⟨ht, mem_univ _⟩)
    refine h.congr (fun t _ ↦ ?_)
    change ∫ y, omegaPieces Pr p R Nprev t y = ∫ y, (1 : ℝ) • omegaPieces Pr p R Nprev t (0 - y)
    simp only [one_smul, zero_sub]
    exact (integral_neg_eq_self (fun y ↦ omegaPieces Pr p R Nprev t y) volume).symm
  have hc : ContDiffOn ℝ ∞ (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ -(∫ x, omegaPieces Pr p R Nprev t x)) (Icc B.tIn B.τ)
    exact hct.neg
  have hc' : ContDiffOn ℝ ∞ (derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ))
      (Icc B.tIn B.τ) :=
    contDiffOn_infty.2 fun n ↦ hc.derivWithin hUq (by exact_mod_cast le_top)
  have hχ : ContDiff ℝ ∞ Pr.χc := Pr.hχc.smooth
  have hcV : ContDiff ℝ ∞ (corrVel Pr) := biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact
  have hχJ : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) (x : R2) ↦ Pr.χc x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_xonly hχ
  have hcVi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) (x : R2) ↦ corrVel Pr x i))
      (Icc B.tIn B.τ ×ˢ univ) := fun i ↦
    piece_jointSmooth_auxJ_xonly ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hcV)
  have hθs' : ContDiffOn ℝ ∞ (Function.uncurry (thetaLayer Pr p R Nprev))
      (Icc B.tIn B.τ ×ˢ univ) := hθs
  have hΩs' : ContDiffOn ℝ ∞ (Function.uncurry (omegaPieces Pr p R Nprev))
      (Icc B.tIn B.τ ×ˢ univ) := hΩs
  have hTL := piece_jointSmooth_auxJ_add hTh hθs'
  have hA1 := Fgood_jointSmooth_auxAdvect hUq hcVi hTL
  have hRT : ContDiffOn ℝ ∞ (Function.uncurry (corrResTh Pr p R Nprev)) (Icc B.tIn B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) (piece_jointSmooth_auxJ_smul hc hA1)
  have hUu : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ (B.U t x + uLayer Pr p R Nprev t x) i))
      (Icc B.tIn B.τ ×ˢ univ) := fun i ↦
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_add (hU i) (hu i))
  have hcχ := piece_jointSmooth_auxJ_smul hc hχJ
  have hA2 := Fgood_jointSmooth_auxAdvect hUq hUu hcχ
  have hOL := piece_jointSmooth_auxJ_add hOm hΩs'
  have hA3 := Fgood_jointSmooth_auxAdvect hUq hcVi hOL
  have hT1 := piece_jointSmooth_auxJ_smul hc' hχJ
  have hT3 := piece_jointSmooth_auxJ_smul hc hA3
  have hRO : ContDiffOn ℝ ∞ (Function.uncurry (corrResOm Pr p R Nprev)) (Icc B.tIn B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add hT1 hA2) hT3)
  refine ⟨hRT, hRO, fun s hs x hx ↦ ?_⟩
  set Kc : Set R2 := Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc
  have hKcl : IsClosed Kc := Metric.isClosed_closedBall.union (isClosed_tsupport _)
  have hχ0 : ∀ y ∉ Kc, Pr.χc y = 0 :=
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (Or.inr h)
  have hcχ0 : ∀ y ∉ Kc, corrCoeff Pr p R Nprev s * Pr.χc y = 0 := fun y hy ↦ by
    rw [hχ0 y hy, mul_zero]
  have hOL0 : ∀ y ∉ Kc, B.Om s y + omegaPieces Pr p R Nprev s y = 0 := by
    intro y hy
    have hyB : y ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) :=
      fun h ↦ hy (Or.inl h)
    rw [hOmK s hs y (fun h ↦ hyB (Metric.closedBall_subset_closedBall (le_max_right _ _) h)),
      hsuppω s hs y (fun h ↦ hyB (Metric.closedBall_subset_closedBall (le_max_left _ _) h)),
        add_zero]
  change derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) s * Pr.χc x +
      advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) (fun y ↦
        corrCoeff Pr p R Nprev s * Pr.χc y) x +
      corrCoeff Pr p R Nprev s * advect (corrVel Pr) (fun y ↦
        B.Om s y + omegaPieces Pr p R Nprev s y) x = 0
  rw [hχ0 x hx, mul_zero, zero_add, advect_eq_zero_of_eq_zero_off hKcl hcχ0 _ x hx, zero_add,
    advect_eq_zero_of_eq_zero_off hKcl hOL0 _ x hx, mul_zero]

/-- Time rows of the whole layer force, the time analogue of the force bound of Proposition 4.9(ii).
Above a threshold depending on the profiles, `β` and `Cg`, under the gauge, stage, global and
amplitude hypotheses, potential theory, the burn-in conditions and background time data of order `j`
with rate `L ≥ Nprev`: for `j' ≤ j` with `j' ≤ m₀` and every time of the stage, the `j'`-th time
derivative of the layer force has `C^(m₀ - j')` norm of its temperature part plus velocity norm of
its vorticity part at most `L^(j'+1) (M + 2) N^(-1/4)`.

Each time derivative costs one space derivative of the budget `m₀` and one factor of the rate `L`.
The proof adds the end terms (`time_rates_force_ends`), the good forces of the pieces
(`time_rates_force_good`) and the corrector residual (`time_rates_force_corr`). -/
theorem time_rates_force (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FlayerTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                FlayerOm Pr p R Nprev s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨Na, ha⟩ := time_rates_force_ends Pr β Cg
  obtain ⟨Nb, hb⟩ := time_rates_force_good Pr β Cg
  obtain ⟨Nc, hc⟩ := time_rates_force_corr Pr β Cg
  obtain ⟨NF, hFj⟩ := Fgood_jointSmooth Pr β Cg
  obtain ⟨NJ, hJ⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨NR, hR⟩ := time_rates_force_aux_corr Pr β Cg
  refine ⟨max (max (max Na Nb) (max Nc NF)) (max NJ NR), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hA hP hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNa, hNb⟩, hNc, hNF⟩, hNJ, hNR⟩ := hpN
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hN4 : 0 ≤ p.N ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hX : 0 ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) := mul_nonneg (pow_nonneg hL0 _) hN4
  have hLp : L ^ j' * p.N ^ (-(1 / 4 : ℝ)) ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.le_succ j')) hN4
  have hLp2 : L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2 :=
    div_le_div_of_nonneg_right hLp zero_le_two
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hKcpt :
      IsCompact (Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc) :=
    (isCompact_closedBall _ _).union Pr.hχc.compact.isCompact
  have hKcl :
      IsClosed (Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc) :=
    Metric.isClosed_closedBall.union (isClosed_tsupport _)
  have hballK : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆
      Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc := fun y hy ↦
    Or.inl (Metric.closedBall_subset_closedBall (le_max_left _ _)
      (Metric.ball_subset_closedBall hy))
  have hcbK : Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ⊆
      Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc :=
        fun y hy ↦ Or.inl hy
  have hFg := hFj p hpβ hNF R K Nprev hG hH hP
  obtain ⟨hRT, hRO, hROz⟩ := hR p hpβ hNR R K Nprev hG hH hGl hP
  have hJM := hJ p hpβ hNJ R K Nprev hG hH p.M hM1
  have hFtS := Fgood_jointSmooth_auxReal R hwf p.N (P := Ftilde Pr p R Nprev p.M)
    (fun l q ↦ (hJM l q).2.2.1) (fun l q ↦ (hJM l q).2.2.2)
  simp only [piece_jointSmooth_auxJ_unc] at hFtS
  have hFtZ : ∀ s ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc,
      Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x = 0 := by
    intro s hs
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH s hs
    refine (Fgood_jointSmooth_auxRealSupp R.X p.N (P := Ftilde Pr p R Nprev p.M) (t := s)
      (K := Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc)
      ⟨fun l q x hx ↦ ?_, fun l q x hx ↦ ?_⟩).2
    · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hballK (hball ((hsp p.M hM1 l q).2.2.1 h)))
    · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hballK (hball ((hsp p.M hM1 l q).2.2.2 h)))
  have hGz : ∀ jp < p.M + 1, ∀ s ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) ∪ tsupport Pr.χc,
        FgoodOm Pr p R Nprev jp s x = 0 := by
    intro jp hjp s hs x hx
    rcases Nat.eq_zero_or_pos jp with h0 | hpos
    · subst h0
      exact time_rates_force_aux_insZero Pr Cg p R K Nprev hG hH hramp3 s hs x
          (fun h ↦ hx (hballK h))
    · exact time_rates_force_aux_FgoodOmZero Pr p R K Nprev hH hGl s hs jp hpos x
          (fun h ↦ hx (hcbK h))
  have hF : ∀ jp < p.M + 1, ContDiff ℝ ∞
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) :=
    fun jp _ ↦ (time_rates_force_aux_slice hab (FgoodTh Pr p R Nprev jp) (hFg jp).1 j' t ht).1
  have hG' : ∀ jp < p.M + 1,
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
        FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) ∧
      HasCompactSupport (fun x ↦
        iteratedDerivWithin j' (fun s ↦ FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) :=
    fun jp hjp ↦ ⟨(time_rates_force_aux_slice hab (FgoodOm Pr p R Nprev jp) (hFg jp).2 j' t ht).1,
      (time_rates_force_aux_sliceZero (FgoodOm Pr p R Nprev jp) hKcpt hKcl (hGz jp hjp) j' t ht).2⟩
  have hFt : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) :=
    (time_rates_force_aux_slice hab
      (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M)) hFtS.1 j' t ht).1
  have hGt : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ∧
      HasCompactSupport (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) :=
    ⟨(time_rates_force_aux_slice hab
      (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M)) hFtS.2 j' t ht).1,
      (time_rates_force_aux_sliceZero (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M))
        hKcpt hKcl hFtZ j' t ht).2⟩
  have hCθ : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) :=
    (time_rates_force_aux_slice hab (corrResTh Pr p R Nprev) hRT j' t ht).1
  have hCω : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t) ∧
      HasCompactSupport (fun x ↦
        iteratedDerivWithin j' (fun s ↦ corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t) :=
    ⟨(time_rates_force_aux_slice hab (corrResOm Pr p R Nprev) hRO j' t ht).1,
      (time_rates_force_aux_sliceZero (corrResOm Pr p R Nprev) hKcpt hKcl hROz j' t ht).2⟩
  obtain ⟨-, hsθc, hsθ⟩ := timeRows_rowTh_quad_aux_dsum hab (fun jp s x ↦
      FgoodTh Pr p R Nprev jp s x) j' t ht
    (p.M + 1) (fun jp _ ↦ (hFg jp).1)
  obtain ⟨-, hsωc, hsω⟩ := timeRows_rowTh_quad_aux_dsum hab (fun jp s x ↦
      FgoodOm Pr p R Nprev jp s x) j' t ht
    (p.M + 1) (fun jp _ ↦ (hFg jp).2)
  have hFtc :=
    (time_rates_force_aux_slice hab
        (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M)) hFtS.1 j' t ht).2
  have hGtc :=
    (time_rates_force_aux_slice hab
        (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M)) hFtS.2 j' t ht).2
  have hCθc := (time_rates_force_aux_slice hab (corrResTh Pr p R Nprev) hRT j' t ht).2
  have hCωc := (time_rates_force_aux_slice hab (corrResOm Pr p R Nprev) hRO j' t ht).2
  have hθ : (fun x ↦ iteratedDerivWithin j' (fun s ↦ FlayerTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
      fun x ↦ (∑ jp ∈ Finset.range (p.M + 1),
          iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x)
          (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t := by
    funext x
    have e1 := iteratedDerivWithin_fun_add ht hUq ((hsθc x).add (hFtc x)) (hCθc x)
    have e2 := iteratedDerivWithin_fun_add ht hUq (hsθc x) (hFtc x)
    have e3 := congrFun hsθ x
    calc iteratedDerivWithin j' (fun s ↦ FlayerTh Pr p R Nprev s x) (Icc B.tIn B.τ) t
        = iteratedDerivWithin j' (fun s ↦
          ((∑ jp ∈ Finset.range (p.M + 1), FgoodTh Pr p R Nprev jp s x) +
            Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) +
              corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t := rfl
      _ = _ := by simp only [e1, e2, e3]
  have hω : (fun x ↦ iteratedDerivWithin j' (fun s ↦ FlayerOm Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
      fun x ↦ (∑ jp ∈ Finset.range (p.M + 1),
          iteratedDerivWithin j' (fun s ↦ FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
          (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t := by
    funext x
    have e1 := iteratedDerivWithin_fun_add ht hUq ((hsωc x).add (hGtc x)) (hCωc x)
    have e2 := iteratedDerivWithin_fun_add ht hUq (hsωc x) (hGtc x)
    have e3 := congrFun hsω x
    calc iteratedDerivWithin j' (fun s ↦ FlayerOm Pr p R Nprev s x) (Icc B.tIn B.τ) t
        = iteratedDerivWithin j' (fun s ↦
          ((∑ jp ∈ Finset.range (p.M + 1), FgoodOm Pr p R Nprev jp s x) +
            Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) +
              corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t := rfl
      _ = _ := by simp only [e1, e2, e3]
  have hends := ha p hpβ hNa R K Nprev hG hH hGl hA hP hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  have hbF : ∀ jp < p.M + 1,
      Analysis.cnorm (p.m0 - j') (fun x ↦
        iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) +
        velCnorm (p.m0 - j') (biotSavart
          (fun x ↦ iteratedDerivWithin j' (fun s ↦
            FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)) ≤
        ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ))) := by
    intro jp hjp
    rcases Nat.eq_zero_or_pos jp with h0 | hpos
    · subst h0
      exact hends.1.trans (ENNReal.ofReal_le_ofReal hLp)
    · exact (hb p hpβ hNb R K Nprev hG hH hGl hA hP hramp3 hburn j L hBg hNL j' hj'
          hj'm t ht jp hpos
        (by omega)).trans (ENNReal.ofReal_le_ofReal hLp)
  have hbt : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) +
      velCnorm (p.m0 - j') (biotSavart (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2) :=
        hends.2.trans (ENNReal.ofReal_le_ofReal hLp2)
  have hbc : Analysis.cnorm (p.m0 - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) +
      velCnorm (p.m0 - j') (biotSavart
        (fun x ↦ iteratedDerivWithin j' (fun s ↦ corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2) :=
    hc p hpβ hNc R K Nprev hG hH hGl hA hP hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  have hfin := time_rates_force_aux_assemble (p.m0 - j') p.M _ hX
    (fun jp x ↦ iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)
    (fun jp x ↦ iteratedDerivWithin j' (fun s ↦ FgoodOm Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)
    _ _ _ _ hF hG' hFt hGt hCθ hCω hbF hbt hbc
  have e1 := congrArg (Analysis.cnorm (p.m0 - j')) hθ
  have e2 := congrArg (fun f : R2 → ℝ ↦ velCnorm (p.m0 - j') (biotSavart f)) hω
  rw [e1, e2]
  refine hfin.trans_eq ?_
  congr 1
  ring

/-- The threshold on the frequency above which `time_rates_force` applies, chosen from that
existence statement. -/
def NthrForce (Pr : Profiles) (β Cg : ℝ) : ℝ := Classical.choose (time_rates_force Pr β Cg)

/-- The time rows of the layer force hold for every layer whose frequency is at least `NthrForce`:
the `j'`-th time derivative of the force is at most `L^(j'+1) (M + 2) N^(-1/4)` in `C^(m₀ - j')`
plus velocity norm. -/
theorem nthrForce_spec (Pr : Profiles) (β Cg : ℝ) :
    ∀ (p : LayerParams), p.β = β → NthrForce Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FlayerTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                FlayerOm Pr p R Nprev s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ)))) :=
  Classical.choose_spec (time_rates_force Pr β Cg)

end Layer
end BoussinesqBlowup
