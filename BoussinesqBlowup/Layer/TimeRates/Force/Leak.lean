/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows

/-!
# Time rates of the leak terms

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_leak_aux_final`: Final arithmetic for one pair of presentations in the leak
  terms: when `m + j' = m₀ ≤ 1/(8β)`, `M + 1 ≥ 1/β²` and the gauge powers are absorbed by
  `N^(11/4)`, the product of the velocity error bound of one presentation, the realized packet bound
  of the other and the time rate `X^j'` is at most `L^j' N^(-1/4) / 16`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The time rate bound `X ≤ (2 + C G^C Γ) N L` with `j' ≤ m₀` gives
`X^j' ≤ (2 + C)^m₀ G^(C m₀) Γ^m₀ N^j' L^j'`; both final arithmetic lemmas below use it. -/
private theorem time_rates_force_good_leak_aux_rate_pow {N G Γ L X Cbm : ℝ} {j' mβ : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hG0 : 0 < G) (hGC : 1 ≤ G ^ Cbm) (hΓ1 : 1 ≤ Γ)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 + Cbm * G ^ Cbm * Γ) * N * L) (hCbm : 0 ≤ Cbm) (hjle : j' ≤ mβ) :
    X ^ j' ≤ (2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j') := by
  have hN0 : 0 ≤ N := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨W3, hW3⟩ : ∃ x : ℝ, x = (2 + Cbm) * G ^ Cbm * Γ := ⟨_, rfl⟩
  have hXb : X ≤ W3 * (N * L) := by
    rw [hW3]
    refine hX.trans ?_
    have : 2 + Cbm * G ^ Cbm * Γ ≤ (2 + Cbm) * G ^ Cbm * Γ := by
      have h1 : (2 : ℝ) ≤ 2 * (G ^ Cbm * Γ) := by
        have := one_le_mul_of_one_le_of_one_le hGC hΓ1; linarith
      nlinarith [mul_nonneg hCbm (le_trans zero_le_one (one_le_mul_of_one_le_of_one_le hGC hΓ1))]
    calc (2 + Cbm * G ^ Cbm * Γ) * N * L = (2 + Cbm * G ^ Cbm * Γ) * (N * L) := by ring
      _ ≤ ((2 + Cbm) * G ^ Cbm * Γ) * (N * L) :=
        mul_le_mul_of_nonneg_right this (mul_nonneg hN0 hL0)
  have hb1 : 1 ≤ W3 := by
    have : (1 : ℝ) ≤ 2 + Cbm := by linarith
    rw [hW3]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hGC) hΓ1
  have hNL0 : 0 ≤ N ^ j' * L ^ j' := mul_nonneg (pow_nonneg hN0 _) (pow_nonneg hL0 _)
  calc X ^ j' ≤ (W3 * (N * L)) ^ j' := pow_le_pow_left₀ hX0 hXb _
    _ = W3 ^ j' * (N ^ j' * L ^ j') := by rw [mul_pow, mul_pow]
    _ ≤ W3 ^ mβ * (N ^ j' * L ^ j') :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 hjle) hNL0
    _ = (2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j') := by
        rw [hW3, mul_pow, mul_pow, ← Real.rpow_mul_natCast hG0.le]

/-- Final arithmetic for one pair of presentations in the leak terms: when `m + j' = m₀ ≤ 1/(8β)`,
`M + 1 ≥ 1/β²` and the gauge powers are absorbed by `N^(11/4)`, the product of the velocity error
bound of one presentation, the realized packet bound of the other and the time rate `X^j'` is at
most `L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_leak_aux_final (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80)
    (mβ Mβ m j' eD jtop : ℕ)
    (hmj : m + j' = mβ) (hm0 : (mβ : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (Mβ : ℝ) + 1)
    (N G cg Γ L ν ϑ Sl V X LQ1 LT1 cq ct CD Crp' Cωm Cbm : ℝ)
    (hN : 1 ≤ N) (hG : 1 ≤ G) (hΓ1 : 1 ≤ Γ) (hΓG : Γ ≤ G ^ cg) (hL : 1 ≤ L)
    (hν0 : 0 ≤ ν) (hν : ν ≤ N * Γ) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * N ^ (-1 + β))
    (hSl0 : 0 ≤ Sl) (hSl : Sl ≤ N * Γ * 2 ^ Mβ) (hV : V ≤ 12 * Γ)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 + Cbm * G ^ Cbm * Γ) * N * L) (hCbm : 0 ≤ Cbm)
    (hLQ1 : 1 ≤ LQ1) (hLQ : LQ1 ≤ 2 ^ Mβ + 1) (hLT1 : 1 ≤ LT1) (hLT : LT1 ≤ 2 ^ Mβ + 1)
    (hcq0 : 0 ≤ cq) (hcq : cq ≤ (Mβ : ℝ) + 1) (hct0 : 0 ≤ ct) (hct : ct ≤ (Mβ : ℝ) + 1)
    (hCD : 0 ≤ CD) (hCrp : 0 ≤ Crp') (hCωm : 0 ≤ Cωm)
    (habs : 16 * (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
      Crp' * (2 ^ Mβ + 1) *
        (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * ((jtop : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) * Cωm * 2 *
          (4 * (2 ^ Mβ + 1)) ^ jtop *
        (2 + Cbm) ^ mβ) * G ^ (Cωm + Cωm + Cbm * mβ + cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) ≤
          N ^ (11 / 4 : ℝ)) :
    V * (2 ^ (m + j' + 1) * (CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) *
        (Crp' * LT1 * (2 * LT1 * Γ ^ 2) ^ (m + 1) * ((jtop : ℝ) + 1) *
          (Sl * (ct * (Cωm * G ^ Cωm * ϑ))) *
          (4 * Γ ^ 3 * LT1) ^ jtop * N ^ (m + 1)) * X ^ j') ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hmle : m ≤ mβ := by omega
  have hjle : j' ≤ mβ := by omega
  have h2M0 : (0 : ℝ) ≤ 2 ^ Mβ := by positivity
  have h2M1 : (1 : ℝ) ≤ 2 ^ Mβ + 1 := by linarith
  have hGC : 1 ≤ G ^ Cbm := Real.one_le_rpow hG hCbm
  have hGω : 0 ≤ G ^ Cωm := Real.rpow_nonneg hG0.le _
  have hpow2 : (2 : ℝ) ^ (m + j' + 1) ≤ 2 ^ (mβ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLQe : LQ1 ^ eD ≤ (2 ^ Mβ + 1) ^ eD := pow_le_pow_left₀ (by linarith) hLQ _
  have hT2 : (2 * LT1 * Γ ^ 2) ^ (m + 1) ≤ (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1)) := by
    have hb : 2 * LT1 * Γ ^ 2 ≤ 2 * (2 ^ Mβ + 1) * Γ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLT zero_le_two) (pow_nonneg hΓ0 2)
    have h1 : 1 ≤ 2 * (2 ^ Mβ + 1) * Γ ^ 2 := by
      have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ1
      have : 1 ≤ (2 ^ Mβ + 1) * Γ ^ 2 := one_le_mul_of_one_le_of_one_le h2M1 hΓ21
      linarith
    have hLT0 : 0 ≤ LT1 := by linarith
    calc (2 * LT1 * Γ ^ 2) ^ (m + 1) ≤ (2 * (2 ^ Mβ + 1) * Γ ^ 2) ^ (m + 1) :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hLT0) (pow_nonneg hΓ0 2)) hb _
      _ ≤ (2 * (2 ^ Mβ + 1) * Γ ^ 2) ^ (mβ + 1) := pow_le_pow_right₀ h1 (by omega)
      _ = ((2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1))) := by rw [mul_pow, pow_mul]
  have hW : (4 * Γ ^ 3 * LT1) ^ jtop ≤ (4 * (2 ^ Mβ + 1)) ^ jtop * Γ ^ (3 * jtop) := by
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc 4 * Γ ^ 3 * LT1 ≤ 4 * Γ ^ 3 * (2 ^ Mβ + 1) := by gcongr
      _ = 4 * (2 ^ Mβ + 1) * Γ ^ 3 := by ring
  have hXj : X ^ j' ≤ (2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j') :=
    time_rates_force_good_leak_aux_rate_pow hN hL hG0 hGC hΓ1 hX0 hX hCbm hjle
  have hq0 : 0 ≤ (N ^ (2 * β) / N) ^ (Mβ + 1) := by positivity
  have hNb0 : 0 ≤ N ^ (-1 + β) := Real.rpow_nonneg hN0.le _
  have hstep :
      V * (2 ^ (m + j' + 1) * (CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) * (Crp' * LT1 * (2 * LT1 * Γ ^ 2) ^ (m + 1) * ((jtop : ℝ) + 1) *
      (Sl * (ct * (Cωm * G ^ Cωm * ϑ))) * (4 * Γ ^ 3 * LT1) ^ jtop * N ^ (m + 1)) * X ^ j') ≤
      (12 * Γ) * (2 ^ (mβ + 1) *
        (CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD * ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm *
      (2 * N ^ (-1 + β))))) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1)) * (Crp' * (2 ^ Mβ + 1) *
      ((2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1))) * ((jtop : ℝ) + 1) *
        ((N * Γ * 2 ^ Mβ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm *
      (2 * N ^ (-1 + β))))) * ((4 * (2 ^ Mβ + 1)) ^ jtop * Γ ^ (3 * jtop)) * N ^ (m + 1)) *
      ((2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j'))) := by
    have hA0 : 0 ≤ Cωm * G ^ Cωm * ϑ := by positivity
    have hA : Cωm * G ^ Cωm * ϑ ≤ Cωm * G ^ Cωm * (2 * N ^ (-1 + β)) :=
      mul_le_mul_of_nonneg_left hϑ (by positivity)
    have hcqA : cq * (Cωm * G ^ Cωm * ϑ) ≤ ((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))) :=
      mul_le_mul hcq hA hA0 (by positivity)
    have hctA : ct * (Cωm * G ^ Cωm * ϑ) ≤ ((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))) :=
      mul_le_mul hct hA hA0 (by positivity)
    have hG0Q : ν * (cq * (Cωm * G ^ Cωm * ϑ)) ≤
        (N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β)))) :=
      mul_le_mul hν hcqA (by positivity) (by positivity)
    have hA0T : Sl * (ct * (Cωm * G ^ Cωm * ϑ)) ≤
        (N * Γ * 2 ^ Mβ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β)))) :=
      mul_le_mul hSl hctA (by positivity) (by positivity)
    have hLQ0 : 0 ≤ LQ1 := le_trans zero_le_one hLQ1
    have hLT0 : 0 ≤ LT1 := le_trans zero_le_one hLT1
    have h2M10 : (0 : ℝ) ≤ 2 ^ Mβ + 1 := le_trans zero_le_one h2M1
    have hjt0 : (0 : ℝ) ≤ (jtop : ℝ) + 1 := by positivity
    have hΓ20 : 0 ≤ Γ ^ 2 := pow_nonneg hΓ0 2
    have hΓ30 : 0 ≤ Γ ^ 3 := pow_nonneg hΓ0 3
    have gU : CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
        (N ^ (2 * β) / N) ^ (Mβ + 1) ≤
        CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD *
          ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) * N ^ m *
          (N ^ (2 * β) / N) ^ (Mβ + 1) := by
      have s1 : CD * Γ ^ eD * LQ1 ^ eD ≤ CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD :=
        mul_le_mul_of_nonneg_left hLQe (mul_nonneg hCD (pow_nonneg hΓ0 _))
      have s2 := mul_le_mul s1 hG0Q (mul_nonneg hν0 (mul_nonneg hcq0 hA0))
        (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _)) (pow_nonneg h2M10 _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 (pow_nonneg hN0.le _)) hq0
    have gT : Crp' * LT1 * (2 * LT1 * Γ ^ 2) ^ (m + 1) * ((jtop : ℝ) + 1) *
        (Sl * (ct * (Cωm * G ^ Cωm * ϑ))) *
        (4 * Γ ^ 3 * LT1) ^ jtop * N ^ (m + 1) ≤
        Crp' * (2 ^ Mβ + 1) * ((2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1))) *
          ((jtop : ℝ) + 1) *
          ((N * Γ * 2 ^ Mβ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) *
          ((4 * (2 ^ Mβ + 1)) ^ jtop * Γ ^ (3 * jtop)) * N ^ (m + 1) := by
      have s1 : Crp' * LT1 ≤ Crp' * (2 ^ Mβ + 1) := mul_le_mul_of_nonneg_left hLT hCrp
      have s2 :=
        mul_le_mul s1 hT2 (pow_nonneg
            (mul_nonneg (mul_nonneg zero_le_two hLT0) (pow_nonneg hΓ0 _)) _)
        (mul_nonneg hCrp h2M10)
      have s3 := mul_le_mul_of_nonneg_right s2 hjt0
      have s4 := mul_le_mul s3 hA0T (mul_nonneg hSl0 (mul_nonneg hct0 hA0))
        (mul_nonneg (mul_nonneg (mul_nonneg hCrp h2M10)
          (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two h2M10) _) (pow_nonneg hΓ0 _))) hjt0)
      have s5 :=
        mul_le_mul s4 hW (pow_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΓ0 _)) hLT0) _)
        (le_trans
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hCrp hLT0)
              (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two hLT0)
          (pow_nonneg hΓ0 _)) _)) hjt0) (mul_nonneg hSl0 (mul_nonneg hct0 hA0))) s4)
      exact mul_le_mul_of_nonneg_right s5 (pow_nonneg hN0.le _)
    have nA : 0 ≤ Cωm * G ^ Cωm * (2 * N ^ (-1 + β)) :=
      mul_nonneg (mul_nonneg hCωm hGω) (mul_nonneg zero_le_two hNb0)
    have nM1 : (0 : ℝ) ≤ (Mβ : ℝ) + 1 := by positivity
    have nU : 0 ≤ CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
        (N ^ (2 * β) / N) ^ (Mβ + 1) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _)) (pow_nonneg hLQ0 _))
        (mul_nonneg hν0 (mul_nonneg hcq0 hA0))) (pow_nonneg hN0.le _)) hq0
    have nU' : 0 ≤ CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD *
        ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) * N ^ m *
        (N ^ (2 * β) / N) ^ (Mβ + 1) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _))
          (pow_nonneg h2M10 _))
        (mul_nonneg (mul_nonneg hN0.le hΓ0) (mul_nonneg nM1 nA))) (pow_nonneg hN0.le _)) hq0
    have nT : 0 ≤ Crp' * LT1 * (2 * LT1 * Γ ^ 2) ^ (m + 1) * ((jtop : ℝ) + 1) *
        (Sl * (ct * (Cωm * G ^ Cωm * ϑ))) *
        (4 * Γ ^ 3 * LT1) ^ jtop * N ^ (m + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCrp hLT0)
        (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two hLT0) hΓ20) _)) hjt0) (mul_nonneg hSl0
          (mul_nonneg hct0 hA0)))
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΓ30) hLT0) _)) (pow_nonneg hN0.le _)
    have nT' : 0 ≤ Crp' * (2 ^ Mβ + 1) * ((2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1))) *
        ((jtop : ℝ) + 1) *
        ((N * Γ * 2 ^ Mβ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) *
        ((4 * (2 ^ Mβ + 1)) ^ jtop * Γ ^ (3 * jtop)) * N ^ (m + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCrp h2M10)
        (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two h2M10) _) (pow_nonneg hΓ0 _))) hjt0)
        (mul_nonneg (mul_nonneg (mul_nonneg hN0.le hΓ0) h2M0) (mul_nonneg nM1 nA)))
        (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h2M10) _) (pow_nonneg hΓ0 _)))
          (pow_nonneg hN0.le _)
    have n2 : (0 : ℝ) ≤ 2 ^ (mβ + 1) := pow_nonneg zero_le_two _
    have g1 := mul_le_mul hpow2 gU nU n2
    have g2 := mul_le_mul g1 gT nT (mul_nonneg n2 nU')
    have g3 := mul_le_mul g2 hXj (pow_nonneg hX0 _) (mul_nonneg (mul_nonneg n2 nU') nT')
    exact mul_le_mul hV g3 (mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) nU) nT) (pow_nonneg hX0 _))
      (mul_nonneg (by norm_num) hΓ0)
  refine hstep.trans ?_
  have hreg :
      (12 * Γ) * (2 ^ (mβ + 1) *
        (CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD * ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm *
      (2 * N ^ (-1 + β))))) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1)) * (Crp' * (2 ^ Mβ + 1) *
      ((2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * Γ ^ (2 * (mβ + 1))) * ((jtop : ℝ) + 1) *
        ((N * Γ * 2 ^ Mβ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm *
      (2 * N ^ (-1 + β))))) * ((4 * (2 ^ Mβ + 1)) ^ jtop * Γ ^ (3 * jtop)) * N ^ (m + 1)) *
      ((2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j'))) =
      (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 * Crp' * (2 ^ Mβ + 1) *
        (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * ((jtop : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) * Cωm * 2 *
          (4 * (2 ^ Mβ + 1)) ^ jtop *
        (2 + Cbm) ^ mβ) * Γ ^ (eD + 3 * mβ + 3 * jtop + 5) * (G ^ Cωm * G ^ Cωm * G ^ (Cbm * mβ)) *
        (N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ (m + 1) * N ^ j' *
          (N * N ^ (-1 + β)) * (N * N ^ (-1 + β))) * L ^ j' := by
    ring
  rw [hreg]
  have hNp := time_rates_force_good_leak_aux_Npow β hβ0 hβ mβ Mβ m j' hmj hm0 hM N hN
  have hΓa : Γ ^ (eD + 3 * mβ + 3 * jtop + 5) ≤
      G ^ (cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hG0.le]
    exact pow_le_pow_left₀ hΓ0 hΓG _
  have hGprod : (G ^ Cωm * G ^ Cωm * G ^ (Cbm * mβ)) * G ^
      (cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) =
      G ^ (Cωm + Cωm + Cbm * mβ + cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hG0, ← Real.rpow_add hG0, ← Real.rpow_add hG0]
  set K : ℝ := 12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
      Crp' * (2 ^ Mβ + 1) *
        (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * ((jtop : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) * Cωm * 2 *
          (4 * (2 ^ Mβ + 1)) ^ jtop *
        (2 + Cbm) ^ mβ
  have hK0 : 0 ≤ K := by positivity
  have hGG0 : 0 ≤ G ^ Cωm * G ^ Cωm * G ^ (Cbm * mβ) := by positivity
  have hNp0 : 0 ≤ N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ (m + 1) * N ^ j' * (N * N ^ (-1 + β)) *
      (N * N ^ (-1 + β)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hN0.le _) hq0)
        (pow_nonneg hN0.le _)) (pow_nonneg hN0.le _))
      (mul_nonneg hN0.le hNb0)) (mul_nonneg hN0.le hNb0)
  have hGc0 : 0 ≤ G ^ (cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) := Real.rpow_nonneg hG0.le _
  have s1 : K * Γ ^ (eD + 3 * mβ + 3 * jtop + 5) ≤
      K * G ^ (cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hΓa hK0
  have s2 := mul_le_mul_of_nonneg_right s1 hGG0
  have s3 := mul_le_mul s2 hNp hNp0 (mul_nonneg (mul_nonneg hK0 hGc0) hGG0)
  have s4 := mul_le_mul_of_nonneg_right s3 (pow_nonneg hL0 j')
  calc K * Γ ^ (eD + 3 * mβ + 3 * jtop + 5) * (G ^ Cωm * G ^ Cωm * G ^ (Cbm * mβ)) *
        (N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ (m + 1) * N ^ j' *
          (N * N ^ (-1 + β)) * (N * N ^ (-1 + β))) * L ^ j'
      ≤ K * G ^ (cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ)) *
        (G ^ Cωm * G ^ Cωm * G ^ (Cbm * mβ)) * N ^ (-3 : ℝ) * L ^ j' := s4
    _ = (16 * K * G ^ (Cωm + Cωm + Cbm * mβ + cg * ((eD + 3 * mβ + 3 * jtop + 5 : ℕ) : ℝ))) *
        (N ^ (-3 : ℝ) * L ^ j' / 16) := by
        rw [← hGprod]; ring
    _ ≤ N ^ (11 / 4 : ℝ) * (N ^ (-3 : ℝ) * L ^ j' / 16) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
        rw [show (-(1 / 4 : ℝ)) = 11 / 4 + (-3) by norm_num, Real.rpow_add hN0]; ring

end Layer
end BoussinesqBlowup
