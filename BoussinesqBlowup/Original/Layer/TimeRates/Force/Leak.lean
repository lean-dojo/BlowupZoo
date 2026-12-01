/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Leak.VelocityErrorRows

/-!
# Time rates of the leak terms

Bounds the time derivatives of the two leak terms of the good force of a piece. In the first the
velocity error of the piece carries the sum of the pieces so far, in the second the velocity error
of the older pieces carries the piece (`time_rates_force_good_leak`), through the pair rows
`time_rates_force_good_leak_aux_pair` and the brace rows `time_rates_force_good_leak_aux_bg`. The
time rows of the velocity error and of a single leak term are in
`BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows`.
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

/-- Final arithmetic for `time_rates_force_good_leak_aux_pair`: when `m + j' = m₀ ≤ 1/(8β)`,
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

/-- Final arithmetic for `time_rates_force_good_leak_aux_bg`: when `m + j' = m₀ ≤ 1/(8β)`,
`M + 1 ≥ 1/β²` and the gauge powers are absorbed by `N^(11/4)`, the velocity error bound of the
piece times the background bound `Tc ≤ 2Γ^(m₀+3)` and the time rate `X^j'` is at most
`L^j' N^(-1/4) / 32`. -/
private theorem time_rates_force_good_leak_aux_final_bg (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80)
    (mβ Mβ m j' eD : ℕ)
    (hmj : m + j' = mβ) (hm0 : (mβ : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (Mβ : ℝ) + 1)
    (N G cg Γ L ν ϑ V X LQ1 cq CD Cωm Cbm Tc : ℝ)
    (hN : 1 ≤ N) (hG : 1 ≤ G) (hΓ1 : 1 ≤ Γ) (hΓG : Γ ≤ G ^ cg) (hL : 1 ≤ L)
    (hν0 : 0 ≤ ν) (hν : ν ≤ N * Γ) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * N ^ (-1 + β)) (hV : V ≤ 12 * Γ)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 + Cbm * G ^ Cbm * Γ) * N * L) (hCbm : 0 ≤ Cbm)
    (hLQ1 : 1 ≤ LQ1) (hLQ : LQ1 ≤ 2 ^ Mβ + 1) (hcq0 : 0 ≤ cq) (hcq : cq ≤ (Mβ : ℝ) + 1)
    (hCD : 0 ≤ CD) (hCωm : 0 ≤ Cωm) (hTc0 : 0 ≤ Tc) (hTc : Tc ≤ 2 * Γ ^ (mβ + 3))
    (habs : 32 * (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm *
      2 * 2 * (2 + Cbm) ^ mβ) *
      G ^ (Cωm + Cbm * mβ + cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ)) ≤ N ^ (11 / 4 : ℝ)) :
    V * (2 ^ (m + j' + 1) * (CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) *
        Tc * X ^ j') ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 32 := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hjle : j' ≤ mβ := by omega
  have hGC : 1 ≤ G ^ Cbm := Real.one_le_rpow hG hCbm
  have hGω : 0 ≤ G ^ Cωm := Real.rpow_nonneg hG0.le _
  have hNb0 : 0 ≤ N ^ (-1 + β) := Real.rpow_nonneg hN0.le _
  have hq0 : 0 ≤ (N ^ (2 * β) / N) ^ (Mβ + 1) := by positivity
  have hpow2 : (2 : ℝ) ^ (m + j' + 1) ≤ 2 ^ (mβ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLQe : LQ1 ^ eD ≤ (2 ^ Mβ + 1) ^ eD := pow_le_pow_left₀ (by linarith) hLQ _
  have hXj : X ^ j' ≤ (2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j') :=
    time_rates_force_good_leak_aux_rate_pow hN hL hG0 hGC hΓ1 hX0 hX hCbm hjle
  have hA0 : 0 ≤ Cωm * G ^ Cωm * ϑ := by positivity
  have hA : Cωm * G ^ Cωm * ϑ ≤ Cωm * G ^ Cωm * (2 * N ^ (-1 + β)) :=
    mul_le_mul_of_nonneg_left hϑ (by positivity)
  have nA : 0 ≤ Cωm * G ^ Cωm * (2 * N ^ (-1 + β)) :=
    mul_nonneg (mul_nonneg hCωm hGω) (mul_nonneg zero_le_two hNb0)
  have nM1 : (0 : ℝ) ≤ (Mβ : ℝ) + 1 := by positivity
  have hcqA : cq * (Cωm * G ^ Cωm * ϑ) ≤ ((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))) :=
    mul_le_mul hcq hA hA0 nM1
  have hG0Q : ν * (cq * (Cωm * G ^ Cωm * ϑ)) ≤
      (N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β)))) :=
    mul_le_mul hν hcqA (mul_nonneg hcq0 hA0) (mul_nonneg hN0.le hΓ0)
  have nU : 0 ≤ CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _))
        (pow_nonneg (by linarith) _))
      (mul_nonneg hν0 (mul_nonneg hcq0 hA0))) (pow_nonneg hN0.le _)) hq0
  have nU' : 0 ≤ CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD *
      ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _))
        (pow_nonneg (by linarith) _))
      (mul_nonneg (mul_nonneg hN0.le hΓ0) (mul_nonneg nM1 nA))) (pow_nonneg hN0.le _)) hq0
  have gU : CD * Γ ^ eD * LQ1 ^ eD * (ν * (cq * (Cωm * G ^ Cωm * ϑ))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1) ≤
      CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD *
        ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm * (2 * N ^ (-1 + β))))) * N ^ m *
        (N ^ (2 * β) / N) ^ (Mβ + 1) := by
    have s1 : CD * Γ ^ eD * LQ1 ^ eD ≤ CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD :=
      mul_le_mul_of_nonneg_left hLQe (mul_nonneg hCD (pow_nonneg hΓ0 _))
    have s2 := mul_le_mul s1 hG0Q (mul_nonneg hν0 (mul_nonneg hcq0 hA0))
      (mul_nonneg (mul_nonneg hCD (pow_nonneg hΓ0 _)) (pow_nonneg (by linarith) _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 (pow_nonneg hN0.le _)) hq0
  have n2 : (0 : ℝ) ≤ 2 ^ (mβ + 1) := pow_nonneg zero_le_two _
  have nTc' : 0 ≤ 2 * Γ ^ (mβ + 3) := by positivity
  have g1 := mul_le_mul hpow2 gU nU n2
  have g2 := mul_le_mul g1 hTc hTc0 (mul_nonneg n2 nU')
  have g3 := mul_le_mul g2 hXj (pow_nonneg hX0 _) (mul_nonneg (mul_nonneg n2 nU') nTc')
  have hstep :=
    mul_le_mul hV g3 (mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) nU) hTc0) (pow_nonneg hX0 _))
    (mul_nonneg (by norm_num) hΓ0)
  refine hstep.trans ?_
  have hreg :
      12 * Γ *
      (2 ^ (mβ + 1) * (CD * Γ ^ eD * (2 ^ Mβ + 1) ^ eD *
        ((N * Γ) * (((Mβ : ℝ) + 1) * (Cωm * G ^ Cωm *
      (2 * N ^ (-1 + β))))) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1)) * (2 * Γ ^ (mβ + 3)) *
      ((2 + Cbm) ^ mβ * G ^ (Cbm * mβ) * Γ ^ mβ * (N ^ j' * L ^ j'))) =
      (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 * 2 * (2 + Cbm) ^ mβ) *
        Γ ^ (eD + 2 * mβ + 5) *
        (G ^ Cωm * G ^ (Cbm * mβ)) *
          (N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β))) * L ^ j' := by
    ring
  rw [hreg]
  have hNp := time_rates_force_good_leak_aux_Npow β hβ0 hβ mβ Mβ m j' hmj hm0 hM N hN
  have hextra : (1 : ℝ) ≤ N ^ (m + 1) * (N * N ^ (-1 + β)) := by
    have h1 : (1 : ℝ) ≤ N ^ (m + 1) := one_le_pow₀ hN
    have h2 : (1 : ℝ) ≤ N * N ^ (-1 + β) := by
      rw [show N * N ^ (-1 + β) =
          N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], ← Real.rpow_add hN0]
      exact Real.one_le_rpow hN (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hNp' : N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β)) ≤
      N ^ (-3 : ℝ) := by
    have h0 : 0 ≤ N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β)) := by
      positivity
    calc N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β))
        ≤ N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β)) *
          (N ^ (m + 1) * (N * N ^ (-1 + β))) :=
          le_mul_of_one_le_right h0 hextra
      _ = N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ (m + 1) * N ^ j' * (N * N ^ (-1 + β)) *
          (N * N ^ (-1 + β)) := by ring
      _ ≤ N ^ (-3 : ℝ) := hNp
  have hΓa : Γ ^ (eD + 2 * mβ + 5) ≤ G ^ (cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hG0.le]; exact pow_le_pow_left₀ hΓ0 hΓG _
  have hGprod : (G ^ Cωm * G ^ (Cbm * mβ)) * G ^ (cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ)) =
      G ^ (Cωm + Cbm * mβ + cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ)) := by cas
  set K : ℝ := 12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
      2 * (2 + Cbm) ^ mβ
  calc K * Γ ^ (eD + 2 * mβ + 5) * (G ^ Cωm * G ^ (Cbm * mβ)) *
        (N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' * (N * N ^ (-1 + β))) *
        L ^ j' ≤ K * G ^ (cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ)) * (G ^ Cωm * G ^ (Cbm * mβ)) * N ^
          (-3 : ℝ) * L ^ j' := by
        gcongr
    _ = (32 * K * G ^ (Cωm + Cbm * mβ + cg * ((eD + 2 * mβ + 5 : ℕ) : ℝ))) *
        (N ^ (-3 : ℝ) * L ^ j' / 32) := by
        grind
    _ ≤ N ^ (11 / 4 : ℝ) * (N ^ (-3 : ℝ) * L ^ j' / 32) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 32 := by
        rw [show (-(1 / 4 : ℝ)) = 11 / 4 + (-3) by norm_num, Real.rpow_add hN0]; ring

/-- The time rate `N^(1-2β) L + ρ`, with `ρ = (L + b σ) λ`, `b ≤ C L`, `0 ≤ σ ≤ Γ` and
`0 ≤ λ ≤ N`, is at most `(2 + C Γ) N L`; both leak time-row lemmas below use it. -/
private theorem time_rates_force_good_leak_aux_rate_le {N β L b σ Γ C lam ρ : ℝ} (hN1 : 1 ≤ N)
    (hβ0 : 0 < β) (hL0 : 0 ≤ L) (hC0 : 0 ≤ C) (hb : b ≤ C * L) (hσ0 : 0 ≤ σ) (hσΓ : σ ≤ Γ)
    (hlam0 : 0 ≤ lam) (hlamN : lam ≤ N) (hρ : ρ = (L + b * σ) * lam) :
    N ^ (1 - 2 * β) * L + ρ ≤ (2 + C * Γ) * N * L := by
  have h12 : N ^ (1 - 2 * β) ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 - 2 * β ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hΓ0 : 0 ≤ Γ := hσ0.trans hσΓ
  have hbs : b * σ ≤ (C * Γ) * L := by
    calc b * σ ≤ (C * L) * Γ := mul_le_mul hb hσΓ hσ0 (mul_nonneg hC0 hL0)
      _ = (C * Γ) * L := by ring
  have hρle : ρ ≤ (L + (C * Γ) * L) * N := by
    rw [hρ]
    exact mul_le_mul (add_le_add le_rfl hbs) hlamN hlam0
      (add_nonneg hL0 (mul_nonneg (mul_nonneg hC0 hΓ0) hL0))
  calc N ^ (1 - 2 * β) * L + ρ ≤ N * L + (L + (C * Γ) * L) * N :=
        add_le_add (mul_le_mul_of_nonneg_right h12 hL0) hρle
    _ = (2 + C * Γ) * N * L := by ring

/-- Time rows of a leak term for a pair of presentations. Above a threshold, under the gauge, stage
and amplitude hypotheses, potential theory and background time data of order `j` with rate
`L ≥ Nprev`, let `Q` and `T` each be either the piece `jp` itself or the sum of its first `c ≤ jp`
pieces. For `j' ≤ j` with `j' ≤ m₀` and every time of the stage, the `j'`-th time derivative of the
velocity error of `Q` advecting the realized temperature of `T` has `C^(m₀ - j')` norm, plus the
velocity norm of the same advection of the realized vorticity, at most `L^j' N^(-1/4) / 8`. -/
private theorem time_rates_force_good_leak_aux_pair (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M → ∀ (cq ct : ℕ) (Q T : Pres2),
        (cq = 1 ∧ Q = pieceFam Pr p R Nprev jp jp ∨ cq ≤ jp ∧
          Q = Def46.sumTo (pieceFam Pr p R Nprev jp) cq) →
        (ct = 1 ∧ T = pieceFam Pr p R Nprev jp jp ∨ ct ≤ jp ∧
          T = Def46.sumTo (pieceFam Pr p R Nprev jp) ct) →
          Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y)
                (Pres2.realTh R.X p.N T s) x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j') (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y)
                (Pres2.realOm R.X p.N T s) x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  by_cases hβ1 : β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ1⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨CD, hCD0, eD, ND, hDall⟩ :=
    time_rates_force_good_leak_aux_Drows β Cg (mβ + 2 * Mβ + 3) Mβ (mβ + 2)
  obtain ⟨Crp, hCrp1, hCrpm, Nrp, hrp⟩ := timeRows_realPacket β Cg
  obtain ⟨Cω, hCω0, Npc, hpcs⟩ := realPacket_pieces Pr β Cg (mβ + 2 * Mβ + 3)
  obtain ⟨Cb, hCb1, hCbm, Nb, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨N₁, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Cωm, hCωm⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 3), Cω i := ⟨_, rfl⟩
  have hCωm0 : 0 ≤ Cωm := by rw [hCωm]; exact Finset.sum_nonneg fun i _ ↦ hCω0 i
  have hCωle : ∀ i ≤ mβ + 2, Cω i ≤ Cωm := fun i hi ↦ by
    rw [hCωm]; exact Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (by omega))
  have hCb0 : 0 ≤ Cb mβ := le_trans zero_le_one (hCb1 _)
  have hCtop0 : 0 ≤ Crp (mβ + 2 + (mβ + 1)) := le_trans zero_le_one (hCrp1 _)
  obtain ⟨Nabs, habs⟩ :=
    polylog_absorb (16 * (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
      Crp (mβ + 2 + (mβ + 1)) * (2 ^ Mβ + 1) * (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) *
      Cωm * 2 * (4 * (2 ^ Mβ + 1)) ^ (mβ + 2) * (2 + Cb mβ) ^ mβ))
    (Cωm + Cωm + Cb mβ * mβ + max Cg 0 * ((eD + 3 * mβ + 3 * (mβ + 2) + 5 : ℕ) : ℝ))
      (11 / 4) (by norm_num)
  refine ⟨max (max (max ND Nrp) (max Npc Nb)) (max Nabs N₁), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA hP j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
      cq ct Q T hQ hT
  have hNa : max (max ND Nrp) (max Npc Nb) ≤ p.N := le_trans (le_max_left _ _) hpN
  have hND : ND ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hNrp : Nrp ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hNpc : Npc ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hNb : Nb ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hNabs : Nabs ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := by rw [← hm0]; exact hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := by rw [← hM]; exact hMle
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hmj : m + j' = mβ := by omega
  have hjt : j' + 1 ≤ mβ + 2 := by omega
  rw [← hm]
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓ0 : 0 ≤ p.gauge Cg := le_trans zero_le_one hΓ1
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hBg' : BgTimeData κ p B K j' L := bgTimeData_mono hBg hj'
  have hL1 : 1 ≤ L := le_trans K.P_one hBg.P_le
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hγ0 : 0 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar; exact (div_pos (by norm_num) hG.psi0_pos).le
  have hγΓ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := piece_jointSmooth_auxX R hS.wf
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN12 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_le; linarith)
  obtain ⟨-, -, hes1, _, hϑle⟩ := envScale_bounds p R hA t ht 1 le_rfl hN1'
  have hϑp0 : ∀ t', 0 ≤ max (envScale p R 1 t') 0 := fun t' ↦ le_max_right _ _
  have hϑple : max (envScale p R 1 t) 0 ≤ 2 * p.N ^ (-1 + p.β) :=
    max_le (by rw [hes1]; exact hϑle) (by positivity)
  obtain ⟨hσ0, hσΓ⟩ := time_rates_force_good_leak_aux_sigma p B K Nprev Cg hG
  obtain ⟨hν0, hνle⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hA00 : 0 ≤ Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0 :=
    mul_nonneg (mul_nonneg hCωm0 (Real.rpow_nonneg hlog0 _)) (hϑp0 t)
  have hP1 : 1 ≤ K.P := K.P_one
  obtain ⟨-, hampj⟩ := hamp p hpβ hNb R K Nprev hG hS hA j' L hBg'
  clear hamp
  obtain ⟨bbar, hbb⟩ : ∃ x : ℝ, x = Cb j' * Real.log p.N ^ Cb j' * L := ⟨_, rfl⟩
  have hCbj0 : 0 ≤ Cb j' := le_trans zero_le_one (hCb1 _)
  have hbbar0 : 0 ≤ bbar := by rw [hbb]; positivity
  have hbbar : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hampj a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb j' := hCbm _ _ ha
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb j' := Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb, pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCbj0) hL0) (pow_nonneg hL0 _)
  have hbbj : bbar ≤ Cb mβ * Real.log p.N ^ Cb mβ * L := by
    have h1 : Cb j' ≤ Cb mβ := hCbm _ _ (by omega)
    have h2 : Real.log p.N ^ Cb j' ≤ Real.log p.N ^ Cb mβ :=
      Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0) hL0
  obtain ⟨hlam1, hlamN, hPc⟩ := hpcs p hpβ hNpc R K Nprev hG hS hA j' L hBg' hNL bbar hbbar0 hbbar
  clear hpcs
  obtain ⟨hzQ, hLQ, hETQ, -, -, -, -, -⟩ := hPc jp hjp1 hjpM cq Q hQ
  obtain ⟨-, hLT, -, hsmT, hsuppT, haθT0, haωT0, hrowsT⟩ := hPc jp hjp1 hjpM ct T hT
  clear hPc
  have hcq : cq ≤ jp := by rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hct : ct ≤ jp := by rcases hT with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg hL0 (mul_nonneg hbbar0 hσ0)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg hLb0 hlam0
  have hX : p.N ^ (1 - 2 * p.β) * L + ρ ≤
      (2 + Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * p.N * L :=
    time_rates_force_good_leak_aux_rate_le hN1' p.β_pos hL0
      (mul_nonneg hCb0 (Real.rpow_nonneg hlog0 (Cb mβ))) hbbj hσ0 hσΓ hlam0 hlamN hρ
  have hX0 : 0 ≤ p.N ^ (1 - 2 * p.β) * L + ρ :=
    add_nonneg (mul_nonneg (le_trans zero_le_one hN12) hL0) hρ0
  have hGq0 : ∀ (i : ℕ) (t' : ℝ), 0 ≤
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
      max (envScale p R 1 t') 0 * lamPow p i)) := fun i t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCω0 i)
      (Real.rpow_nonneg hlog0 _)) (pow_nonneg hLb0 _)) (hϑp0 t')) (Real.rpow_nonneg hNpos.le _)))
  have hG00 : ∀ (t' : ℝ), 0 ≤
      B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)) := fun t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hCωm0 (Real.rpow_nonneg hlog0 _)) (hϑp0 t')))
  have hGqle : ∀ i ≤ j' + 1, ∀ t' ∈ Icc B.tIn B.τ,
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t') 0 * lamPow p i)) ≤
        B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)) *
          ρ ^ i := by
    intro i hi t' _
    rw [hρ, mul_assoc (B.nu κ p.N)]
    exact mul_le_mul_of_nonneg_left
        (time_rates_force_good_leak_aux_Adom p _ _ _ _ _ _ i (Nat.cast_nonneg _) (hCω0 i)
      (hCωle i (by omega)) hlog hLb0 (hϑp0 t')) hν0
  obtain ⟨hDs, hDr⟩ := hDall p hpβ hND hM R K Nprev hG hS hA hP j' L hBg' hjt Q
    (fun i t' ↦
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t') 0 *
      lamPow p i)))
    (fun t' ↦ B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0))) ρ
      hρ0 hG00 hGq0 hGqle
    (fun q s ↦ (hzQ q s).2) (fun l hl q ↦ (hETQ l hl q).2)
  clear hDall
  have hrpT := hrp p hpβ hNrp R K Nprev hG hS hA j' L hBg' (p.gauge Cg ^ 2)
      (Xt_le_gauge p R K hS hG) T (mβ + 2 * Mβ + 3)
    (p.N ^ (2 * p.β)) _ _ hlam1 hlamN haθT0 haωT0 hsmT hrowsT hsuppT
  clear hrp hrowsT
  obtain ⟨⟨hOmS, hThS⟩, hvanT⟩ := time_rates_force_good_leak_aux_real_smooth R.X hXs p.N T hsmT
  have hTz : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
      Pres2.realOm R.X p.N T s y = 0 :=
    fun s hs y hy ↦ (hvanT _ hsuppT s hs y fun h ↦ hy (Metric.ball_subset_closedBall h)).1
  have hℓ0 : 0 ≤ p.gammaStar * p.ell := by
    have : 0 ≤ p.ell := p.ell_pos.le
    exact mul_nonneg hγ0 this
  have hℓ1 : p.gammaStar * p.ell ≤ 1 :=
    (hphase p hpβ hN1 R K Nprev hG hS t ht).ℓ'_le.trans (min_le_left _ _)
  clear hphase
  have hLT1θ : (1 : ℝ) ≤ (T.th.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLT1ω : (1 : ℝ) ≤ (T.om.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLQ1 : (1 : ℝ) ≤ (Q.om.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2jp : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hM ▸ hjpM)
  have hLTθ : (T.th.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (T.th.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLT.1
    linarith
  have hLTω : (T.om.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (T.om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLT.2
    linarith
  have hLQle : (Q.om.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (Q.om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLQ.2
    linarith
  have hcq' : (cq : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : (cq : ℝ) ≤ Mβ := by exact_mod_cast (hcq.trans (hM ▸ hjpM))
    linarith
  have hct' : (ct : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : (ct : ℝ) ≤ Mβ := by exact_mod_cast (hct.trans (hM ▸ hjpM))
    linarith
  have hAθ : ∀ i' ≤ j', (ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
      max (envScale p R 1 t) 0 *
      lamPow p i') ≤ 1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0)) * ρ ^
        i' := fun i' hi' ↦ by
    rw [one_mul, hρ]
    exact time_rates_force_good_leak_aux_Adom p _ _ _ _ _ _ i' (Nat.cast_nonneg _) (hCω0 i')
        (hCωle i' (by omega)) hlog hLb0 (hϑp0 t)
  have hAω : ∀ i' ≤ j', B.nu κ p.N * 2 ^ jp *
      ((ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
      max (envScale p R 1 t) 0 * lamPow p i')) ≤ B.nu κ p.N * 2 ^ jp * ((ct :
        ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0)) *
      ρ ^ i' := fun i' hi' ↦ by
    rw [mul_assoc (B.nu κ p.N * 2 ^ jp)]
    have h := hAθ i' hi'
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hTgθ : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ Pres2.realTh R.X p.N T s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((Crp (mβ + 2 + (mβ + 1)) * ((T.th.L : ℝ) + 1) *
        (2 * ((T.th.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ (m + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) *
          (1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
        (4 * p.gauge Cg ^ 3 * ((T.th.L : ℝ) + 1)) ^ (mβ + 2)) * p.N ^ (m +
          1) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := by
    intro i hi
    refine ((hrpT i (by omega) (m + 1) (by omega) t ht).1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact time_rates_force_good_leak_aux_rp_bound Crp hCrp1 hCrpm
      (fun i' t' ↦ (ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
        max (envScale p R 1 t') 0 * lamPow p i'))
      (1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) ρ t i (m + 1)
        (mβ + 2) (mβ + 1) (by omega) (by omega)
      p.N _ _ p.gammaStar (p.gauge Cg) L (K.P ^ 2) hNpos hN12 hLT1θ hγ0 hγΓ hΓ1 hL1
        (pow_nonneg (le_trans zero_le_one hP1) _) hBg.P2_le hρ0
      (mul_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hA00)) (fun i' ↦ haθT0 i' t)
        (fun i' hi' ↦ hAθ i' (hi'.trans hi))
  have hTgω : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ Pres2.realOm R.X p.N T s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((Crp (mβ + 2 + (mβ + 1)) * ((T.om.L : ℝ) + 1) *
        (2 * ((T.om.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ (m + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) *
          (B.nu κ p.N * 2 ^ jp * ((ct : ℝ) *
            (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
        (4 * p.gauge Cg ^ 3 * ((T.om.L : ℝ) + 1)) ^ (mβ + 2)) * p.N ^ (m +
          1) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := by
    intro i hi
    refine ((hrpT i (by omega) (m + 1) (by omega) t ht).2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact time_rates_force_good_leak_aux_rp_bound Crp hCrp1 hCrpm
      (fun i' t' ↦ B.nu κ p.N * 2 ^ jp *
        ((ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
        max (envScale p R 1 t') 0 * lamPow p i')))
      (B.nu κ p.N * 2 ^ jp * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) ρ t
        i (m + 1) (mβ + 2) (mβ + 1)
      (by omega) (by omega) p.N _ _ p.gammaStar (p.gauge Cg) L (K.P ^ 2) hNpos hN12 hLT1ω
        hγ0 hγΓ hΓ1 hL1
      (pow_nonneg (le_trans zero_le_one hP1) _) hBg.P2_le hρ0
      (mul_nonneg (mul_nonneg hν0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        (mul_nonneg (Nat.cast_nonneg _) hA00)) (fun i' ↦ haωT0 i' t)
      (fun i' hi' ↦ hAω i' (hi'.trans hi))
  clear hrpT
  have hm2 : m + 2 * Mβ + 2 ≤ mβ + 2 * Mβ + 3 := by omega
  have hUrows : ∀ c : Fin 2, ∀ i ≤ j', Analysis.cnorm m (fun x ↦ iteratedDerivWithin i
      (fun s ↦ (Def46.uEx R p.N Q s x - Def46.uMf R p.N Q s x) c) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((CD * p.gauge Cg ^ eD * ((Q.om.L : ℝ) + 1) ^ eD *
        (B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
          p.N ^ m *
        (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) :=
    fun c i hi ↦ hDr i (by omega) m hm2 t ht c
  have hpos : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  have hV1 : (1 : ℝ) ≤ 12 * p.gauge Cg := by linarith only [hΓ1]
  have hVω : 4 * (p.gammaStar * p.ell + 1) ≤ 12 * p.gauge Cg := by linarith only [hℓ1, hΓ1]
  have hSlω0 : 0 ≤ B.nu κ p.N * 2 ^ jp := mul_nonneg hν0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hSlω : B.nu κ p.N * 2 ^ jp ≤ p.N * p.gauge Cg * 2 ^ Mβ :=
    mul_le_mul hνle h2jp (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by positivity)
  have hSlθ : (1 : ℝ) ≤ p.N * p.gauge Cg * 2 ^ Mβ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1' hΓ1)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hqM0 : 0 ≤ (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1) := pow_nonneg (div_nonneg hlam0 hNpos.le) _
  have hLQ0 : (0 : ℝ) ≤ (Q.om.L : ℝ) + 1 := le_trans zero_le_one hLQ1
  have hU0 : 0 ≤ CD * p.gauge Cg ^ eD * ((Q.om.L : ℝ) + 1) ^ eD *
      (B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) * p.N ^ m *
        (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hCD0 (pow_nonneg hΓ0 _)) (pow_nonneg hLQ0 _)) (hG00 t))
      (pow_nonneg hNpos.le _)) hqM0
  have hjt0 : (0 : ℝ) ≤ (((mβ + 2 : ℕ) : ℝ) + 1) := by positivity
  have hTθ0 :
      0 ≤ (Crp (mβ + 2 + (mβ + 1)) * ((T.th.L : ℝ) + 1) *
        (2 * ((T.th.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ (m + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) *
          (1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
        (4 * p.gauge Cg ^ 3 * ((T.th.L : ℝ) + 1)) ^ (mβ + 2)) * p.N ^ (m + 1) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCtop0 (le_trans zero_le_one hLT1θ))
      (pow_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one hLT1θ)) (pow_nonneg hΓ0 _)) _))
        hjt0)
      (mul_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hA00))) (pow_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΓ0 _))
      (le_trans zero_le_one hLT1θ)) _)) (pow_nonneg hNpos.le _)
  have hTω0 :
      0 ≤ (Crp (mβ + 2 + (mβ + 1)) * ((T.om.L : ℝ) + 1) *
        (2 * ((T.om.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ (m + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) *
          (B.nu κ p.N * 2 ^ jp * ((ct : ℝ) *
            (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
        (4 * p.gauge Cg ^ 3 * ((T.om.L : ℝ) + 1)) ^ (mβ + 2)) * p.N ^ (m + 1) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCtop0 (le_trans zero_le_one hLT1ω))
      (pow_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one hLT1ω)) (pow_nonneg hΓ0 _)) _))
        hjt0)
      (mul_nonneg (mul_nonneg hν0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        (mul_nonneg (Nat.cast_nonneg _) hA00)))
      (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΓ0 _))
        (le_trans zero_le_one hLT1ω)) _)) (pow_nonneg hNpos.le _)
  obtain ⟨hθ, hωv⟩ := time_rates_force_good_leak_aux_term hab (fun s y ↦
      Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y)
    (Pres2.realTh R.X p.N T) hDs hThS j' m _ _ _ hU0 hTθ0 hX0 t ht hUrows hTgθ
  obtain ⟨-, hωv'⟩ := time_rates_force_good_leak_aux_term hab (fun s y ↦
      Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y)
    (Pres2.realOm R.X p.N T) hDs hOmS j' m _ _ _ hU0 hTω0 hX0 t ht hUrows hTgω
  have hω := hωv' (p.gammaStar * p.ell) hℓ0 hTz
  clear hωv hωv' hUrows hTgθ hTgω hDr
  have hfinθ := time_rates_force_good_leak_aux_final p.β p.β_pos p.β_le mβ Mβ m j' eD (mβ + 2) hmj
      hm0le' hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) (max (envScale p R 1 t) 0) 1 1
      (p.N ^ (1 - 2 * p.β) * L + ρ) ((Q.om.L : ℝ) + 1)
    ((T.th.L : ℝ) + 1) cq ct CD (Crp (mβ + 2 + (mβ + 1))) Cωm (Cb mβ) hN1' hlog hΓ1 hΓG hL1 hν0 hνle
    (hϑp0 t) hϑple zero_le_one hSlθ hV1
    hX0 hX hCb0 hLQ1 hLQle hLT1θ hLTθ (Nat.cast_nonneg _) hcq' (Nat.cast_nonneg _) hct' hCD0 hCtop0
      hCωm0 (habs p.N hNabs)
  have hfinω := time_rates_force_good_leak_aux_final p.β p.β_pos p.β_le mβ Mβ m j' eD (mβ + 2) hmj
      hm0le' hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) (max (envScale p R 1 t) 0) (B.nu κ p.N * 2 ^ jp)
      (4 * (p.gammaStar * p.ell + 1))
    (p.N ^ (1 - 2 * p.β) * L + ρ) ((Q.om.L : ℝ) + 1)
    ((T.om.L : ℝ) + 1) cq ct CD (Crp (mβ + 2 + (mβ + 1))) Cωm (Cb mβ) hN1' hlog hΓ1 hΓG hL1 hν0 hνle
    (hϑp0 t) hϑple hSlω0 hSlω hVω
    hX0 hX hCb0 hLQ1 hLQle hLT1ω hLTω (Nat.cast_nonneg _) hcq' (Nat.cast_nonneg _) hct' hCD0 hCtop0
      hCωm0 (habs p.N hNabs)
  have h1 := hθ.trans (ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hfinθ))
  have h2 := hω.trans (ENNReal.ofReal_le_ofReal hfinω)
  calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
        ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hpos hpos]; congr 1; ring

/-- Time rows of the first half of the brace term. Above a threshold, under the hypotheses of Lemma
4.8 without the burn-in conditions and background time data of order `j` with rate `L ≥ Nprev`, for
`j' ≤ j` with `j' ≤ m₀`, each piece `1 ≤ jp ≤ M` and every time of the stage, the `j'`-th time
derivative of the velocity error of the piece advecting the background temperature has `C^(m₀ - j')`
norm, plus the velocity norm of the same advection of the background vorticity, at most
`L^j' N^(-1/4) / 16`. -/
private theorem time_rates_force_good_leak_aux_bg (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
                Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
              (B.Th s) x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
                    Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
                    (B.Om s) x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  by_cases hβ1 : β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ1⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨CD, hCD0, eD, ND, hDall⟩ :=
    time_rates_force_good_leak_aux_Drows β Cg (mβ + 2 * Mβ + 3) Mβ (mβ + 2)
  obtain ⟨Cω, hCω0, Npc, hpcs⟩ := realPacket_pieces Pr β Cg (mβ + 2 * Mβ + 3)
  obtain ⟨Cb, hCb1, hCbm, Nb, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨Cωm, hCωm⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 3), Cω i := ⟨_, rfl⟩
  have hCωm0 : 0 ≤ Cωm := by rw [hCωm]; exact Finset.sum_nonneg fun i _ ↦ hCω0 i
  have hCωle : ∀ i ≤ mβ + 2, Cω i ≤ Cωm := fun i hi ↦ by
    rw [hCωm]; exact Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (by omega))
  have hCb0 : 0 ≤ Cb mβ := le_trans zero_le_one (hCb1 _)
  obtain ⟨Nabs, habs⟩ :=
    polylog_absorb (32 * (12 * 2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD *
        ((Mβ : ℝ) + 1) * Cωm * 2 * 2 *
      (2 + Cb mβ) ^ mβ)) (Cωm + Cb mβ * mβ + max Cg 0 * ((eD + 2 * mβ + 5 : ℕ) :
        ℝ)) (11 / 4) (by norm_num)
  refine ⟨max (max ND Npc) (max Nb Nabs), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hGl hA hP j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
  have hND : ND ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hNpc : Npc ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hNb : Nb ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hNabs : Nabs ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := by rw [← hm0]; exact hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := by rw [← hM]; exact hMle
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hmj : m + j' = mβ := by omega
  have hjt : j' + 1 ≤ mβ + 2 := by omega
  have hkθ : m + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
  have hkω : m + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
  rw [← hm]
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓ0 : 0 ≤ p.gauge Cg := le_trans zero_le_one hΓ1
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hBg' : BgTimeData κ p B K j' L := bgTimeData_mono hBg hj'
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := le_trans zero_le_one hP1
  have hPΓ : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := le_trans hP1 hBg.P_le
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hlamN : p.N ^ (2 * p.β) ≤ p.N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1' (show 2 * p.β ≤ 1 by have := p.β_le; linarith)
    rwa [Real.rpow_one] at h
  have hN12 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_le; linarith)
  obtain ⟨-, -, hes1, _, hϑle⟩ := envScale_bounds p R hA t ht 1 le_rfl hN1'
  have hϑp0 : ∀ t', 0 ≤ max (envScale p R 1 t') 0 := fun t' ↦ le_max_right _ _
  have hϑple : max (envScale p R 1 t) 0 ≤ 2 * p.N ^ (-1 + p.β) :=
    max_le (by rw [hes1]; exact hϑle) (mul_nonneg zero_le_two (Real.rpow_nonneg hNpos.le _))
  obtain ⟨hσ0, hσΓ⟩ := time_rates_force_good_leak_aux_sigma p B K Nprev Cg hG
  obtain ⟨hν0, hνle⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  obtain ⟨-, hampj⟩ := hamp p hpβ hNb R K Nprev hG hS hA j' L hBg'
  clear hamp
  obtain ⟨bbar, hbb⟩ : ∃ x : ℝ, x = Cb j' * Real.log p.N ^ Cb j' * L := ⟨_, rfl⟩
  have hCbj0 : 0 ≤ Cb j' := le_trans zero_le_one (hCb1 _)
  have hbbar0 : 0 ≤ bbar := by rw [hbb]; positivity
  have hbbar : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hampj a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb j' := hCbm _ _ ha
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb j' := Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb, pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCbj0) hL0) (pow_nonneg hL0 _)
  have hbbj : bbar ≤ Cb mβ * Real.log p.N ^ Cb mβ * L := by
    have h1 : Cb j' ≤ Cb mβ := hCbm _ _ (by omega)
    have h2 : Real.log p.N ^ Cb j' ≤ Real.log p.N ^ Cb mβ :=
      Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0) hL0
  obtain ⟨_, -, hPc⟩ := hpcs p hpβ hNpc R K Nprev hG hS hA j' L hBg' hNL bbar hbbar0 hbbar
  clear hpcs
  obtain ⟨hzQ, hLQ, hETQ, -, -, -, -, -⟩ :=
    hPc jp hjp1 hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  clear hPc
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg hL0 (mul_nonneg hbbar0 hσ0)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg hLb0 hlam0
  have hX : p.N ^ (1 - 2 * p.β) * L + ρ ≤
      (2 + Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * p.N * L :=
    time_rates_force_good_leak_aux_rate_le hN1' p.β_pos hL0
      (mul_nonneg hCb0 (Real.rpow_nonneg hlog0 (Cb mβ))) hbbj hσ0 hσΓ hlam0 hlamN hρ
  have hLX : L ≤ p.N ^ (1 - 2 * p.β) * L + ρ := by
    have : L ≤ p.N ^ (1 - 2 * p.β) * L := le_mul_of_one_le_left hL0 hN12
    linarith only [this, hρ0]
  have hX0 : 0 ≤ p.N ^ (1 - 2 * p.β) * L + ρ := le_trans hL0 hLX
  have hLXi : ∀ i : ℕ, L ^ i ≤ (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i :=
    fun i ↦ pow_le_pow_left₀ hL0 hLX i
  have hGq0 : ∀ (i : ℕ) (t' : ℝ), 0 ≤
      B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
      max (envScale p R 1 t') 0 * lamPow p i)) := fun i t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCω0 i)
      (Real.rpow_nonneg hlog0 _)) (pow_nonneg hLb0 _)) (hϑp0 t')) (Real.rpow_nonneg hNpos.le _)))
  have hG00 : ∀ (t' : ℝ), 0 ≤
      B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)) :=
    fun t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hCωm0 (Real.rpow_nonneg hlog0 _)) (hϑp0 t')))
  have hGqle : ∀ i ≤ j' + 1, ∀ t' ∈ Icc B.tIn B.τ,
      B.nu κ p.N * (((1 : ℕ) : ℝ) *
        (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t') 0 * lamPow p i)) ≤
        B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)) *
          ρ ^ i := by
    intro i hi t' _
    rw [hρ, mul_assoc (B.nu κ p.N)]
    exact mul_le_mul_of_nonneg_left
        (time_rates_force_good_leak_aux_Adom p _ _ _ _ _ _ i (Nat.cast_nonneg _) (hCω0 i)
      (hCωle i (by omega)) hlog hLb0 (hϑp0 t')) hν0
  obtain ⟨hDs, hDr⟩ := hDall p hpβ hND hM R K Nprev hG hS hA hP j' L hBg' hjt
      (pieceFam Pr p R Nprev jp jp)
    (fun i t' ↦
      B.nu κ p.N * (((1 : ℕ) : ℝ) *
        (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t') 0 *
      lamPow p i)))
    (fun t' ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)))
      ρ hρ0 hG00 hGq0 hGqle
    (fun q s ↦ (hzQ q s).2) (fun l hl q ↦ (hETQ l hl q).2)
  clear hDall
  obtain ⟨hThS, hUS, hOmS, -⟩ := piece_jointSmooth_auxBg (B := B) hS.wf
  have hTgθ : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (m + 2) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := fun i hi ↦
    (hBg'.dtThG i hi t ht (m + 1) hkθ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLXi i) (pow_nonneg hP0 _)))
  have hTgω : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (2 * K.P ^ (m + 3) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := by
    intro i hi
    have hU0 : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y 0) := hUS 0
    have hU1 : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y 1) := hUS 1
    have hp0 := timeRows_recip_aux_pd (fun s y ↦ B.U s y 1) hU1 0
    have hp1 := timeRows_recip_aux_pd (fun s y ↦ B.U s y 0) hU0 1
    have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) = fun x ↦
        ∂[0] (fun y ↦ iteratedDerivWithin i (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t) x +
          (-1 : ℝ) * ∂[1] (fun y ↦ iteratedDerivWithin i
            (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x := by
      funext x
      have hcongr : iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t =
          iteratedDerivWithin i (fun s ↦
            pd 0 (fun y ↦ B.U s y 1) x + (-1 : ℝ) * pd 1 (fun y ↦ B.U s y 0) x) (Icc B.tIn B.τ) t :=
        iteratedDerivWithin_congr (fun s hs ↦ by rw [hS.wf.Om_eq s hs x]; unfold curl2; ring) ht
      have h0 : ContDiffWithinAt ℝ (i : ℕ) (fun s ↦ pd 0 (fun y ↦ B.U s y 1) x) (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hp0 x) t ht).of_le (by exact_mod_cast le_top)
      have h1 : ContDiffWithinAt ℝ (i : ℕ) (fun s ↦ pd 1 (fun y ↦ B.U s y 0) x) (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hp1 x) t ht).of_le (by exact_mod_cast le_top)
      rw [hcongr, iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab) h0
          (by exact h1.const_smul (-1 : ℝ)),
        iteratedDerivWithin_const_mul ht (uniqueDiffOn_Icc hab) (-1 : ℝ) h1,
        ← timeRows_recip_aux_comm hab 0 i _ hU1 t ht x,
          ← timeRows_recip_aux_comm hab 1 i _ hU0 t ht x]
      rfl
    rw [hfun, ← Analysis.cnormOn_univ]
    have hb0 : 0 ≤ K.P ^ (m + 3) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i :=
      mul_nonneg (pow_nonneg hP0 _) (pow_nonneg hX0 _)
    have hr1 : Analysis.cnormOn univ (m + 1)
        (∂[0] (fun y ↦ iteratedDerivWithin i (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t)) ≤
        ENNReal.ofReal (K.P ^ (m + 3) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := by
      refine (BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le (m + 1) _ 0).trans ?_
      rw [Analysis.cnormOn_univ]
      exact (hBg'.dtUG i hi t ht 1 (m + 2) hkω).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLXi i) (pow_nonneg hP0 _)))
    have hr2 : Analysis.cnormOn univ (m + 1) (fun x ↦ (-1 : ℝ) *
        ∂[1] (fun y ↦ iteratedDerivWithin i (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x) ≤
        ENNReal.ofReal (K.P ^ (m + 3) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) := by
      have h := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (S := univ) (-1 : ℝ)
        ((BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le (m + 1) _ 1).trans (by
          rw [Analysis.cnormOn_univ]
          exact (hBg'.dtUG i hi t ht 0 (m + 2) hkω).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLXi i) (pow_nonneg hP0 _)))))
      simpa using h
    have hs1 :
        ContDiffOn ℝ ∞ (∂[0] (fun y ↦
          iteratedDerivWithin i (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t)) univ :=
      (contDiff_top_iteratedPartialDeriv (timeRows_mul_fun_aux_xsmooth hab _ hU1 i t ht)
        [0]).contDiffOn
    have hs2 : ContDiffOn ℝ ∞ (fun x ↦ (-1 : ℝ) *
        ∂[1] (fun y ↦ iteratedDerivWithin i (fun s ↦ B.U s y 0) (Icc B.tIn B.τ) t) x) univ :=
      (contDiff_const.mul (contDiff_top_iteratedPartialDeriv
        (timeRows_mul_fun_aux_xsmooth hab _ hU0 i t ht) [1])).contDiffOn
    refine (BoussinesqBlowup.Evolution.cnormOn_add_le isOpen_univ hs1 hs2 hb0 hb0 hr1 hr2).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  have hOmz : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) K.P → B.Om s y = 0 :=
    fun s hs y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hGl.omSupp s hs h)
  have hLQ1 : (1 : ℝ) ≤ (((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLQ0 : (0 : ℝ) ≤ (((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1 :=
    le_trans zero_le_one hLQ1
  have h2jp : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hM ▸ hjpM)
  have hLQle : (((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLQ.2
    linarith only [this, h2jp]
  have hcq' : (((1 : ℕ) : ℝ)) ≤ (Mβ : ℝ) + 1 := by norm_num
  have hqM0 : 0 ≤ (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1) := pow_nonneg (div_nonneg hlam0 hNpos.le) _
  have hU0 : 0 ≤ CD * p.gauge Cg ^ eD * ((((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1) ^ eD *
      (B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
        p.N ^ m *
      (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hCD0 (pow_nonneg hΓ0 _)) (pow_nonneg hLQ0 _)) (hG00 t))
      (pow_nonneg hNpos.le _)) hqM0
  have hTθ0 : 0 ≤ K.P ^ (m + 2) := pow_nonneg hP0 _
  have hTω0 : 0 ≤ 2 * K.P ^ (m + 3) := mul_nonneg zero_le_two (pow_nonneg hP0 _)
  have hΓm : p.gauge Cg ^ (m + 3) ≤ p.gauge Cg ^ (mβ + 3) := pow_le_pow_right₀ hΓ1 (by omega)
  have hTθ : K.P ^ (m + 2) ≤ 2 * p.gauge Cg ^ (mβ + 3) := by
    have h1 : K.P ^ (m + 2) ≤ p.gauge Cg ^ (m + 2) := pow_le_pow_left₀ hP0 hPΓ _
    have h2 : p.gauge Cg ^ (m + 2) ≤ p.gauge Cg ^ (mβ + 3) := pow_le_pow_right₀ hΓ1 (by omega)
    have h3 : p.gauge Cg ^ (mβ + 3) ≤ 2 * p.gauge Cg ^ (mβ + 3) := by
      linarith only [pow_nonneg hΓ0 (mβ + 3)]
    exact h1.trans (h2.trans h3)
  have hTω : 2 * K.P ^ (m + 3) ≤ 2 * p.gauge Cg ^ (mβ + 3) :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hP0 hPΓ _).trans hΓm) zero_le_two
  have hV1 : (1 : ℝ) ≤ 12 * p.gauge Cg := by linarith only [hΓ1]
  have hVω : 4 * (K.P + 1) ≤ 12 * p.gauge Cg := by linarith only [hPΓ, hP1, hΓ1]
  have hm2 : m + 2 * Mβ + 2 ≤ mβ + 2 * Mβ + 3 := by omega
  have hUrows : ∀ c : Fin 2, ∀ i ≤ j', Analysis.cnorm m (fun x ↦ iteratedDerivWithin i
      (fun s ↦ (Def46.uEx R p.N (pieceFam Pr p R Nprev jp jp) s x -
        Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x) c)
        (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal
        ((CD * p.gauge Cg ^ eD * ((((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1) ^ eD *
        (B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t) 0))) *
          p.N ^ m *
        (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ i) :=
    fun c i hi ↦ hDr i (by omega) m hm2 t ht c
  obtain ⟨hθ, -⟩ := time_rates_force_good_leak_aux_term hab
    (fun s y ↦ Def46.uEx R p.N (pieceFam Pr p R Nprev jp jp) s y -
      Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s y)
    B.Th hDs hThS j' m _ _ _ hU0 hTθ0 hX0 t ht hUrows hTgθ
  obtain ⟨-, hωv⟩ := time_rates_force_good_leak_aux_term hab
    (fun s y ↦ Def46.uEx R p.N (pieceFam Pr p R Nprev jp jp) s y -
      Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s y)
    B.Om hDs hOmS j' m _ _ _ hU0 hTω0 hX0 t ht hUrows hTgω
  have hω := hωv K.P hP0 hOmz
  clear hωv hUrows hTgθ hTgω hDr
  have hfinθ := time_rates_force_good_leak_aux_final_bg p.β p.β_pos p.β_le mβ Mβ m j' eD hmj hm0le'
      hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) (max (envScale p R 1 t) 0) 1
      (p.N ^ (1 - 2 * p.β) * L + ρ)
    ((((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1) ((1 : ℕ) : ℝ) CD Cωm (Cb mβ)
      (K.P ^ (m + 2)) hN1' hlog hΓ1
    hΓG hL1 hν0 hνle (hϑp0 t) hϑple hV1 hX0 hX hCb0 hLQ1 hLQle (Nat.cast_nonneg _) hcq'
      hCD0 hCωm0 hTθ0 hTθ
    (habs p.N hNabs)
  have hfinω := time_rates_force_good_leak_aux_final_bg p.β p.β_pos p.β_le mβ Mβ m j' eD hmj hm0le'
      hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) (max (envScale p R 1 t) 0) (4 * (K.P + 1))
      (p.N ^ (1 - 2 * p.β) * L + ρ)
    ((((pieceFam Pr p R Nprev jp jp).om.L : ℕ) : ℝ) + 1) ((1 : ℕ) : ℝ) CD Cωm (Cb mβ)
      (2 * K.P ^ (m + 3)) hN1' hlog
    hΓ1 hΓG hL1 hν0 hνle (hϑp0 t) hϑple hVω hX0 hX hCb0 hLQ1 hLQle (Nat.cast_nonneg _) hcq'
      hCD0 hCωm0 hTω0 hTω
    (habs p.N hNabs)
  have hpos : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 32 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  have h1 := hθ.trans (ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hfinθ))
  have h2 := hω.trans (ENNReal.ofReal_le_ofReal hfinω)
  calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 32) +
        ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 32) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
        rw [← ENNReal.ofReal_add hpos hpos]; congr 1; ring

/-- Time rows of the leak terms. Above a threshold, under the hypotheses of Lemma 4.8 and background
time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each piece `1 ≤ jp ≤ M`
and every time of the stage, the `j'`-th time derivatives of the two leak terms are each at most
`L^j' N^(-1/4) / 8` in `C^(m₀ - j')` plus velocity norm. The velocity error of the piece advecting
the background, the first half of the brace term, is at most `L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_leak (Pr : Profiles) (β Cg : ℝ) :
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
              Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) ∧
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) ∧
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
                Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
              (B.Th s) x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
                    Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
                    (B.Om s) x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
  obtain ⟨N₁, hpair⟩ := time_rates_force_good_leak_aux_pair Pr β Cg
  obtain ⟨N₂, hbg⟩ := time_rates_force_good_leak_aux_bg Pr β Cg
  refine ⟨max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hGl hA hP _ _ j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
  have hN1 : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hN2 : N₂ ≤ p.N := le_trans (le_max_right _ _) hpN
  refine ⟨?_, ?_, hbg p hpβ hN2 R K Nprev hG hS hGl hA hP j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM⟩
  · exact hpair p hpβ hN1 R K Nprev hG hS hA hP j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM 1 jp _ _
        (Or.inl ⟨rfl, rfl⟩)
      (Or.inr ⟨le_rfl, rfl⟩)
  · exact hpair p hpβ hN1 R K Nprev hG hS hA hP j L hBg hNL j' hj' hj'm t ht jp hjp1
        hjpM (jp - 1) 1 _ _
      (Or.inr ⟨Nat.sub_le jp 1, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

end Layer
end BoussinesqBlowup
