/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds.Record
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelNA.OwnTaylor
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

/-!
# Derivative bounds along the wave vector, first part

Helpers for `nodeRelN_deriv_bound`: the Young letters, which fit the younger layer terms of size
`N^(-3)` into both the parked and the growing row shapes
(`nodeRelN_deriv_bound_s_cyl_7_aux_letterYoung1`,
`nodeRelN_deriv_bound_s_cyl_7_aux_letterYoungFin`), and the parked phase of `nodeRelN_deriv_bound`
(`nodeRelN_deriv_bound_s_cyl_7_aux_mainParked`): after `t_m` the time derivatives of
`⟨ξ_m, nodeRel m⟩` are at most `Kn SndN (Kn (L + bbar √(κc Aflat4) + Rnd))^j'`. The time rows of
the layer terms and the own and Taylor letters are in
`EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelNA.OwnTaylor`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- A younger layer term is at most a constant times `Ξ R^i N_l^(-3/2)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterYoung1 (j i : ℕ) (hi : i ≤ j + 1)
    (Ξ V L Ls R Nl βl Gl σl El ψl κ Kb Kc cu : ℝ)
    (hΞ : 0 ≤ Ξ) (hNl : 1 ≤ Nl) (hβl : 0 < βl) (hβl1 : βl ≤ 1 / 80)
    (hjβ : (j + 1 : ℝ) * βl ≤ 3 / 20)
    (hGl : 1 ≤ Gl) (hGlN : Gl ≤ Nl ^ (βl / 4)) (hσl : 0 ≤ σl) (hκ : 0 < κ) (hcu : 0 ≤ cu)
    (hσup : σl ≤ cu * Real.sqrt (κ * Gl) * Nl ^ (βl / 2)) (hEl : El ≤ Nl ^ (βl / 8)) (hψ1 : ψl ≤ 1)
    (hR1 : 1 ≤ R) (hL0 : 0 ≤ L) (hL : L ≤ Kb * R) (hKb : 1 ≤ Kb) (hKc : 1 ≤ Kc)
    (hLs0 : 0 ≤ Ls) (hLs : Ls ≤ Kc * ((El + ψl * σl) * Nl ^ (3 / 4 * βl)))
    (hV : V ≤ Kc ^ 2 * (1 + σl + El) * Nl ^ (-2 + 11 / 4 * βl) * Gl ^ 2) :
    Ξ * V * (L + Ls) ^ i ≤
      (2 * Kc ^ 2 * ((1 + cu) * (1 + κ)) * (Kb + Kc * ((1 + cu) * (1 + κ))) ^ (j + 1)) * Ξ * R ^ i *
        Nl ^ (-(3 / 2 : ℝ)) := by
  have hN0 : 0 < Nl := zero_lt_one.trans_le hNl
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hG0 : 0 ≤ Gl := zero_le_one.trans hGl
  have rp : ∀ a b : ℝ, Nl ^ a * Nl ^ b = Nl ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → Nl ^ a ≤ Nl ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hNl h
  have rpos : ∀ a : ℝ, 0 < Nl ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have r1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ Nl ^ a := fun a ha ↦ Real.one_le_rpow hNl ha
  set cc : ℝ := (1 + cu) * (1 + κ) with hcc
  have hcc1 : 1 ≤ cc := by
    rw [hcc]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hcc0 : 0 ≤ cc := zero_le_one.trans hcc1
  have hsqκG : Real.sqrt (κ * Gl) ≤ (1 + κ) * Gl := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : κ * Gl ≤ (1 + κ) * Gl := mul_le_mul_of_nonneg_right (by linarith) hG0
    have h3 : 1 ≤ (1 + κ) * Gl := one_le_mul_of_one_le_of_one_le (by linarith) hGl
    calc κ * Gl ≤ (1 + κ) * Gl := h1
      _ = (1 + κ) * Gl * 1 := (mul_one _).symm
      _ ≤ (1 + κ) * Gl * ((1 + κ) * Gl) := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h3)
      _ = _ := (sq _).symm
  have hσ' : σl ≤ cu * ((1 + κ) * Gl * Nl ^ (βl / 2)) := by
    calc σl ≤ cu * Real.sqrt (κ * Gl) * Nl ^ (βl / 2) := hσup
      _ = cu * (Real.sqrt (κ * Gl) * Nl ^ (βl / 2)) := by ring
      _ ≤ cu * ((1 + κ) * Gl * Nl ^ (βl / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqκG (rpos _).le) hcu
  have hbase1 : 1 ≤ (1 + κ) * Gl * Nl ^ (βl / 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hGl)
      (r1 _ (by positivity))
  have hRl : El + ψl * σl ≤ cc * Gl * Nl ^ (βl / 2) := by
    have h1 : ψl * σl ≤ σl := (mul_le_mul_of_nonneg_right hψ1 hσl).trans_eq (one_mul _)
    have h2 : El ≤ Nl ^ (βl / 2) := hEl.trans (rle _ _ (by linarith))
    have h3 : Nl ^ (βl / 2) + σl ≤ cc * Gl * Nl ^ (βl / 2) := by
      rw [hcc]
      have : Nl ^ (βl / 2) ≤ 1 * Gl * Nl ^ (βl / 2) := by
        rw [one_mul]; exact le_mul_of_one_le_left (rpos _).le hGl
      have h0 : 0 ≤ Gl * Nl ^ (βl / 2) := by positivity
      have hk : 0 ≤ κ * (Gl * Nl ^ (βl / 2)) := mul_nonneg hκ.le h0
      have e : (1 + cu) * (1 + κ) * Gl * Nl ^ (βl / 2) = 1 * Gl * Nl ^ (βl / 2) +
          κ * (Gl * Nl ^ (βl / 2)) + cu * ((1 + κ) * Gl * Nl ^ (βl / 2)) := by ring
      rw [e]; linarith
    linarith
  set D : ℝ := Gl * Nl ^ (βl / 2) * Nl ^ (3 / 4 * βl) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hGl (r1 _ (by positivity))) (r1 _ (by positivity))
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hrate : L + Ls ≤ (Kb + Kc * cc) * (R * D) := by
    have h1 : L ≤ Kb * (R * D) :=
      hL.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hR0 hD1) (zero_le_one.trans hKb))
    have h2 : Ls ≤ Kc * cc * (R * D) := by
      have : (El + ψl * σl) * Nl ^ (3 / 4 * βl) ≤ cc * D := by
        rw [hD]
        calc (El + ψl * σl) * Nl ^ (3 / 4 * βl) ≤ (cc * Gl * Nl ^ (βl / 2)) * Nl ^ (3 / 4 * βl) :=
              mul_le_mul_of_nonneg_right hRl (rpos _).le
          _ = cc * (Gl * Nl ^ (βl / 2) * Nl ^ (3 / 4 * βl)) := by ring
      have hA : Kc * ((El + ψl * σl) * Nl ^ (3 / 4 * βl)) ≤ Kc * (cc * D) :=
        mul_le_mul_of_nonneg_left this (zero_le_one.trans hKc)
      have hB : cc * D ≤ cc * (R * D) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD0 hR1) hcc0
      have hC : Kc * (cc * D) ≤ Kc * (cc * (R * D)) :=
        mul_le_mul_of_nonneg_left hB (zero_le_one.trans hKc)
      have e : Kc * cc * (R * D) = Kc * (cc * (R * D)) := by ring
      rw [e]; linarith
    have e : (Kb + Kc * cc) * (R * D) = Kb * (R * D) + Kc * cc * (R * D) := by ring
    rw [e]; linarith
  have hrate0 : 0 ≤ L + Ls := by positivity
  set c₅ : ℝ := Kb + Kc * cc with hc₅
  have hc₅1 : 1 ≤ c₅ := by rw [hc₅]; have := mul_nonneg (zero_le_one.trans hKc) hcc0; linarith
  have hpowR : (L + Ls) ^ i ≤ c₅ ^ (j + 1) * D ^ (j + 1) * R ^ i := by
    calc (L + Ls) ^ i ≤ (c₅ * (R * D)) ^ i := pow_le_pow_left₀ hrate0 hrate i
      _ = (c₅ * D) ^ i * R ^ i := by rw [show c₅ * (R * D) = (c₅ * D) * R by ring, mul_pow]
      _ ≤ (c₅ * D) ^ (j + 1) * R ^ i :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc₅1 hD1) hi) (pow_nonneg hR0 _)
      _ = _ := by rw [mul_pow]
  have hDle : D ≤ Nl ^ (3 / 2 * βl) := by
    rw [hD]
    calc Gl * Nl ^ (βl / 2) * Nl ^ (3 / 4 * βl) ≤
          Nl ^ (βl / 4) * Nl ^ (βl / 2) * Nl ^ (3 / 4 * βl) := by
          have := (rpos (βl / 2)).le; have := (rpos (3 / 4 * βl)).le; gcongr
      _ = Nl ^ (3 / 2 * βl) := by rw [rp, rp]; ring_nf
  have hDpow : D ^ (j + 1) ≤ Nl ^ (9 / 40 : ℝ) := by
    calc D ^ (j + 1) ≤ (Nl ^ (3 / 2 * βl)) ^ (j + 1) := pow_le_pow_left₀ hD0 hDle _
      _ = Nl ^ (3 / 2 * βl * (j + 1 : ℕ)) := (Real.rpow_mul_natCast hN0.le _ _).symm
      _ ≤ Nl ^ (9 / 40 : ℝ) := rle _ _ (by push_cast; linarith [hjβ])
  have h1σE : 1 + σl + El ≤ 2 * cc * Gl * Nl ^ (βl / 2) := by
    have h2 : El ≤ Nl ^ (βl / 2) := hEl.trans (rle _ _ (by linarith))
    have h3 : Nl ^ (βl / 2) ≤ cc * Gl * Nl ^ (βl / 2) := by
      calc Nl ^ (βl / 2) = 1 * 1 * Nl ^ (βl / 2) := by ring
        _ ≤ cc * Gl * Nl ^ (βl / 2) := by have := (rpos (βl / 2)).le; gcongr
    linarith
  have hVle : V ≤ Kc ^ 2 * (2 * cc) * Nl ^ (-2 + 4 * βl) := by
    have h1 : Kc ^ 2 * (1 + σl + El) * Nl ^ (-2 + 11 / 4 * βl) * Gl ^ 2 ≤
        Kc ^ 2 * (2 * cc * Gl * Nl ^ (βl / 2)) * Nl ^ (-2 + 11 / 4 * βl) * Gl ^ 2 := by
      have := (rpos (-2 + 11 / 4 * βl)).le; gcongr
    have h2 : Kc ^ 2 * (2 * cc * Gl * Nl ^ (βl / 2)) * Nl ^ (-2 + 11 / 4 * βl) * Gl ^ 2 =
        Kc ^ 2 * (2 * cc) * Gl ^ 3 * (Nl ^ (βl / 2) * Nl ^ (-2 + 11 / 4 * βl)) := by ring
    have h3 : Gl ^ 3 ≤ Nl ^ (3 / 4 * βl) := by
      calc Gl ^ 3 ≤ (Nl ^ (βl / 4)) ^ 3 := pow_le_pow_left₀ hG0 hGlN 3
        _ = Nl ^ (βl / 4 * (3 : ℕ)) := (Real.rpow_mul_natCast hN0.le _ _).symm
        _ = Nl ^ (3 / 4 * βl) := by norm_num; ring_nf
    have h4 : Kc ^ 2 * (2 * cc) * Gl ^ 3 * (Nl ^ (βl / 2) * Nl ^ (-2 + 11 / 4 * βl)) ≤
        Kc ^ 2 * (2 * cc) * Nl ^ (3 / 4 * βl) * (Nl ^ (βl / 2) * Nl ^ (-2 + 11 / 4 * βl)) := by
      have := (rpos (βl / 2)).le; have := (rpos (-2 + 11 / 4 * βl)).le; gcongr
    have h5 : Nl ^ (3 / 4 * βl) * (Nl ^ (βl / 2) * Nl ^ (-2 + 11 / 4 * βl)) =
        Nl ^ (-2 + 4 * βl) := by rw [rp, rp]; ring_nf
    calc V ≤ _ := hV
      _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h4
      _ = Kc ^ 2 * (2 * cc) * Nl ^ (-2 + 4 * βl) := by rw [mul_assoc (Kc ^ 2 * (2 * cc)), h5]
  have hNtot : Nl ^ (-2 + 4 * βl) * Nl ^ (9 / 40 : ℝ) ≤ Nl ^ (-(3 / 2 : ℝ)) := by
    rw [rp]; exact rle _ _ (by linarith [hβl1])
  calc Ξ * V * (L + Ls) ^ i ≤ Ξ * (Kc ^ 2 * (2 * cc) * Nl ^ (-2 + 4 * βl)) *
        (c₅ ^ (j + 1) * D ^ (j + 1) * R ^ i) := by
        have := (rpos (-2 + 4 * βl)).le; gcongr
    _ ≤ Ξ * (Kc ^ 2 * (2 * cc) * Nl ^ (-2 + 4 * βl)) *
        (c₅ ^ (j + 1) * Nl ^ (9 / 40 : ℝ) * R ^ i) := by
        have := (rpos (-2 + 4 * βl)).le; gcongr
    _ = (2 * Kc ^ 2 * cc * c₅ ^ (j + 1)) * Ξ * R ^ i *
        (Nl ^ (-2 + 4 * βl) * Nl ^ (9 / 40 : ℝ)) := by ring
    _ ≤ (2 * Kc ^ 2 * cc * c₅ ^ (j + 1)) * Ξ * R ^ i * Nl ^ (-(3 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [hc₅, hcc]

/-- The younger layer terms of size `N^(-3)` fit both the parked and the growing row shapes. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterYoungFin (i : ℕ) (N β G κ σ R Ξ rG CY : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ) (hκG : 1 ≤ κ * G)
    (hGN : G ^ 2 ≤ N ^ (β / 16)) (hβ1 : β ≤ 1 / 80)
    (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) (hR1 : 1 ≤ R) (hrG : 0 ≤ rG) (hCY : 0 ≤ CY)
    (hΞ : Ξ ≤ N * rG * G) :
    (CY * Ξ * R ^ i * (2 * N ^ (-(3 : ℝ))) ≤ (2 * CY * rG + 1) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) *
      ((2 * CY * rG + 1) * R) ^ (i + 1)) ∧
    (CY * Ξ * R ^ i * (2 * N ^ (-(3 : ℝ))) ≤ (2 * CY * rG + 1) * (N ^ (-1 + 23 / 16 * β) * G ^ 2) *
      ((2 * CY * rG + 1) * R) ^ (i + 1)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  set KY : ℝ := 2 * CY * rG + 1 with hKY
  have hKY1 : 1 ≤ KY := by nlinarith
  have hKY0 : 0 ≤ KY := zero_le_one.trans hKY1
  have hKYsq : KY ≤ KY ^ 2 := by nlinarith
  have hA : 2 * CY * rG ≤ KY ^ 2 := le_trans (by rw [hKY]; linarith) hKYsq
  have hG2N : G ^ 2 ≤ N := by
    calc G ^ 2 ≤ N ^ (β / 16) := hGN
      _ ≤ N ^ (1 : ℝ) := rle _ _ (by linarith)
      _ = N := Real.rpow_one N
  have hU : CY * Ξ * R ^ i * (2 * N ^ (-(3 : ℝ))) ≤
      (2 * CY * rG) * G * (N * N ^ (-(3 : ℝ))) * R ^ i := by
    have := (rpos (-(3 : ℝ))).le
    calc CY * Ξ * R ^ i * (2 * N ^ (-(3 : ℝ))) ≤
          CY * (N * rG * G) * R ^ i * (2 * N ^ (-(3 : ℝ))) := by gcongr
      _ = _ := by ring
  have hN13 : N * N ^ (-(3 : ℝ)) = N ^ (-(2 : ℝ)) := by cas
  rw [hN13] at hU
  constructor
  · refine hU.trans ?_
    have h1 : KY ^ 2 * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) * (R * R ^ i) ≤
        KY * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * (KY * R) ^ (i + 1) := by
      have hE : (KY * R) ^ (i + 1) = (KY ^ i * KY) * (R ^ i * R) := by
        rw [mul_pow, pow_succ, pow_succ]
      rw [hE]
      have : KY ^ 2 * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) * (R * R ^ i) =
          KY * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) * (KY * (R ^ i * R)) := by ring
      rw [this]
      have := (rpos (-1 + 11 / 16 * β)).le
      have : KY ≤ KY ^ i * KY := by
        calc KY = 1 * KY := (one_mul _).symm
          _ ≤ KY ^ i * KY := mul_le_mul_of_nonneg_right (one_le_pow₀ hKY1) hKY0
      gcongr
    refine le_trans ?_ h1
    have hGκ : G * N ^ (-(2 : ℝ)) ≤ κ * N ^ (-(1 : ℝ)) := by
      have h2 : G ≤ κ * N := by
        calc G = 1 * G := (one_mul _).symm
          _ ≤ (κ * G) * G := mul_le_mul_of_nonneg_right hκG hG0
          _ = κ * G ^ 2 := by ring
          _ ≤ κ * N := mul_le_mul_of_nonneg_left hG2N hκ.le
      calc G * N ^ (-(2 : ℝ)) ≤
            (κ * N) * N ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right h2 (rpos _).le
        _ = κ * (N ^ (1 : ℝ) * N ^ (-(2 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = κ * N ^ (-(1 : ℝ)) := by rw [rp]; norm_num
    have hN1 : N ^ (-(1 : ℝ)) ≤ N ^ β * N ^ (-1 + 11 / 16 * β) := by
      rw [rp]; exact rle _ _ (by linarith)
    have h3 : (2 * CY * rG) * G * N ^ (-(2 : ℝ)) ≤
        KY ^ 2 * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) := by
      calc (2 * CY * rG) * G * N ^ (-(2 : ℝ)) = (2 * CY * rG) * (G * N ^ (-(2 : ℝ))) := by ring
        _ ≤ KY ^ 2 * (κ * N ^ (-(1 : ℝ))) :=
          mul_le_mul hA hGκ (by have := (rpos (-(2 : ℝ))).le; positivity) (by positivity)
        _ ≤ KY ^ 2 * (κ * (N ^ β * N ^ (-1 + 11 / 16 * β))) := by gcongr
        _ ≤ KY ^ 2 * ((3.2 * κ) * (N ^ β * N ^ (-1 + 11 / 16 * β))) := by
            have : 0 ≤ N ^ β * N ^ (-1 + 11 / 16 * β) := by
              have := (rpos β).le; have := (rpos (-1 + 11/16*β)).le; positivity
            have : κ ≤ 3.2 * κ := by linarith
            gcongr
        _ = _ := by ring
    have h4 : R ^ i ≤ R * R ^ i := le_mul_of_one_le_left (pow_nonneg hR0 _) hR1
    have h5 : 0 ≤ KY ^ 2 * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) := by
      have := (rpos β).le; have := (rpos (-1 + 11/16*β)).le; positivity
    exact mul_le_mul h3 h4 (pow_nonneg hR0 _) h5
  · refine hU.trans ?_
    have h1 : KY ^ 2 * (N ^ (-1 + 23 / 16 * β) * G ^ 2) * (R * R ^ i) ≤
        KY * (N ^ (-1 + 23 / 16 * β) * G ^ 2) * (KY * R) ^ (i + 1) := by
      have hE : (KY * R) ^ (i + 1) = (KY ^ i * KY) * (R ^ i * R) := by
        rw [mul_pow, pow_succ, pow_succ]
      rw [hE]
      have : KY ^ 2 * (N ^ (-1 + 23 / 16 * β) * G ^ 2) * (R * R ^ i) =
          KY * (N ^ (-1 + 23 / 16 * β) * G ^ 2) * (KY * (R ^ i * R)) := by ring
      rw [this]
      have := (rpos (-1 + 23 / 16 * β)).le
      have : KY ≤ KY ^ i * KY := by
        calc KY = 1 * KY := (one_mul _).symm
          _ ≤ KY ^ i * KY := mul_le_mul_of_nonneg_right (one_le_pow₀ hKY1) hKY0
      gcongr
    refine le_trans ?_ h1
    have h3 : (2 * CY * rG) * G * N ^ (-(2 : ℝ)) ≤ KY ^ 2 * (N ^ (-1 + 23 / 16 * β) * G ^ 2) := by
      have hG2 : G ≤ G ^ 2 := by
        calc G = G * 1 := (mul_one _).symm
          _ ≤ G * G := mul_le_mul_of_nonneg_left hG hG0
          _ = G ^ 2 := (sq G).symm
      have hN2 : N ^ (-(2 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) := rle _ _ (by linarith)
      calc (2 * CY * rG) * G * N ^ (-(2 : ℝ)) ≤ KY ^ 2 * G ^ 2 * N ^ (-1 + 23 / 16 * β) := by
            have := (rpos (-(2 : ℝ))).le; gcongr
        _ = _ := by ring
    have h4 : R ^ i ≤ R * R ^ i := le_mul_of_one_le_left (pow_nonneg hR0 _) hR1
    have h5 : 0 ≤ KY ^ 2 * (N ^ (-1 + 23 / 16 * β) * G ^ 2) := by
      have := (rpos (-1 + 23/16*β)).le; positivity
    exact mul_le_mul h3 h4 (pow_nonneg hR0 _) h5

/-- `K S (K R)^n` increases with `K`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe (K K' S R : ℝ) (n : ℕ) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hS : 0 ≤ S) (hR : 0 ≤ R) :
    K * S * (K * R) ^ n ≤ K' * S * (K' * R) ^ n := by
  have hK' : 0 ≤ K' := hK.trans hKK
  gcongr

/-- If `e ≤ a` and `a ^ 2 ≤ b`, then `b ^ (-3/2) ≤ a ^ (-3)` and `b ^ (-3/2) ≤ a ^ (-3/2) / 2`. -/
private theorem rpow_neg_three_halves_le_of_sq_le {a b : ℝ} (ha : Real.exp 1 ≤ a)
    (hab : a ^ 2 ≤ b) :
    b ^ (-(3 / 2 : ℝ)) ≤ a ^ (-(3 : ℝ)) ∧ b ^ (-(3 / 2 : ℝ)) ≤ a ^ (-(3 / 2 : ℝ)) / 2 := by
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have h2a : 2 ≤ a := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) ha
  have h1 : b ^ (-(3 / 2 : ℝ)) ≤ a ^ (-(3 : ℝ)) := by
    calc b ^ (-(3 / 2 : ℝ)) ≤ (a ^ 2) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hab (by norm_num)
      _ = a ^ (-(3 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have h32 : a ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg ha0.le, one_div]
    exact inv_anti₀ (by norm_num)
      (h2a.trans (Real.self_le_rpow_of_one_le (by linarith) (by norm_num)))
  refine ⟨h1, h1.trans ?_⟩
  calc a ^ (-(3 : ℝ)) = a ^ (-(3 / 2 : ℝ)) * a ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add ha0]; norm_num
    _ ≤ a ^ (-(3 / 2 : ℝ)) * (1 / 2) := by gcongr
    _ = a ^ (-(3 / 2 : ℝ)) / 2 := by ring

set_option maxHeartbeats 1000000 in
-- 273443 heartbeats: 38 `omega`, 23 `linarith`, 20 `positivity`; 432-line proof, 217-line statement
/-- Parked phase of `nodeRelN_deriv_bound`: after `t_m` the time derivatives of `⟨ξ_m, nodeRel m⟩`
are at most `Kn SndN (Kn (L + bbar √(κc Aflat4) + Rnd))^j'`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_mainParked
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
  (hT : TowerSpecRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
  (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
  (hthrN :
    ∀ (m : ℕ),
      1 ≤ m →
        NthrNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
          (le_max_right (Cr (T.pl.P m).β) 0) χ₀ hχ ≤
          (T.pl.P m).N)
  (hthrD :
    ∀ (m : ℕ),
      1 ≤ m →
        NthrDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0) (max (Cg (T.pl.P m).β) 0)
            (le_max_right (Cr (T.pl.P m).β) 0) (le_max_right (Cg (T.pl.P m).β) 0) χ₀ hχ
            (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤
          (T.pl.P m).N)
  (hbox : ∀ (m : ℕ), 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
    min (1 / 8) (g.R₀ / 16))
  (Kb : ℝ) (hKbeq : Kb = 1)
  (hKb : 1 ≤ Kb) (hSF : StaircaseFacts T.pl) (Kn₀ : ℝ) (hKn₀ : 1 ≤ Kn₀)
  (hNR :
    ∀ (m : ℕ),
      1 ≤ m →
        ∀ (j' : ℕ),
          1 ≤ j' →
            j' ≤ j + 2 →
              j' ≤ m0β (T.pl.P m).β + 2 →
                ∀ t ∈ Ico 0 T.pl.Tstar,
                  T.pl.tIn m ≤ t →
                    (T.pl.t m ≤ t →
                        ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
                          Kn₀ * Snd Cg T (j + 1) m * (Kn₀ * Rnd Cg T (j + 1) m) ^ (j' - 1)) ∧
                      (t < T.pl.t m →
                        ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
                          Kn₀ * SndGrow Cg T (j + 1) m * (Kn₀ * RndGrow Cg T (j + 1) m) ^ (j' - 1)))
  (Kn₁ : ℝ)
  (hNRN :
    ∀ (m : ℕ),
      1 ≤ m →
        j ≤ (T.pl.P m).m0 →
          ∀ j' ≤ j + 1,
            j' ≤ m0β (T.pl.P m).β + 2 →
              ∀ t ∈ Ico 0 T.pl.Tstar,
                T.pl.tIn m ≤ t →
                  (T.pl.t m ≤ t →
                      |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
                          (Ici (T.pl.tIn m)) t| ≤
                        Kn₁ * SndN T m * (Kn₁ * Rnd Cg T j m) ^ j') ∧
                    (t < T.pl.t m →
                      |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
                          (Ici (T.pl.tIn m)) t| ≤
                        Kn₁ * SndNGrow Cg T m * (Kn₁ * RndGrow Cg T j m) ^ j'))
  (hcur : ∀ (l : ℕ), 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l)
                          (Kc : ℝ) (hKc : 1 ≤ Kc)
  (hsites :
    ∀ (m : ℕ),
      1 ≤ m →
        ∃ L Ls Ls' Lv Lv',
          Reg.rate T.pl Cg m ≤ L ∧
            0 ≤ Ls ∧
              0 ≤ Ls' ∧
                0 ≤ Lv ∧
                  0 ≤ Lv' ∧
                    L ≤ Kc * envU Cg T j m ∧
                      Ls ≤ Kc * (envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
                        Ls' ≤ Kc * RndGrow Cg T j m ∧
                          Lv ≤ Kc * LvPin Cg T m ∧
                            Lv' ≤ Kc * LvGrow Cg T m ∧
                            LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j m L Ls Ls' Lv Lv')
  (CS : ℝ) (hCS0 : 0 ≤ CS)
  (hS4' :
    ∀ (m : ℕ),
      1 ≤ m →
        Snd Cg T (j + 1) m ≤ CS *
                          (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) *
                            (T.pl.P m).gauge (Cg (T.pl.P m).β)) ∧
          SndGrow Cg T (j + 1) m ≤ CS *
                          (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)))
  (Ct : ℝ) (hCt0 : 0 ≤ Ct)
  (hTay :
    ∀ (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
      (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr),
      TowerSpecRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T →
        ThresholdsR NStar Cr Cg K hK χ₀ hχ b T →
          ∀ (m : ℕ),
            1 ≤ m →
              j ≤ (T.pl.P m).m0 →
                ∀ τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar,
                  ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')),
                    T.IsKinOnRing m τ' R →
                      ∀ (K₄ : S4Const),
                        Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
                          ∀ (L : ℝ),
                            Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ (j + 1) L →
                              ∀ (a' b' : ℝ),
                                a' < b' →
                                  T.pl.tIn m ≤ a' →
                                    b' ≤ τ' →
                                      ∀ (Sz Rt : ℝ),
                                        0 ≤ Sz →
                                          0 ≤ Rt →
                                            (∀ (j' : ℕ),
                                                1 ≤ j' →
                                                  j' ≤ j + 1 →
                                                    ∀ u ∈ Icc a' b',
                                                      ‖iteratedDerivWithin j' (T.nodeRel m)
                                                        (Ici (T.pl.tIn m)) u‖ ≤
                                                        Sz * Rt ^ (j' - 1)) →
                                              T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
                                                  min (1 / 8) (g.R₀ / 16) →
                                                FunTimeRows (Icc a' b')
                                                  (fun s ↦
                                                    inner ℝ (T.pl.xi m s)
                                                      ((T.nbg m τ').U s (-T.nodeRel m s) -
                                                        (T.nbg m τ').U s 0 -
                                                        (fderiv ℝ ((T.nbg m τ').U s) 0)
                                                          (-T.nodeRel m s)))
                                                  (j + 1) fun i ↦
                                                  (Ct * ∑ q ∈ Finset.range (j + 2),
                                                    (40 * K₄.P ^ 3) ^ (q + 1)) *
                                                        (T.pl.N m * rowG 18 (j + 1) *
                                                          (T.pl.P m).gauge (Cr (T.pl.P m).β)) *
                                                      (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
                                                        T.gaugeL Cg m) ^ 2 *
                                                    (L +
                                                        (1 + L + Rt +
                                                          Sz /
                                                            (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
                                                              T.gaugeL Cg m))) ^
                                                      i)
  (Cw : ℝ) (hCw0 : 0 ≤ Cw)
  (hcwt :
    ∀ (T : Tower.TowerData g κc Pr) (m : ℕ) {a b : ℝ},
      a < b → FunTimeRows (Icc a b) (fun s ↦ T.cwt m s) (j + 1) fun i ↦
                          Cw * |4 * T.pl.varpiS (m - 1)| ^ i)
  (Cϖ : ℝ) (hCϖ0 : 0 ≤ Cϖ) (C0 : ℝ)
  (hC00 : 0 ≤ C0) (Kσ : ℝ)
  (hKσ :
    ∀ (m : ℕ),
      1 ≤ m →
        10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
                          T.pl.sigmaFlat m ≤ Kσ * √(T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2))
  (hϖall : ∀ (m : ℕ), 1 ≤ m → T.pl.varpiS (m - 1) ≤ (Cϖ + C0) * Rnd Cg T (j + 1) m) (cu : ℝ)
                          (hcu : cu = Kσ / √κc)
  (KOp CT CY KYf : ℝ) (hcu0 : 0 ≤ cu) (hrG0 : 0 ≤ rowG 18 (j + 1))
  (hKOp0 : 0 ≤ KOp) (hCT0' : 0 ≤ CT) (hCY0 : 0 ≤ CY) (hKYf0 : 0 ≤ KYf) (Kn : ℝ)
  (hKn1 : 1 ≤ Kn) (hKn_ge1 : Kn₁ ≤ Kn)
  (hKOp_le : KOp ≤ Kn / 3) (hCT_le : CT ≤ Kn / 3) (hKYf_le : KYf ≤ Kn / 3) (hKn3 : Kn / 3 ≤ Kn)
  (hKOpF :
    Fact
      (KOp =
        20 *
          (Cw * (4 * (Cϖ + C0) + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + Kn₀ * CS)) ^
                          (5 * j + 21) * (1 + Kn₀) +
              Cw * (4 * (Cϖ + C0) + Kb + Kn₀ + 1) ^ (j + 1) +
            1)))
  (hCTF :
    Fact
      (CT =
        Ct * (↑j + 2) * 40 ^ (j + 2) * rowG 18 (j + 1) * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
            ((1 + cu) * (1 + κc)) ^ (j + 1) +
          1))
  (hCYF : Fact (CY = 2 * Kc ^ 2 * ((1 + cu) * (1 + κc)) *
                          (Kb + Kc * ((1 + cu) * (1 + κc))) ^ (j + 1)))
  (hKYfF : Fact (KYf = 2 * CY * rowG 18 (j + 1) + 1)) (m : ℕ) (hm : 1 ≤ m)
                          (hcap : j ≤ (T.pl.P m).m0) (L : ℝ)
  (hlic :
    Reg.rate T.pl Cg m ≤ L ∧
      ∀ (k₁ : ℕ),
        m ≤ k₁ →
          ∀ t' ∈ T.pl.I k₁,
            ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : S4Const),
              T.IsKinOnRing m t' R →
                Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
                  Layer.AmpBound (T.pl.P m) R →
                    Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
                      T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m)
                          (T.nbg m t') K₄ (j + 1) L)
  (bbar bbarg : ℝ) (hb0 : 0 ≤ bbar)
  (hampR :
    ∀ (k₁ : ℕ),
      m ≤ k₁ →
        ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : S4Const),
            T.IsKinOnRing m t' R →
              Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
                Layer.AmpBound (T.pl.P m) R →
                  Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
                    T.pl.N (m - 1) ≤ K₄.P →
                      ∀ a ≤ j + 1,
                        ∀ s ∈ Icc (T.pl.t m) t',
                          ‖iteratedDerivWithin a (fun s ↦ ampGen (R.a s) (R.b s))
                            (Icc (T.pl.t m) t') s‖ ≤ bbar * L ^ a)
  (hampG :
    ∀ (k₁ : ℕ),
      m ≤ k₁ →
        ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : S4Const),
            T.IsKinOnRing m t' R →
              Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
                Layer.AmpBound (T.pl.P m) R →
                  Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
                    T.pl.N (m - 1) ≤ K₄.P →
                      ∀ a ≤ j + 1,
                        ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
                          ‖iteratedDerivWithin a (fun s ↦ ampGen (R.a s) (R.b s))
                                (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤
                            bbarg * L ^ a)
  (j' : ℕ) (hj' : j' ≤ j + 2) (hj'cap : j' ≤ m0β (T.pl.P m).β + 2) (t : ℝ)
                          (ht : t ∈ Ico 0 T.pl.Tstar)
  (htIn : T.pl.tIn m ≤ t) (htIn0 : 0 ≤ T.pl.tIn m) (k : ℕ) (hk1 : T.pl.t k ≤ t)
                          (hk2 : t < T.pl.t (k + 1))
  (hkm : m - 1 ≤ k) (hpark : T.pl.t m ≤ t) :
  |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m)) t| ≤
    Kn * SndN T m * (Kn * (L + bbar * √(κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m)) ^ j' := by
  have hKc0 : 0 ≤ Kc := zero_le_one.trans hKc
  have hNpos : ∀ l, 0 < T.pl.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl
  have hkm' : m ≤ k := Nat.lt_succ_iff.mp (hSF.t_strictMono.lt_iff_lt.mp (hpark.trans_lt hk2))
  rcases Nat.eq_zero_or_pos j' with rfl | hj1
  · have h0 := ((hNRN m hm (by omega) 0 (Nat.zero_le _) hj'cap t ht htIn).1 hpark)
    simp only [pow_zero, mul_one] at h0 ⊢
    refine h0.trans (mul_le_mul_of_nonneg_right hKn_ge1 ?_)
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hNpos m).le _)
  · set τ' : ℝ := T.pl.t (k + 1)
    have hτ'I : τ' ∈ T.pl.I (k + 1) := ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
    have hτ'T : τ' < T.pl.Tstar := hSF.t_lt _
    have htIn_lt : T.pl.tIn m < τ' := lt_of_le_of_lt htIn hk2
    obtain ⟨R, hKin, hAmp, K₃, hRH3, hGl3, -⟩ :=
      (hT.older (k + 1) (by omega) τ' hτ'I m hm (by omega)).2.2.1
    obtain ⟨K₄, hK₄P, -, -, -, hRH, hGl, hNP⟩ :=
      timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₃ (T.pl.N (m - 1))
        (Cr (T.pl.P m).β) hRH3 hGl3
    have hBg1 : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ (j + 1) L :=
      hlic.2 (k + 1) (by omega) τ' hτ'I R K₄ hKin hRH hAmp hGl hNP
    have hBg0 : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ j L :=
      Layer.bgTimeDataRing_mono hBg1 (Nat.le_succ _)
    have hNL : T.pl.N (m - 1) ≤ L := hNP.trans hBg1.planar.P_le
    have hL0 : 0 ≤ L := (hNpos _).le.trans hNL
    have hLb0 : 0 ≤ L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) := by positivity
    have hk1' : 1 ≤ k := hm.trans hkm'
    have hpN : T.pl.N m = (T.pl.P m).N := ite_eq_right (by omega)
    have hβ := (T.pl.P m).β_pos
    set manOn : ℝ := T.pl.manStart (k + 1) + (8 / 5) / T.pl.varpiS k with hmanOn
    set b' : ℝ := if T.pl.t k < t then (t + τ') / 2 else (t + min τ' manOn) / 2 with hb'
    have hmin : ¬ T.pl.t k < t → t < min τ' manOn := fun h ↦ by
      have h1 : T.pl.t k < T.pl.manStart (k + 1) :=
        ((hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl).1
      have : 0 < (8 / 5) / T.pl.varpiS k := div_pos (by norm_num) (hcur k).2.1
      refine lt_min hk2 ?_
      rw [le_antisymm (not_lt.mp h) hk1]; linarith
    obtain ⟨htb', hb'τ⟩ : t < b' ∧ b' < τ' := by
      rw [hb']; split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith [hmin h, min_le_left τ' manOn]
    have hb'on : ¬ T.pl.t k < t → b' < manOn := fun h ↦ by
      rw [hb', ite_eq_right h]; linarith [hmin h, min_le_right τ' manOn]
    have hb'T : b' < T.pl.Tstar := hb'τ.trans hτ'T
    have hdI : ∀ j'', 1 ≤ j'' → j'' ≤ j + 1 → ∀ u ∈ Icc t τ',
        ‖iteratedDerivWithin j'' (T.nodeRel m) (Ici (T.pl.tIn m)) u‖ ≤
          (Kn₀ * Snd Cg T (j + 1) m) * (Kn₀ * Rnd Cg T (j + 1) m) ^ (j'' - 1) :=
      fun j'' h1 h2 u hu ↦
        (hNR m hm j'' h1 (by omega) (by change j'' ≤ (T.pl.P m).m0 + 2; omega) u
          ⟨(htIn0.trans htIn).trans hu.1, lt_of_le_of_lt hu.2 hτ'T⟩ (htIn.trans hu.1)).1
          (hpark.trans hu.1)
    have hN1 : 1 ≤ T.pl.N m := by
      rw [hpN]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
    have hG1 : 1 ≤ T.gaugeL Cg m := by
      change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold Layer.LayerParams.gauge
      refine Real.one_le_rpow ?_ (hΘ.cg _ hβ).le
      exact hRH.gauge.one_le_log_N
    have henvU0 : 0 ≤ envU Cg T (j + 1) m := by
      unfold envU
      have hK : 0 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hN1) _))
          (pow_nonneg (hNpos _).le 3)
    have hσ0 : 0 ≤ T.pl.sigmaFlat m := (hcur m).2.2.le
    have hRndnn : 0 ≤ Rnd Cg T (j + 1) m :=
      zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm)
    have hK0 : 0 ≤ Kn₀ := zero_le_one.trans hKn₀
    have hSnd0 : 0 ≤ Kn₀ * Snd Cg T (j + 1) m := by unfold Snd; positivity
    have hRnd0 : 0 ≤ Kn₀ * Rnd Cg T (j + 1) m := mul_nonneg hK0 hRndnn
    have hTayW := hTay NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm hcap τ' ⟨htIn_lt, hτ'T⟩ R hKin K₄ hRH L
        hBg1 t b' htb' htIn hb'τ.le (Kn₀ * Snd Cg T (j + 1) m) (Kn₀ * Rnd Cg T (j + 1) m) hSnd0
        hRnd0 (fun j'' h1 h2 u hu ↦ hdI j'' h1 h2 u ⟨hu.1, hu.2.trans hb'τ.le⟩) (hbox m hm)
    set ρ : ℝ := T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m with hρ
    set δ₁ : ℝ := ρ + Kn₀ * Snd Cg T (j + 1) m with hδ₁
    set Cδ : ℝ := 1 + Kn₀ * CS with hCδ
    set Lg : ℝ := Kb * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m) +
        Kn₀ * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m) + 1 with hLg
    have hLg1 : 1 ≤ Lg := by rw [hLg]; exact le_add_of_nonneg_left (by positivity)
    have hσeq : (T.nbg m τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) :=
      (nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' ⟨htIn_lt, hτ'T⟩).2.1
    have hLLg : L + bbar * (T.nbg m τ').sigma κc ≤ Lg := by
      rw [hσeq, hLg, hKbeq]
      linarith only [mul_nonneg hK0 (add_nonneg hLb0 hRndnn), hRndnn]
    have hρ0 : 0 ≤ ρ :=
      (norm_nonneg _).trans (nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htIn, ht.2⟩)
    have hCδ1 : 1 ≤ Cδ := by rw [hCδ]; exact le_add_of_nonneg_right (mul_nonneg hK0 hCS0)
    have hδ1C : δ₁ ≤ Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (max (Cg (T.pl.P m).β) 0)) := by
      rw [max_eq_left (hΘ.cg _ hβ).le, ← hpN]
      have h1 : ρ ≤ T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
          (zero_le_one.trans hG1)
      have h3 := mul_le_mul_of_nonneg_left (hS4' m hm).1 hK0
      rw [hδ₁, hCδ]; linarith only [h1, h3]
    have hρδ : ρ ≤ δ₁ := by rw [hδ₁]; linarith
    have hnode : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) :=
      (hΘ.node m).sub (hΘ.xc.mono fun s hs ↦ ⟨htIn0.trans hs.1, hs.2⟩)
    have hdrowsO := nodeRelN_deriv_bound_s_cyl_7_aux_dBddV T m hk2 htIn hτ'T hnode (j + 1)
        (Kn₀ * Snd Cg T (j + 1) m) (Kn₀ * Rnd Cg T (j + 1) m) ρ δ₁ Lg hRnd0 hLg1
        (by rw [hLg]; linarith only [mul_nonneg (zero_le_one.trans hKb) (add_nonneg hLb0 hRndnn),
              mul_nonneg hK0 hLb0]) hρδ
        (by rw [hδ₁]; exact (le_add_of_nonneg_left hρ0).trans
             (le_mul_of_one_le_right (add_nonneg hρ0 hSnd0) hLg1)) hdI
        (fun u hu ↦ nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm u ⟨htIn.trans hu.1,
          lt_of_le_of_lt hu.2 hτ'T⟩)
    have hampO : ∀ a ≤ j, ∀ s ∈ Icc t τ',
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t τ') s‖ ≤
        bbar * L ^ a := by
      have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hpN]; exact hT.thresholds m hm
      obtain ⟨_, _, -, -, hkin⟩ := Layer.nthrRatesRing_kin g K hK Pr (T.pl.P m).β
        (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
      have hsm := (hkin (T.pl.P m) rfl ((hΘ.rateR _ hβ).trans hthr) R K₄ (T.pl.N (m - 1)) hRH hAmp
        j L hBg0).2.1
      intro a ha s hs
      have hsm1 : ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) τ') :=
        hsm.mono (Icc_subset_Icc (hSF.t_strictMono.monotone (Nat.sub_le m 1)) le_rfl)
      rw [(Layer.funTimeRows_restrict hk2 hpark le_rfl _ hsm1).2.1 a s hs]
      exact hampR (k + 1) (by omega) τ' hτ'I R K₄ hKin hRH hAmp hGl hNP a (by omega) s
        ⟨hpark.trans hs.1, hs.2⟩
    have hOwn := nodeRelN_deriv_bound_s_cyl_7_aux_ownT NStar Cr Cg K hK χ₀ hχ η T hT hΘ j m hm hcap
        (hthrN m hm) (hthrD m hm) τ' ⟨htIn_lt, hτ'T⟩ (k + 2) (by omega) (by omega)
        (hSF.t_strictMono.monotone (by omega)) R hKin K₄ hRH hAmp L hBg0 hNL (hNpos _) t bbar
        (((hT.state k hk1').1.ramp_end m hm hkm').trans hpark) hk2 hb0 hampO Lg hLg1 hLLg δ₁ Cδ hCδ1
        hδ1C hρδ (hbox m hm) hdrowsO Cw _ hCw0 (abs_nonneg _) (hcwt T m hk2)
    have hOwnW := (Layer.funTimeRows_restrict htb' le_rfl hb'τ.le _ hOwn.1).2.2 _ _ hOwn
    have hξ := nodeRelN_deriv_bound_s_cyl_7_aux_xiRows Cr T m hm τ' R hKin K₄ hRH j L hBg0 htIn_lt
    have hξW := (Layer.funTimeRows_restrict htb' htIn hb'τ.le _ hξ.1).2.2 _ _ hξ
    set Ξ : ℝ := T.pl.N m * Layer.rowG 18 (j + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) with hΞ
    have hΞ0 : 0 ≤ Ξ := by
      have := K₄.P_one.trans hRH.gauge.P
      positivity
    choose! Lf Lsf Lsf' Lvf Lvf' hYall using hsites
    have hcapl : ∀ l, m ≤ l → j ≤ (T.pl.P l).m0 := fun l hml ↦ by
      obtain ⟨-, -, _, hh⟩ := (hT.state l (by omega)).1.beta_dyadic m l hm hml le_rfl
      refine hcap.trans (junkRatio_eventually_aux_m0_mono (T.pl.P l).β_pos ?_)
      rw [hh]; exact le_mul_of_one_le_left (T.pl.P l).β_pos.le (one_le_pow₀ (by norm_num))
    have hY : ∀ l ∈ Finset.Ioc m (k + 1), Layer.FunTimeRows (Icc t b')
        (fun s ↦ T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0)) (j + 1)
        (fun i ↦ Ξ * max (Lvf l) (Lsf' l * Lvf' l) * (L + max (Lsf l) (Lsf' l)) ^ i) := by
      intro l hl
      obtain ⟨hml, hlk⟩ := Finset.mem_Ioc.mp hl
      obtain ⟨-, hLs0, hLs'0, hLv0, hLv'0, -, -, -, -, -, hrec⟩ := hYall l (by omega)
      by_cases hgen : T.pl.tIn l < t
      · have hwin : Icc t b' ⊆ Ioo (T.pl.tIn l) T.pl.Tstar := fun s hs ↦
            ⟨hgen.trans_le hs.1, lt_of_le_of_lt hs.2 hb'T⟩
        exact nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr
          (nodeRelN_deriv_bound_s_cyl_7_aux_youngRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ j l
            (by omega) _ _ _ _ _ hrec (hcapl l hml.le) hLs0 hLs'0 hLv0 hLv'0 htb' hwin m Ξ L hΞ0
            hL0 hξW) fun s _ ↦ by simp only [inner_smul_right]
      · have hl' : l = k + 1 := by
          by_contra hne
          have : T.pl.tIn l ≤ T.pl.t (k - 1) :=
            hSF.t_strictMono.monotone (by change l - 1 ≤ k - 1; omega)
          have : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
          exact hgen (by linarith)
        subst hl'
        have htk : ¬ T.pl.t k < t := fun h ↦ hgen (by change T.pl.t (k + 1 - 1) < t; simpa using h)
        have hzero : EqOn (fun s ↦ T.cwt (k + 1) s * inner ℝ (T.pl.xi m s) (T.pl.uL (k + 1) s 0))
            (fun _ ↦ (0 : ℝ)) (Icc t b') := by
          intro s hs
          have hs' : s < manOn := lt_of_le_of_lt hs.2 (hb'on htk)
          have hslow := nodeVelW2_vanish_below_aux_slow_lt T (k + 1) (by omega)
              (by simpa using (hcur k).2.1) s (by rw [hmanOn] at hs'; simpa using hs')
          have : T.cwt (k + 1) s = 0 := by
            rw [Tower.TowerData.cwt_succ_eq]; exact T.chiK_eq_zero_of_slow_le k s
                (by simpa using hslow.le)
          simp [this]
        refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨contDiffOn_const, fun i _ s _ ↦ ?_⟩ hzero
        rw [iteratedDerivWithin_const, ite_self, norm_zero]; positivity
    set AN : ℝ := CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
        (le_max_right _ _) χ₀ hχ *
        Real.log (T.pl.P m).N ^ CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
          (le_max_right _ _) χ₀ hχ *
        (Real.sqrt κc * (T.pl.P m).N * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^
          (-1 : ℝ) with hAN
    set AD : ℝ :=
      (CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0) (max (Cg (T.pl.P m).β) 0)
          (le_max_right _ _) (le_max_right _ _) χ₀ hχ
          (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) *
          Real.log (T.pl.P m).N ^ CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
            (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
            (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)) *
        (2 * Cδ) ^ (5 * j + 21) * (δ₁ * (T.pl.P m).N ^ (1 - 13 / 8 * (T.pl.P m).β)) *
          (Real.sqrt κc * (T.pl.P m).N * (T.pl.P m).thetaPark) with hAD
    set cT : ℕ → ℝ := fun i ↦
        Ct * (∑ q ∈ Finset.range (j + 2), (40 * K₄.P ^ 3) ^ (q + 1)) * Ξ * ρ ^ 2 *
        (L + (1 + L + Kn₀ * Rnd Cg T (j + 1) m + Kn₀ * Snd Cg T (j + 1) m / ρ)) ^ i with hcT
    set cAll : ℕ → ℕ → ℝ := fun l i ↦
        if l = m then Cw * (AN + AD) * (|4 * T.pl.varpiS (m - 1)| + Lg) ^ i
        else Ξ * max (Lvf l) (Lsf' l * Lvf' l) * (L + max (Lsf l) (Lsf' l)) ^ i with hcAll
    have hSl : ∀ l ∈ Finset.Ico m (k + 2), Layer.FunTimeRows (Icc t b')
        (fun s ↦ if T.pl.tIn l ≤ s then T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0) else 0)
          (j + 1) (cAll l) := by
      intro l hl
      obtain ⟨hml, hlk⟩ := Finset.mem_Ico.mp hl
      have heq : EqOn (fun s ↦ if T.pl.tIn l ≤
          s then T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0) else 0)
          (fun s ↦ T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0)) (Icc t b') := fun s hs ↦
        ite_eq_left (le_trans (show T.pl.t (l - 1) ≤ T.pl.t k from
          hSF.t_strictMono.monotone (by omega)) (hk1.trans hs.1))
      refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ?_ heq
      by_cases hlm : l = m
      · subst hlm
        exact ⟨hOwnW.1, fun i hi s hs ↦
          (hOwnW.2 i hi s hs).trans_eq (by simp only [hcAll, ite_true])⟩
      · have hl' : l ∈ Finset.Ioc m (k + 1) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        exact ⟨(hY l hl').1, fun i hi s hs ↦
          ((hY l hl').2 i hi s hs).trans_eq (by simp only [hcAll, ite_eq_right hlm])⟩
    have hSm := nodeRelN_deriv_bound_s_cyl_7_aux_rowsSum htb' (Finset.Ico m (k + 2)) _
        (j + 1) cAll hSl
    set Tay : ℝ → ℝ := fun s ↦ inner ℝ (T.pl.xi m s)
        ((T.nbg m τ').U s (-T.nodeRel m s) - (T.nbg m τ').U s 0 -
          fderiv ℝ ((T.nbg m τ').U s) 0 (-T.nodeRel m s)) with hTayDef
    set Sm : ℝ → ℝ := fun s ↦ ∑ l ∈ Finset.Ico m (k + 2),
        (if T.pl.tIn l ≤
          s then T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0) else 0) with hSmDef
    set G : ℝ → ℝ := fun s ↦ -Tay s - Sm s with hGdef
    have hT1 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hTayW hTayW (-1)).2
    have hS1 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hSm hSm (-1)).2
    have hG0 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hT1 hS1 1).1
    have hG : Layer.FunTimeRows (Icc t b') G (j + 1) (fun i ↦
        cT i + ∑ l ∈ Finset.Ico m (k + 2), cAll l i) := by
      refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨hG0.1, fun i hi s hs ↦
          (hG0.2 i hi s hs).trans (le_of_eq ?_)⟩ ?_
      · simp only [abs_neg, abs_one, one_mul, hcT]
      · intro s _; simp only [hGdef, hTayDef, hSmDef, smul_eq_mul]; ring
    have hder : ∀ s ∈ Icc t b', HasDerivWithinAt (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (G s) (Ici (T.pl.tIn m)) s := by
      intro s hs
      have hsE : s ∈ Ico (T.pl.tIn m) T.pl.Tstar := ⟨htIn.trans hs.1, lt_of_le_of_lt hs.2 hb'T⟩
      have h1 := nodeRelN_deriv_bound_s_cyl_7_aux_phiDeriv NStar Cr Cg K hK χ₀ hχ η T hT k hk1' m
          hm (by omega) s ⟨htIn.trans hs.1, lt_of_le_of_lt hs.2 hb'τ⟩
      rwa [nodeRelN_deriv_bound_s_cyl_7_aux_phiValue NStar Cr Cg K hK χ₀ hχ η T hT hΘ k m hm τ' s
          hsE (hs.2.trans hb'τ.le) (by omega)] at h1
    have hΦat : T.pl.tIn m < t →
        ContDiffAt ℝ ∞ (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) t := fun h ↦
      (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T
        hT hΘ m hm t ⟨h, ht.2⟩).1
    have hrow := nodeRelN_deriv_bound_s_cyl_7_aux_phiRowsAt _ G htIn htb' hΦat hder (j + 1) _ hG
        j' hj1 (by omega)
    refine hrow.trans ?_
    obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hi : i ≤ j + 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < k + 2)]
    obtain ⟨-, hgCrG, -⟩ :=
      timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
          hΘ.crle hΘ.cg m hm
    obtain ⟨-, -, hβ80, hjβ, -, -, -, hσup, -, hEj8, hψ0, -, hσlo⟩ :=
      nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ
        j m hm hcap (hRH.gauge.gammaStar.trans hgCrG)
    obtain ⟨hE1, hGpow4⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg (j + 1) m hm
      (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg (j + 1) (T.pl.P m).β)
    obtain ⟨-, hGpow4j⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg j m hm
      (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg j (T.pl.P m).β)
    set G : ℝ := T.gaugeL Cg m
    set Rr : ℝ := L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m with hRr
    set E : ℝ := envU Cg T (j + 1) m with hEdef
    have hRndLe : Rnd Cg T (j + 1) m ≤ Rr := by rw [hRr]; linarith only [hLb0]
    have hER : E ≤ Rr := by
      refine le_trans ?_ hRndLe
      rw [hEdef]; unfold Rnd; exact le_add_of_nonneg_right (mul_nonneg hψ0 hσ0)
    have hR1 : 1 ≤ Rr := (one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm).trans hRndLe
    have hGR : G ≤ Rr := le_trans (by simpa using hGpow4 1 (by norm_num)) hER
    have hG4N : G ^ 4 ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := (hGpow4j 4 le_rfl).trans hEj8
    have hG2N : G ^ 2 ≤ T.pl.N m ^ ((T.pl.P m).β / 16) := by
      have h1 : (G ^ 2) ^ 2 ≤ (T.pl.N m ^ ((T.pl.P m).β / 16)) ^ 2 := by
        rw [← pow_mul, ← Real.rpow_mul_natCast (zero_le_one.trans hN1)]; norm_num
        rw [show (T.pl.P m).β / 16 * 2 = (T.pl.P m).β / 8 by ring]; exact hG4N
      exact (pow_le_pow_iff_left₀ (sq_nonneg G) (by positivity) two_ne_zero).mp h1
    have hκ := hT.kpos
    have hκG : 1 ≤ κc * G :=
      ((inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le (K₄.P_one.trans hRH.gauge.P))).mp
        hRH.gauge.kappa.2.2).trans (mul_le_mul_of_nonneg_left hgCrG hκ.le)
    have hsN := nodeNormalRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right _ _) χ₀ hχ
    have hsD := dispValRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)
    have hClN := (hsN.2 (T.pl.P m) rfl (hthrN m hm)).1
    have hClD := (hsD.2 (T.pl.P m) rfl (hthrD m hm)).1
    rw [← hpN] at hClN hClD
    have hCN1 := hsN.1
    have hCD1 := hsD.1
    have hlog0 : 0 ≤ Real.log (T.pl.N m) := Real.log_nonneg hN1
    have hW : |4 * T.pl.varpiS (m - 1)| ≤ (4 * (Cϖ + C0)) * Rr := by
      rw [abs_of_pos (by linarith [(hcur (m - 1)).2.1])]
      linarith [hϖall m hm, mul_le_mul_of_nonneg_left hRndLe (add_nonneg hCϖ0 hC00)]
    have hσpos : 0 < T.pl.sigmaFlat m := (hcur m).2.2
    have hP1 : 1 ≤ K₄.P := K₄.P_one
    have hPG : K₄.P ≤ G := by rw [hK₄P]; exact hgCrG
    have hLKb : L ≤ Kb * Rr := by
      rw [hKbeq, one_mul, hRr]
      linarith only [hRndnn, mul_nonneg hb0 (Real.sqrt_nonneg (κc * T.pl.Aflat4 m))]
    have hRQ1 : Rr ≤ Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) :=
      le_mul_of_one_le_right (zero_le_one.trans hR1) (Real.one_le_rpow hN1 (by positivity))
    have hRt : Kn₀ * Rnd Cg T (j + 1) m ≤ Kn₀ * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) :=
      mul_le_mul_of_nonneg_left (hRndLe.trans hRQ1) hK0
    have hLKbQ : L ≤ Kb * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) :=
      hLKb.trans (mul_le_mul_of_nonneg_left hRQ1 (zero_le_one.trans hKb))
    have hSndE : Snd Cg T (j + 1) m = E * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * G := rfl
    have hSz2 : Kn₀ * Snd Cg T (j + 1) m ≤ 2 * Kn₀ * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G) *
        (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * G + T.pl.sigmaFlat m) := by
      have hQ : E ≤ Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * G :=
        (hER.trans hRQ1).trans (le_mul_of_one_le_right (by positivity) hG1)
      have hN74 : T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hX0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G := by positivity
      have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hQ hX0)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN74 (zero_le_one.trans hG1))
          hσ0)) hK0
      rw [hSndE]
      linarith [mul_nonneg (mul_nonneg hK0 hX0) (add_nonneg (hQ.trans' (by positivity)) hσ0)]
    have hGpow : G ^ (5 * j + 11) ≤ T.pl.N m ^ (1 / 2 : ℝ) := calc
      G ^ (5 * j + 11) ≤ (G ^ 4) ^ (2 * j + 3) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hG1 (by omega)
      _ ≤ (T.pl.N m ^ ((T.pl.P m).β / 8)) ^ (2 * j + 3) := by gcongr
      _ = T.pl.N m ^ ((T.pl.P m).β / 8 * (2 * j + 3 : ℕ)) :=
        (Real.rpow_mul_natCast (zero_le_one.trans hN1) _ _).symm
      _ ≤ T.pl.N m ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [hjβ, hβ80, hβ])
    have hS0 : 0 ≤ T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β) := by positivity
    have hP1 :=
      (nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylor j i hi (T.pl.N m) (T.pl.P m).β G K₄.P
        (Layer.rowG 18 (j + 1)) Ct κc (T.pl.sigmaFlat m) Rr L (Kn₀ * Rnd Cg T (j + 1) m)
        (Kn₀ * Snd Cg T (j + 1) m) Kb Kn₀ cu hN1 hβ hβ80 hjβ hP1 hPG hrG0 hCt0 hκ hκG hσpos
        hcu0 (by rw [hcu]; exact hσup) hR1 hL0 hLKbQ hKb hKn₀ hRnd0 hRt hSnd0 hSz2 hGpow hσlo).1
    have hcT_eq : cT i = Ct * (∑ q ∈ Finset.range (j + 2), (40 * K₄.P ^ 3) ^ (q + 1)) *
        (T.pl.N m * Layer.rowG 18 (j + 1) * K₄.P) *
        (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G) ^ 2 *
          (L + (1 + L + Kn₀ * Rnd Cg T (j + 1) m + Kn₀ * Snd Cg T (j + 1) m /
            (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G))) ^ i := by
      cas
    rw [← hcT_eq, ← hCTF.out] at hP1
    have hT1 : cT i ≤ (Kn / 3) * SndN T m * ((Kn / 3) * Rr) ^ (i + 1) := hP1.trans
      (nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe _ _ _ _ _ hCT0' hCT_le hS0 (zero_le_one.trans hR1))
    have hθ : (T.pl.P m).thetaPark = (T.pl.P m).N ^ (-1 + (T.pl.P m).β) := rfl
    have hP2' := nodeRelN_deriv_bound_s_cyl_7_aux_letterOwn j i hi (T.pl.N m) (T.pl.P m).β G κc
        (T.pl.sigmaFlat m) E Rr (|4 * T.pl.varpiS (m - 1)|) Kb Kn₀ CS Cw (4 * (Cϖ + C0)) _ _ hN1
        hβ hG1 hκ hσpos hE1 hER hGR hG2N hκG hKb hKn₀ hCS0 hCw0 (by positivity)
        (abs_nonneg _) hW (by positivity) hClN (by positivity) hClD hσlo
    rw [← hKOpF.out] at hP2'
    have hO1 : cAll m i ≤ (Kn / 3) * SndN T m * ((Kn / 3) * Rr) ^ (i + 1) := by
      simp only [hcAll, ite_true]
      rw [hAN, hAD, hCδ, hδ₁, hρ, hSndE, hθ, ← hpN, hLg]
      exact hP2'.trans (nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe _ _ _ _ _ hKOp0 hKOp_le hS0
        (zero_le_one.trans hR1))
    have hY1 : ∀ l ∈ Finset.Ico (m + 1) (k + 2), cAll l i ≤
        CY * Ξ * Rr ^ i * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
      intro l hl
      obtain ⟨hml, hlk⟩ := Finset.mem_Ico.mp hl
      have hl1 : 1 ≤ l := by omega
      simp only [hcAll, ite_eq_right (show l ≠ m by omega)]
      obtain ⟨-, hLs0, hLs'0, -, hLv'0, -, hLsle, hLs'le, hLvle, hLv'le, -⟩ := hYall l hl1
      obtain ⟨Rl, -, -, K₃l, hRHl, -, -⟩ :=
        (hT.older (k + 1) (by omega) τ' hτ'I l hl1 (by omega)).2.2.1
      obtain ⟨-, hgCrGl, -⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀
          hχ η T hT hΘ.nreg hΘ.crle hΘ.cg l hl1
      obtain ⟨hNl1, hβl, hβl80, hjβl, hGl1, hGlN, hσl0, hσlup, hEl0, hEl8, hψl0, hψl1, -⟩ :=
        nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ j
          l hl1 (hcapl l (by omega)) (hRHl.gauge.gammaStar.trans hgCrGl)
      have hRGl : RndGrow Cg T j l = (envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) *
          T.pl.N l ^ (3 / 4 * (T.pl.P l).β) := rfl
      have hLsM : max (Lsf l) (Lsf' l) ≤
          Kc * ((envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) * T.pl.N l ^
            (3 / 4 * (T.pl.P l).β)) := by
        refine max_le (hLsle.trans (mul_le_mul_of_nonneg_left ?_ hKc0)) (hRGl ▸ hLs'le)
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hNl1 (by positivity))
      have hVM : max (Lvf l) (Lsf' l * Lvf' l) ≤ Kc ^ 2 * (1 + T.pl.sigmaFlat l + envU Cg T j l) *
          T.pl.N l ^ (-2 + 11 / 4 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2 := by
        have hKc2 : Kc ≤ Kc ^ 2 := le_self_pow₀ hKc two_ne_zero
        have hG2 : T.gaugeL Cg l ≤ T.gaugeL Cg l ^ 2 := le_self_pow₀ hGl1 two_ne_zero
        have hσE : T.pl.sigmaFlat l ≤ 1 + T.pl.sigmaFlat l + envU Cg T j l := by linarith
        have hψσ : envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤
            1 + T.pl.sigmaFlat l + envU Cg T j l := by
          linarith [mul_le_of_le_one_left hσl0 hψl1]
        have hN114 : T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) ≤
            T.pl.N l ^ (-2 + 11 / 4 * (T.pl.P l).β) :=
          Real.rpow_le_rpow_of_exponent_le hNl1 (by linarith)
        have hNsum : T.pl.N l ^ (-2 + 11 / 4 * (T.pl.P l).β) =
            T.pl.N l ^ (3 / 4 * (T.pl.P l).β) * T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) := by
          rw [← Real.rpow_add (hNpos l)]; ring_nf
        refine max_le (hLvle.trans ?_)
          ((mul_le_mul hLs'le hLv'le hLv'0 (hLs'0.trans hLs'le)).trans ?_)
        · change Kc * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) *
            T.gaugeL Cg l) ≤ _
          calc _ ≤ Kc ^ 2 * ((1 + T.pl.sigmaFlat l + envU Cg T j l) *
                T.pl.N l ^ (-2 + 11 / 4 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2) := by gcongr
            _ = _ := by ring
        · rw [hRGl, show LvGrow Cg T l = T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2
            from rfl, hNsum]
          calc _ ≤ Kc * ((1 + T.pl.sigmaFlat l + envU Cg T j l) *
                T.pl.N l ^ (3 / 4 * (T.pl.P l).β)) *
                (Kc * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) := by gcongr
            _ = _ := by ring
      have hmain := nodeRelN_deriv_bound_s_cyl_7_aux_letterYoung1 j i hi Ξ
          (max (Lvf l) (Lsf' l * Lvf' l)) L (max (Lsf l) (Lsf' l)) Rr
        (T.pl.N l) (T.pl.P l).β (T.gaugeL Cg l) (T.pl.sigmaFlat l) (envU Cg T j l)
          (T.pl.psi0 (l + 1)) κc Kb Kc cu
        hΞ0 hNl1 hβl hβl80 hjβl hGl1 hGlN hσl0 hκ hcu0 (by rw [hcu]; exact hσlup) hEl8 hψl1
        hR1 hL0 hLKb hKb hKc (hLs0.trans (le_max_left _ _)) hLsM hVM
      rwa [← hCYF.out] at hmain
    have hlad : ∀ l, 1 ≤ l → Real.exp 1 ≤ T.pl.N l ∧ T.pl.N l ^ 2 ≤ T.pl.N (l + 1) := by
      intro l hl
      obtain ⟨-, -, -, h2⟩ := (hT.state (l + 1) (by omega)).1.S7_gauge l hl le_rfl
      obtain ⟨hNe, -⟩ := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
      refine ⟨hNe, (Real.log_le_log_iff (pow_pos (hNpos l) 2) (hNpos _)).mp ?_⟩
      rw [Real.log_pow]; push_cast; linarith
    have hgeo := nodeRelN_deriv_bound_s_cyl_7_aux_geomSumIco (fun l ↦ T.pl.N l ^ (-(3 / 2 : ℝ))) m
      (T.pl.N m ^ (-(3 : ℝ))) (fun l ↦ (Real.rpow_pos_of_pos (hNpos l) _).le)
      (rpow_neg_three_halves_le_of_sq_le (hlad m hm).1 (hlad m hm).2).1
      (fun l hl ↦ (rpow_neg_three_halves_le_of_sq_le (hlad l (by omega)).1
        (hlad l (by omega)).2).2) (k + 2)
    have hYsum : ∑ l ∈ Finset.Ico (m + 1) (k + 2), cAll l i ≤
        CY * Ξ * Rr ^ i * (2 * T.pl.N m ^ (-(3 : ℝ))) := by
      refine (Finset.sum_le_sum hY1).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgeo (by positivity)
    have hΞle : Ξ ≤ T.pl.N m * Layer.rowG 18 (j + 1) * G := by rw [hΞ]; gcongr
    have hP3 := (nodeRelN_deriv_bound_s_cyl_7_aux_letterYoungFin i (T.pl.N m) (T.pl.P m).β G κc
      (T.pl.sigmaFlat m) Rr Ξ (Layer.rowG 18 (j + 1)) CY hN1 hβ hG1 hκ hκG hG2N hβ80 hσlo hR1
      hrG0 hCY0 hΞle).1
    rw [← hKYfF.out] at hP3
    have hY2 : ∑ l ∈ Finset.Ico (m + 1) (k + 2), cAll l i ≤
        (Kn / 3) * SndN T m * ((Kn / 3) * Rr) ^ (i + 1) := hYsum.trans (hP3.trans
      (nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe _ _ _ _ _ hKYf0 hKYf_le hS0
        (zero_le_one.trans hR1)))
    have hfin : (Kn / 3) * SndN T m * ((Kn / 3) * Rr) ^ (i + 1) ≤
        (Kn / 3) * SndN T m * (Kn * Rr) ^ (i + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity)
        (zero_le_one.trans hR1)) (mul_le_mul_of_nonneg_right hKn3 (zero_le_one.trans hR1)) _)
        (mul_nonneg (by positivity) hS0)
    linarith [hT1.trans hfin, hO1.trans hfin, hY2.trans hfin]

end SolutionConstruction
end Ring
end EulerBlowup
