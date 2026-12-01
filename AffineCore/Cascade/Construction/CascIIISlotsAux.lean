/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.CascadeExponents

public import AffineCore.Cascade.Construction.CascIIISumsAux
public import AffineCore.Cascade.Construction.CascIIITableAux
import AffineCore.Cascade.Construction.CascIIIMeanRowsAux

/-!
# Each row of a force against the master threshold

Part (iii) bounds each of the three rows of a force by `masterK` times a power of `N`. The lift of a
row of class amplitude `A` at order `k` costs `(frakX k N piL²)^k`, and the master threshold
`masterK` is large enough to absorb `frakX^k` and the table constant `Mcal` (`casc_iii_absorb`,
`casc_iii_absorb_calM`). This gives the ramp slot `masterK N^e` (`casc_iii_slot_ramp_le`), the mean
slots `masterK N^(-31/20)` for temperature and vorticity (`casc_iii_slot_mean_theta`,
`casc_iii_slot_means_omega`) and the remainder slot `N^(-53/10)` (`casc_iii_slot_rem`).
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.CascIIISlotsAux

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade AffineCore.CascadeClasses
  AffineCore.Construction.Cascade.CascIIIHigherAux AffineCore.Construction.Cascade.CascIIISumsAux
  AffineCore.Construction.Cascade.CascIIITableAux AffineCore.Construction.Cascade.CascIIIMeanRowsAux

/-- `frakX Cbar n ≥ 1` for nonnegative `Cbar`. -/
theorem casc_iii_one_le_frakX {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n) (n : ℕ) :
    1 ≤ frakX Cbar n := by
  unfold frakX; have := hC n; have : 0 ≤ (2 : ℝ) ^ (n + 1) * 3 ^ n * n * Cbar n ^ 3 := by positivity
  linarith

/-- `r frakX^k (Mcal k + 1) ≤ masterK k` when `r ≤ 1 + rfrak k`. -/
theorem casc_iii_absorb_calM {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ} (hCR : ∀ k, 0 ≤ CRc k)
    (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) {k : ℕ} {r : ℝ} (hrk : r ≤ 1 + rfrak k) :
    r * frakX Cbar k ^ k * (LC.calM k + 1) ≤ masterK K0 CRc Cbar rfrak LC k := by
  refine le_trans ?_ (casc_iii_term_le_masterK K0 CRc Cbar rfrak LC le_rfl)
  have hx1 := casc_iii_one_le_frakX hC k
  have hx : frakX Cbar k ^ k ≤ (max 1 (frakX Cbar k)) ^ k :=
    pow_le_pow_left₀ (zero_le_one.trans hx1) (le_max_right _ _) k
  have hM := LevelTableCoeffs.calM_nonneg h.1 k
  have hr0 := hr k; have hC0 := hCR k
  have hx0 : 0 ≤ frakX Cbar k ^ k := pow_nonneg (zero_le_one.trans hx1) k
  have hbig : 1 ≤ K0 * (1 + CRc k) := by nlinarith
  calc r * frakX Cbar k ^ k * (LC.calM k + 1)
      ≤ (1 + rfrak k) * (max 1 (frakX Cbar k)) ^ k * (LC.calM k + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hrk hx hx0 (by linarith)) (by linarith)
    _ = (1 + rfrak k) * (max 1 (frakX Cbar k)) ^ k * (LC.calM k + 1) * 1 := by ring
    _ ≤ (1 + rfrak k) * (max 1 (frakX Cbar k)) ^ k * (LC.calM k + 1) * (K0 * (1 + CRc k)) :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) * (1 + LC.calM k) := by
        linarith

/-- `r frakX^k ≤ masterK k` when `r ≤ 1 + rfrak k`. -/
theorem casc_iii_absorb {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ} (hCR : ∀ k, 0 ≤ CRc k)
    (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) {k : ℕ} {r : ℝ} (hrk : r ≤ 1 + rfrak k) :
    r * frakX Cbar k ^ k ≤ masterK K0 CRc Cbar rfrak LC k := by
  have hM := LevelTableCoeffs.calM_nonneg h.1 k
  have hx := pow_nonneg (zero_le_one.trans (casc_iii_one_le_frakX hC k)) k
  have h1 := casc_iii_absorb_calM hK0 hCR hr hC LC h hrk
  have h0 := casc_iii_absorb_calM hK0 hCR hr hC LC h (k := k) (r := 0) (by linarith [hr k])
  rcases le_total 0 r with hr0 | hr0
  · nlinarith [mul_nonneg (mul_nonneg hr0 hx) hM]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hr0 hx]

/-- The ramp factor times an amplitude below `r₀` times a scale is absorbed into `masterK` times
any bound on the ramped scale. -/
theorem casc_iii_slot_ramp_le (S : Scales) {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) {k km : ℕ} {A r₀ a E : ℝ} (h0 : 0 ≤ r₀)
    (hrk : r₀ ≤ 1 + rfrak k) (hA : A ≤ r₀ * (S.N ^ (-(km : ℝ) - a) * S.piL))
    (hsc : (S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - a) * S.piL) ≤ E) :
    (frakX Cbar k * S.N * S.piL ^ 2) ^ k * A ≤ masterK K0 CRc Cbar rfrak LC k * E := by
  have hN := S.N_pos; have hP := S.piL_pos
  have hx1 := casc_iii_one_le_frakX hC k
  have hab := casc_iii_absorb hK0 hCR hr hC LC h hrk (k := k)
  have hc0 : 0 ≤ (frakX Cbar k * S.N * S.piL ^ 2) ^ k := by positivity
  calc (frakX Cbar k * S.N * S.piL ^ 2) ^ k * A
      ≤ (frakX Cbar k * S.N * S.piL ^ 2) ^ k * (r₀ * (S.N ^ (-(km : ℝ) - a) * S.piL)) :=
        mul_le_mul_of_nonneg_left hA hc0
    _ = (r₀ * frakX Cbar k ^ k) * ((S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - a) * S.piL)) := by
        ring
    _ ≤ masterK K0 CRc Cbar rfrak LC k * E :=
        mul_le_mul hab hsc (by positivity) (le_trans (by positivity) hab)

/-- The lifted temperature mean row over levels below `b ≤ 4km + 21` is at most
`masterK N^(-31/20)`. -/
theorem casc_iii_slot_mean_theta (S : Scales) {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) {Ybr : ℝ} (hYbr : 0 ≤ Ybr)
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) (hkm : (km : ℝ) * 120 ≤ S.Q)
    (hM : (casc_iii_coeffsOf LC h).Mcal km ≤ S.N ^ ((7 : ℝ) / 10)) (hrk : 2 * Ybr ≤ 1 + rfrak k) :
    (frakX Cbar k * S.piL ^ 2) ^ k
        * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum (casc_iii_coeffsOf LC h) S.delta k 1 b)
      ≤ masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) := by
  set K := casc_iii_coeffsOf LC h
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos; have hY := S.Ystar_pos
  have hP1 := S.one_le_piL
  have hx1 := casc_iii_one_le_frakX hC k
  have hMk : 0 ≤ K.Mcal k := K.Mcal_nonneg k
  have htail : S.delta ^ (4 * k + 17) * S.N ^ ((7 : ℝ) / 10) ≤ 1 := S.delta_pow_tail_le k
  have hsum := casc_iii_sfrakSum_le K (a := 1) hk (by norm_num) hb hδ.le S.delta_le_half hM htail
  have e1 : S.N ^ (-(7 : ℝ) / 8) * S.N ^ (-(7 : ℝ) / 8) = S.N ^ (-(7 : ℝ) / 4) := by
    rw [← Real.rpow_add hN]; norm_num
  have hamp : S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 1 b
      ≤ 2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 3 * S.N ^ (-(7 : ℝ) / 4)) := by
    calc S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 1 b
        ≤ (Ybr * S.N ^ (-(7 : ℝ) / 8)) * (S.piL ^ 2)⁻¹ * (2 * S.delta ^ 1 * (K.Mcal k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hYs (by positivity)) hsum
            (casc_iii_sfrakSum_nonneg K hδ.le k 1 b) (by positivity)
      _ = 2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 3 * S.N ^ (-(7 : ℝ) / 4)) := by
          unfold Scales.delta; rw [pow_one, ← e1]; field_simp
  have hmon : S.piL ^ (2 * k + 3) * S.N ^ (-(7 : ℝ) / 4) ≤ S.N ^ (-(31 : ℝ) / 20) := by
    have hk' : (k : ℝ) * 120 ≤ S.Q := le_trans (by exact_mod_cast Nat.mul_le_mul_right 120 hk) hkm
    refine le_trans ?_ (S.row_omega_le k hk')
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (by positivity)
  have hab := casc_iii_absorb_calM hK0 hCR hr hC LC h hrk (k := k)
  rw [casc_iii_calM_eq LC h] at hab
  calc (frakX Cbar k * S.piL ^ 2) ^ k
        * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 1 b)
      ≤ (frakX Cbar k * S.piL ^ 2) ^ k
          * (2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 3 * S.N ^ (-(7 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left hamp (by positivity)
    _ = (2 * Ybr * frakX Cbar k ^ k * (K.Mcal k + 1))
          * (S.piL ^ (2 * k + 3) * S.N ^ (-(7 : ℝ) / 4)) := by ring
    _ ≤ masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) :=
        mul_le_mul hab hmon (by positivity) (le_trans (by positivity) hab)

/-- The lifted remainder row of high levels is at most `N^(-53/10)`, given the master bound
`3 (1 + CRc) masterK ≤ N^(7/10)`. -/
theorem casc_iii_slot_rem (S : Scales) {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) {Ybr : ℝ} (hYbr : 0 ≤ Ybr) {k km : ℕ}
    (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q) (hxm : frakX Cbar k ≤ frakX Cbar km)
    (hrk : 2 * Ybr ≤ 1 + rfrak km)
    (hH0 : 3 * (1 + CRc km) * masterK K0 CRc Cbar rfrak LC km ≤ S.N ^ ((7 : ℝ) / 10)) :
    (frakX Cbar k * S.N * S.piL ^ 2) ^ k * (2 * Ybr * (casc_iii_coeffsOf LC h).Mcal km
        * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9))) ≤ S.N ^ (-(53 : ℝ) / 10) := by
  set K := casc_iii_coeffsOf LC h
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos
  have hx1 := casc_iii_one_le_frakX hC k
  have hMk : 0 ≤ K.Mcal km := K.Mcal_nonneg km
  have hrem := S.remainder_le k km hk hkm
  have hKm : 2 * Ybr * frakX Cbar k ^ k * K.Mcal km ≤ masterK K0 CRc Cbar rfrak LC km := by
    refine le_trans ?_ (casc_iii_term_le_masterK K0 CRc Cbar rfrak LC le_rfl)
    have hxx : frakX Cbar k ^ k ≤ (max 1 (frakX Cbar km)) ^ km :=
      le_trans (pow_le_pow_left₀ (zero_le_one.trans hx1) (hxm.trans (le_max_right _ _)) k)
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    have hM' : K.Mcal km ≤ 1 + LC.calM km := by rw [casc_iii_calM_eq LC h]; linarith
    have hr0 := hr km; have hC0 := hCR km; have hcM := LevelTableCoeffs.calM_nonneg h.1 km
    have hx0 : 0 ≤ frakX Cbar k ^ k := pow_nonneg (zero_le_one.trans hx1) k
    have hbig : 1 ≤ K0 * (1 + CRc km) := by nlinarith
    calc 2 * Ybr * frakX Cbar k ^ k * K.Mcal km
        ≤ (1 + rfrak km) * (max 1 (frakX Cbar km)) ^ km * (1 + LC.calM km) :=
          mul_le_mul (mul_le_mul hrk hxx hx0 (by linarith)) hM' hMk (by positivity)
      _ = (1 + rfrak km) * (max 1 (frakX Cbar km)) ^ km * (1 + LC.calM km) * 1 := by ring
      _ ≤ (1 + rfrak km) * (max 1 (frakX Cbar km)) ^ km * (1 + LC.calM km) * (K0 * (1 + CRc km)) :=
          mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = K0 * (1 + CRc km) * (max 1 (frakX Cbar km)) ^ km * (1 + rfrak km) * (1 + LC.calM km) := by
          linarith
  have hK1 := casc_iii_one_le_masterK hK0 hCR hr Cbar LC h km
  have h07 : 2 * Ybr * frakX Cbar k ^ k * K.Mcal km ≤ S.N ^ ((7 : ℝ) / 10) := by
    have := hCR km; nlinarith
  have e : S.N ^ (-(6 : ℝ)) * S.N ^ ((7 : ℝ) / 10) = S.N ^ (-(53 : ℝ) / 10) := by
    rw [← Real.rpow_add hN]; norm_num
  calc (frakX Cbar k * S.N * S.piL ^ 2) ^ k * (2 * Ybr * K.Mcal km
          * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9)))
      = ((S.N * S.piL ^ 2) ^ k * S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9))
          * (2 * Ybr * frakX Cbar k ^ k * K.Mcal km) := by rw [mul_pow, mul_pow]; ring
    _ ≤ S.N ^ (-(6 : ℝ)) * S.N ^ ((7 : ℝ) / 10) :=
        mul_le_mul hrem h07 (by positivity) (by positivity)
    _ = S.N ^ (-(53 : ℝ) / 10) := e

/-- The lifted vorticity mean row over the levels from 4 on, before absorption into `masterK`. -/
private theorem casc_iii_preslot_mean_omega (S : Scales) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) {Ybr : ℝ} (hYbr : 0 ≤ Ybr)
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) (hkm : (km : ℝ) * 120 ≤ S.Q)
    (hM : (casc_iii_coeffsOf LC h).Mcal km ≤ S.N ^ ((7 : ℝ) / 10)) :
    (frakX Cbar k * S.piL ^ 2) ^ k * (S.N / S.sigma
        * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum (casc_iii_coeffsOf LC h) S.delta k 4 b))
      ≤ 2 * Ybr * frakX Cbar k ^ k * ((casc_iii_coeffsOf LC h).Mcal k + 1)
          * S.N ^ (-(31 : ℝ) / 20) := by
  set K := casc_iii_coeffsOf LC h
  have hN := S.N_pos; have hP := S.piL_pos; have hP1 := S.one_le_piL
  have hx1 := casc_iii_one_le_frakX hC k
  have hMk : 0 ≤ K.Mcal k := K.Mcal_nonneg k
  have hamp := casc_iii_sc_omega_amp_le S K hYs hk hb hM
  have hmon : S.piL ^ (2 * k + 18) * S.N ^ (-(27 : ℝ) / 8) ≤ S.N ^ (-(31 : ℝ) / 20) := by
    have hk' : (k : ℝ) * 120 ≤ S.Q := le_trans (by exact_mod_cast Nat.mul_le_mul_right 120 hk) hkm
    exact (S.raw_omega_le k).trans (S.row_omega_le k hk')
  calc (frakX Cbar k * S.piL ^ 2) ^ k * (S.N / S.sigma
          * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 4 b))
      ≤ (frakX Cbar k * S.piL ^ 2) ^ k
          * (2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 18 * S.N ^ (-(27 : ℝ) / 8))) :=
        mul_le_mul_of_nonneg_left hamp (by positivity)
    _ = (2 * Ybr * frakX Cbar k ^ k * (K.Mcal k + 1))
          * (S.piL ^ (2 * k + 18) * S.N ^ (-(27 : ℝ) / 8)) := by ring
    _ ≤ (2 * Ybr * frakX Cbar k ^ k * (K.Mcal k + 1)) * S.N ^ (-(31 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left hmon (by positivity)
    _ = _ := by ring

/-- The lifted level two mean row is at most `M₂ Ybr² frakX^k N^(-31/20)`. -/
private theorem casc_iii_preslot_mean_two (S : Scales) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    {Ybr : ℝ} (hYbr : 1 ≤ Ybr) (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km : ℕ} (hk : k ≤ km)
    (hkm : (km : ℝ) * 120 ≤ S.Q) {A M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hA : A ≤ M₂ * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2)) :
    (frakX Cbar k * S.piL ^ 2) ^ k * A
      ≤ M₂ * Ybr ^ 2 * frakX Cbar k ^ k * S.N ^ (-(31 : ℝ) / 20) := by
  have hN := S.N_pos; have hP := S.piL_pos
  have hx1 := casc_iii_one_le_frakX hC k
  have hk' : (k : ℝ) * 120 ≤ S.Q := le_trans (by exact_mod_cast Nat.mul_le_mul_right 120 hk) hkm
  have hsc := casc_iii_mean_omega_scale_le S hYbr hYs k hk'
  have hc0 : 0 ≤ (frakX Cbar k * S.piL ^ 2) ^ k := by positivity
  calc (frakX Cbar k * S.piL ^ 2) ^ k * A
      ≤ (frakX Cbar k * S.piL ^ 2) ^ k
          * (M₂ * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left hA hc0
    _ = (M₂ * frakX Cbar k ^ k)
          * ((S.piL ^ 2) ^ k * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2)) := by ring
    _ ≤ (M₂ * frakX Cbar k ^ k) * (Ybr ^ 2 * S.N ^ (-(31 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = _ := by ring

/-- The lifted vorticity mean rows, level two and the levels from 4 on, are together at most
`masterK N^(-31/20)`. -/
theorem casc_iii_slot_means_omega (S : Scales) {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n)
    (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) (hkm : (km : ℝ) * 120 ≤ S.Q)
    (hM : (casc_iii_coeffsOf LC h).Mcal km ≤ S.N ^ ((7 : ℝ) / 10)) {A M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hA : A ≤ M₂ * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2))
    (hrk : 2 * Ybr + M₂ * Ybr ^ 2 ≤ 1 + rfrak k) :
    (frakX Cbar k * S.piL ^ 2) ^ k * A + (frakX Cbar k * S.piL ^ 2) ^ k * (S.N / S.sigma
        * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum (casc_iii_coeffsOf LC h) S.delta k 4 b))
      ≤ masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) := by
  set K := casc_iii_coeffsOf LC h
  have hN := S.N_pos
  have hYbr0 : 0 ≤ Ybr := zero_le_one.trans hYbr
  have hx1 := casc_iii_one_le_frakX hC k
  have hMk : 0 ≤ K.Mcal k := K.Mcal_nonneg k
  have h1 := casc_iii_preslot_mean_two S hC hYbr hYs hk hkm hM₂ hA (Cbar := Cbar)
  have h2 := casc_iii_preslot_mean_omega S hC LC h hYbr0 hYs hk hb hkm hM (Cbar := Cbar)
  have hab := casc_iii_absorb_calM hK0 hCR hr hC LC h hrk (k := k)
  rw [casc_iii_calM_eq LC h] at hab
  have hsum : M₂ * Ybr ^ 2 * frakX Cbar k ^ k * S.N ^ (-(31 : ℝ) / 20)
      + 2 * Ybr * frakX Cbar k ^ k * (K.Mcal k + 1) * S.N ^ (-(31 : ℝ) / 20)
      ≤ (2 * Ybr + M₂ * Ybr ^ 2) * frakX Cbar k ^ k * (K.Mcal k + 1) * S.N ^ (-(31 : ℝ) / 20) := by
    have : M₂ * Ybr ^ 2 * frakX Cbar k ^ k ≤ M₂ * Ybr ^ 2 * frakX Cbar k ^ k * (K.Mcal k + 1) := by
      have h0 : 0 ≤ M₂ * Ybr ^ 2 * frakX Cbar k ^ k := by positivity
      nlinarith
    have hNn : 0 ≤ S.N ^ (-(31 : ℝ) / 20) := by positivity
    nlinarith
  calc _ ≤ M₂ * Ybr ^ 2 * frakX Cbar k ^ k * S.N ^ (-(31 : ℝ) / 20)
        + 2 * Ybr * frakX Cbar k ^ k * (K.Mcal k + 1) * S.N ^ (-(31 : ℝ) / 20) := add_le_add h1 h2
    _ ≤ (2 * Ybr + M₂ * Ybr ^ 2) * frakX Cbar k ^ k * (K.Mcal k + 1) * S.N ^ (-(31 : ℝ) / 20) :=
        hsum
    _ ≤ masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right hab (by positivity)

end AffineCore.Construction.Cascade.CascIIISlotsAux
