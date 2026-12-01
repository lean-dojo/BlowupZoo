/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelN.TaylorRemainder
public import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds.Record

/-!
# Derivative bounds along the wave vector

The component of the relative node position along `xi` has bounded time derivatives before and
after the layer time `t m` (`nodeRelN_deriv_bound`). Before `t m` the growing phase is handled by
`nodeRelN_deriv_bound_s_cyl_7_aux_mainGrowth`, from the time rows of the weight `cwt m` and scalar
steps that fit each term under its share of the target. The time rows of the Taylor remainder at
the node are in `EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelN.TaylorRemainder`.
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

/-- Time rows of the weight `cwt m` with rate `4 varpiS (m - 1)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_cwtRows (n : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ (T : Tower.TowerData g κc Pr) (m : ℕ) {a b : ℝ}, a < b →
    Layer.FunTimeRows (Icc a b) (fun s ↦ T.cwt m s) n (fun i ↦
      Cw * |4 * T.pl.varpiS (m - 1)| ^ i) := by
  have hC : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Tower.TowerData g κc Pr) (m : ℕ) (t : ℝ),
      |iteratedDeriv i (fun t ↦ T.cwt m t) t| ≤ C * |4 * T.pl.varpiS (m - 1)| ^ i :=
        fun i ↦ Tower.TowerData.cwt_iteratedDeriv_le i
  choose C hC0 hC using hC
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun T m a b hab ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (fun t ↦ T.cwt m t) := by
    rcases m with _ | m'
    · simp only [Tower.TowerData.cwt_zero_eq]; exact contDiff_const
    · simp only [Tower.TowerData.cwt_succ_eq]; exact T.chiK_contDiff m'
  refine ⟨hsm.contDiffOn, fun i hi t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hsm.contDiffAt.of_le (by exact_mod_cast le_top)) ht, Real.norm_eq_abs]
  refine (hC i T m t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (fun k _ ↦ hC0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- `√κ ≤ 1 + κ`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growSqrtLe (κ : ℝ) (hκ : 0 < κ) :
    Real.sqrt κ ≤ 1 + κ := by
  rcases le_or_gt κ 1 with h | h
  · calc Real.sqrt κ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one
      _ ≤ 1 + κ := by linarith
  · have h1 : Real.sqrt κ ≤ κ := by
      rw [Real.sqrt_le_left (by linarith)]
      calc κ = κ * 1 := (mul_one _).symm
        _ ≤ κ * κ := mul_le_mul_of_nonneg_left h.le hκ.le
        _ = κ ^ 2 := (sq κ).symm
    linarith

/-- Scalar step of the growing phase: the term `A ClN √κ N (32 N^(-1+β)) N⁻¹` fits under `1/3` of
`KO2 G² R N^(-1+35β/16)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growPieceN (A ClN κ cu N β G R KO2 : ℝ)
    (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G) (hR1 : 1 ≤ R)
    (hκ : 0 < κ) (hκG : κ ≤ G) (hcu : 0 ≤ cu) (hClN : ClN ≤ N ^ (β / 16)) (hA0 : 0 ≤ A)
    (hK : 100 * ((1 + κ) * (1 + cu) * A) ≤ KO2) :
    A * (ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ)) ≤
      (1 / 3) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hsκ0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hGG2 : G ≤ G ^ 2 := (by nlinarith)
  have hsκG : Real.sqrt κ ≤ G := by
    calc Real.sqrt κ ≤ Real.sqrt G := Real.sqrt_le_sqrt hκG
      _ ≤ G := by rw [Real.sqrt_le_left hG0]; exact hGG2
  have hAN_eq : ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ) =
      32 * ClN * Real.sqrt κ * N ^ (-1 + β) := by
    have : N * N ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hN0.ne']
    calc ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ)
        = 32 * ClN * Real.sqrt κ * N ^ (-1 + β) * (N * N ^ (-1 : ℝ)) := by ring
      _ = _ := by rw [this, mul_one]
  rw [hAN_eq]
  have h1 : 32 * ClN * Real.sqrt κ * N ^ (-1 + β) ≤ 32 * (N ^ (β / 16) * G) * N ^ (-1 + β) := by
    have : ClN * Real.sqrt κ ≤ N ^ (β / 16) * G := mul_le_mul hClN hsκG hsκ0 (rpos _).le
    calc 32 * ClN * Real.sqrt κ * N ^ (-1 + β) = 32 * (ClN * Real.sqrt κ) * N ^ (-1 + β) := by ring
      _ ≤ 32 * (N ^ (β / 16) * G) * N ^ (-1 + β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (rpos _).le
  have h2 : N ^ (β / 16) * N ^ (-1 + β) ≤ N ^ (-1 + 35 / 16 * β) := by
    rw [rp]; exact rle _ _ (by linarith)
  have h3 : 32 * (N ^ (β / 16) * G) * N ^ (-1 + β) ≤ 32 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β)) := by
    have hGG : G ≤ G ^ 2 * R := by nlinarith
    calc 32 * (N ^ (β / 16) * G) * N ^ (-1 + β) = 32 * G * (N ^ (β / 16) * N ^ (-1 + β)) := by ring
      _ ≤ 32 * (G ^ 2 * R) * N ^ (-1 + 35 / 16 * β) := by gcongr
      _ = _ := by ring
  have hK' : 96 * A ≤ KO2 := by
    have : A ≤ (1 + κ) * (1 + cu) * A := by
      calc A = 1 * 1 * A := by ring
        _ ≤ (1 + κ) * (1 + cu) * A := by gcongr <;> linarith
    linarith
  calc A * (32 * ClN * Real.sqrt κ * N ^ (-1 + β)) ≤
        A * (32 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) hA0
    _ = (1 / 3) * ((96 * A) * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by ring
    _ ≤ (1 / 3) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
        have : 0 ≤ G ^ 2 * R * N ^ (-1 + 35 / 16 * β) := by
          have := (rpos (-1 + 35 / 16 * β)).le; positivity
        gcongr

/-- Scalar step of the growing phase: the term with `R N^(-2+11β/4) G²` fits under `2/9` of the same
target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growPieceG (c₃ ClD κ N β G R KO2 : ℝ) (hN : 1 ≤ N)
    (hG : 1 ≤ G) (hR0 : 0 ≤ R) (hκ : 0 < κ)
    (hc₃0 : 0 ≤ c₃) (hClD : ClD ≤ N ^ (β / 16)) (hcK : (1 + κ) * c₃ ≤ (2 / 9) * KO2) :
    c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (R * N ^ (-2 + 11 / 4 * β) * G ^ 2) ≤
      (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hsκ1 := nodeRelN_deriv_bound_s_cyl_7_aux_growSqrtLe κ hκ
  have hM0 : 0 ≤ G ^ 2 * R * N ^ (-1 + 35 / 16 * β) := by
    have := (rpos (-1 + 35 / 16 * β)).le; positivity
  have h1 : c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (R * N ^ (-2 + 11 / 4 * β) * G ^ 2) ≤
      c₃ * N ^ (β / 16) * (1 + κ) * N ^ (1 - 5 / 8 * β) * (R * N ^ (-2 + 11 / 4 * β) * G ^ 2) := by
    have := (rpos (1 - 5 / 8 * β)).le; have := (rpos (-2 + 11 / 4 * β)).le; gcongr
  have h2 : c₃ * N ^ (β / 16) * (1 + κ) * N ^ (1 - 5 / 8 * β) *
      (R * N ^ (-2 + 11 / 4 * β) * G ^ 2) =
      ((1 + κ) * c₃) * (G ^ 2 * R *
        (N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (-2 + 11 / 4 * β))) := by ring
  have h3 : N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (-2 + 11 / 4 * β) =
      N ^ (-1 + 35 / 16 * β) := by rw [rp, rp]; ring_nf
  rw [h2, h3] at h1
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right hcK hM0 |>.trans (le_of_eq (by ring))

/-- Scalar step of the growing phase: the term with `E N^(-2+2β) G` fits under `2/9` of the same
target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growPieceE (c₃ ClD κ N β G R E KO2 : ℝ)
    (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ)
    (hE : 1 ≤ E) (hER : E ≤ R) (hc₃0 : 0 ≤ c₃) (hClD : ClD ≤ N ^ (β / 16))
    (hcK : (1 + κ) * c₃ ≤ (2 / 9) * KO2) :
    c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (E * N ^ (-2 + 2 * β) * G) ≤
      (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hGG2 : G ≤ G ^ 2 := (by nlinarith)
  have hsκ1 := nodeRelN_deriv_bound_s_cyl_7_aux_growSqrtLe κ hκ
  have hR0 : 0 ≤ R := (zero_le_one.trans hE).trans hER
  have h1 : c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (E * N ^ (-2 + 2 * β) * G) ≤
      c₃ * N ^ (β / 16) * (1 + κ) * N ^ (1 - 5 / 8 * β) * (R * N ^ (-2 + 2 * β) * G) := by
    have := (rpos (1 - 5 / 8 * β)).le; have := (rpos (-2 + 2 * β)).le; gcongr
  have h2 : c₃ * N ^ (β / 16) * (1 + κ) * N ^ (1 - 5 / 8 * β) * (R * N ^ (-2 + 2 * β) * G) =
      ((1 + κ) * c₃) * (G * R * (N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (-2 + 2 * β))) := by ring
  have h3 : N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (-2 + 2 * β) = N ^ (-1 + 23 / 16 * β) := by
    rw [rp, rp]; ring_nf
  have h4 : G * R * N ^ (-1 + 23 / 16 * β) ≤ G ^ 2 * R * N ^ (-1 + 35 / 16 * β) := by
    have := rle (-1 + 23 / 16 * β) (-1 + 35 / 16 * β) (by linarith)
    have := (rpos (-1 + 23 / 16 * β)).le
    gcongr
  rw [h2, h3] at h1
  refine h1.trans ?_
  have hKO2 : 0 ≤ (2 / 9) * KO2 := le_trans (by positivity) hcK
  calc ((1 + κ) * c₃) * (G * R * N ^ (-1 + 23 / 16 * β)) ≤
        ((2 / 9) * KO2) * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β)) := by
        have : 0 ≤ (1 + κ) * c₃ := by positivity
        have := (rpos (-1 + 23 / 16 * β)).le
        exact mul_le_mul hcK h4 (by positivity) hKO2
    _ = _ := by ring

/-- Scalar step of the growing phase: the term with `σ N^(-2+7β/4) G` fits under `2/9` of the same
target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growPieceS (c₃ ClD κ cu N β G R σ KO2 : ℝ)
    (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G) (hR1 : 1 ≤ R)
    (hκ : 0 < κ) (hσ : 0 < σ) (hcu : 0 ≤ cu) (hσup : σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2))
    (hc₃0 : 0 ≤ c₃) (hClD : ClD ≤ N ^ (β / 16)) (hc : cu * c₃ * κ ≤ (2 / 9) * KO2) :
    c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (σ * N ^ (-2 + 7 / 4 * β) * G) ≤
      (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hGG2 : G ≤ G ^ 2 := (by nlinarith)
  have hsκκG : Real.sqrt κ * Real.sqrt (κ * G) ≤ κ * G := by
    rw [Real.sqrt_mul hκ.le, ← mul_assoc, Real.mul_self_sqrt hκ.le]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    rw [Real.sqrt_le_left hG0]; exact hGG2
  have h1 : c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (σ * N ^ (-2 + 7 / 4 * β) * G) ≤
      c₃ * N ^ (β / 16) * Real.sqrt κ * N ^ (1 - 5 / 8 * β) *
        ((cu * Real.sqrt (κ * G) * N ^ (β / 2)) * N ^ (-2 + 7 / 4 * β) * G) := by
    have := (rpos (1 - 5 / 8 * β)).le; have := (rpos (-2 + 7 / 4 * β)).le; have := hσ.le; gcongr
  have h2 : c₃ * N ^ (β / 16) * Real.sqrt κ * N ^ (1 - 5 / 8 * β) *
      ((cu * Real.sqrt (κ * G) * N ^ (β / 2)) * N ^ (-2 + 7 / 4 * β) * G) =
      (cu * c₃) * ((Real.sqrt κ * Real.sqrt (κ * G)) * G) *
        (N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β)) := by ring
  have h3 : N ^ (β / 16) * N ^ (1 - 5 / 8 * β) * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) =
      N ^ (-1 + 27 / 16 * β) := by rw [rp, rp, rp]; ring_nf
  rw [h2, h3] at h1
  refine h1.trans ?_
  have h5 : (cu * c₃) * ((Real.sqrt κ * Real.sqrt (κ * G)) * G) * N ^ (-1 + 27 / 16 * β) ≤
      (cu * c₃) * ((κ * G) * G) * N ^ (-1 + 35 / 16 * β) := by
    have := rle (-1 + 27 / 16 * β) (-1 + 35 / 16 * β) (by linarith)
    have := (rpos (-1 + 27 / 16 * β)).le
    have : 0 ≤ cu * c₃ := by positivity
    have : 0 ≤ Real.sqrt κ * Real.sqrt (κ * G) * G := by positivity
    gcongr
  refine h5.trans ?_
  have hKO2 : 0 ≤ (2 / 9) * KO2 := le_trans (by positivity) hc
  calc (cu * c₃) * ((κ * G) * G) * N ^ (-1 + 35 / 16 * β) =
        (cu * c₃ * κ) * (G ^ 2 * 1 * N ^ (-1 + 35 / 16 * β)) := by ring
    _ ≤ ((2 / 9) * KO2) * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β)) := by
        have := (rpos (-1 + 35 / 16 * β)).le
        have h6 : G ^ 2 * 1 * N ^ (-1 + 35 / 16 * β) ≤
            G ^ 2 * R * N ^ (-1 + 35 / 16 * β) := by gcongr
        exact mul_le_mul hc h6 (by positivity) hKO2
    _ = _ := by ring

/-- Scalar step of the growing phase: the term with `(N^(-2+2β) G + Sz) N^(1-13β/8)` fits under
`2/3` of the same target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_growPieceD
    (A c₂ c₃ ClD κ cu N β G E σ R Sz Kn₀ KO2 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hR1 : 1 ≤ R)
    (hκ : 0 < κ) (hσ : 0 < σ) (hcu : 0 ≤ cu) (hσup : σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2))
    (hE : 1 ≤ E) (hER : E ≤ R) (hK0 : 0 ≤ Kn₀) (hc₂0 : 0 ≤ c₂) (hA0 : 0 ≤ A) (hClD0 : 0 ≤ ClD)
    (hClD : ClD ≤ N ^ (β / 16))
    (hSz : Sz ≤ Kn₀ * ((E * N ^ (-2 + 2 * β) * G + σ * N ^ (-2 + 7 / 4 * β) * G) +
      R * N ^ (-2 + 11 / 4 * β) * G ^ 2))
    (hc₃ : c₃ = A * c₂ * (1 + Kn₀)) (hKc₃ : 100 * ((1 + κ) * (1 + cu) * c₃) ≤ KO2) :
    A * (ClD * c₂ * ((N ^ (-2 + 2 * β) * G + Sz) * N ^ (1 - 13 / 8 * β)) *
      (Real.sqrt κ * N * N ^ (-1 + β))) ≤
      (2 / 3) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  have hKO2 : 0 ≤ KO2 := le_trans (by positivity) hKc₃
  have hN1β : N * N ^ (-1 + β) = N ^ β := by
    rw [show N * N ^ (-1 + β) = N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], rp]; ring_nf
  have hνθ : Real.sqrt κ * N * N ^ (-1 + β) = Real.sqrt κ * N ^ β := by rw [mul_assoc, hN1β]
  set TE : ℝ := E * N ^ (-2 + 2 * β) * G with hTE
  set Tσ : ℝ := σ * N ^ (-2 + 7 / 4 * β) * G with hTσ
  set Tg : ℝ := R * N ^ (-2 + 11 / 4 * β) * G ^ 2 with hTg
  have hTE0 : 0 ≤ TE := by rw [hTE]; have := (rpos (-2 + 2 * β)).le; positivity
  have hTσ0 : 0 ≤ Tσ := by rw [hTσ]; have := (rpos (-2 + 7 / 4 * β)).le; have := hσ.le; positivity
  have hTg0 : 0 ≤ Tg := by rw [hTg]; have := (rpos (-2 + 11 / 4 * β)).le; positivity
  have hδle : N ^ (-2 + 2 * β) * G + Sz ≤ (1 + Kn₀) * (TE + Tσ + Tg) := by
    have hρE : N ^ (-2 + 2 * β) * G ≤ TE := by
      rw [hTE]
      have h0 : 0 ≤ N ^ (-2 + 2 * β) * G := by have := (rpos (-2 + 2 * β)).le; positivity
      calc N ^ (-2 + 2 * β) * G = 1 * (N ^ (-2 + 2 * β) * G) := (one_mul _).symm
        _ ≤ E * (N ^ (-2 + 2 * β) * G) := mul_le_mul_of_nonneg_right hE h0
        _ = _ := by ring
    have : 0 ≤ Kn₀ * (TE + Tσ + Tg) := by positivity
    have : TE ≤ (1 + Kn₀) * TE := by nlinarith [hTE0, hK0]
    linarith
  have hpre : A * (ClD * c₂ * ((N ^ (-2 + 2 * β) * G + Sz) * N ^ (1 - 13 / 8 * β)) *
      (Real.sqrt κ * N * N ^ (-1 + β))) ≤
      c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (TE + Tσ + Tg) := by
    rw [hνθ, hc₃]
    have h15 : N ^ (1 - 13 / 8 * β) * N ^ β = N ^ (1 - 5 / 8 * β) := by rw [rp]; ring_nf
    have h0 : 0 ≤ ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β) := by positivity
    calc A * (ClD * c₂ * ((N ^ (-2 + 2 * β) * G + Sz) * N ^ (1 - 13 / 8 * β)) *
        (Real.sqrt κ * N ^ β))
        = A * ((ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β)) *
          (N ^ (-2 + 2 * β) * G + Sz)) := by ring
      _ ≤ A * ((ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β)) *
          ((1 + Kn₀) * (TE + Tσ + Tg))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδle h0) hA0
      _ = A * c₂ * (1 + Kn₀) * ClD * Real.sqrt κ * (N ^ (1 - 13 / 8 * β) * N ^ β) *
          (TE + Tσ + Tg) := by ring
      _ = _ := by rw [h15]
  refine hpre.trans ?_
  have hcK : (1 + κ) * c₃ ≤ (2 / 9) * KO2 := by
    have h1 : (1 + κ) * c₃ ≤ (1 + κ) * (1 + cu) * c₃ := by
      have h0 : 0 ≤ (1 + κ) * c₃ := by positivity
      calc (1 + κ) * c₃ = (1 + κ) * c₃ * 1 := (mul_one _).symm
        _ ≤ (1 + κ) * c₃ * (1 + cu) := mul_le_mul_of_nonneg_left (by linarith) h0
        _ = (1 + κ) * (1 + cu) * c₃ := by ring
    linarith [hKc₃, h1]
  have hc : cu * c₃ * κ ≤ (2 / 9) * KO2 := by
    have h1 : cu * c₃ * κ ≤ (1 + κ) * (1 + cu) * c₃ := by
      calc cu * c₃ * κ = cu * κ * c₃ := by ring
        _ ≤ (1 + cu) * (1 + κ) * c₃ := by
            refine mul_le_mul_of_nonneg_right ?_ hc₃0
            exact mul_le_mul (by linarith) (by linarith) hκ.le (by linarith)
        _ = (1 + κ) * (1 + cu) * c₃ := by ring
    linarith [hKc₃, h1]
  have he := nodeRelN_deriv_bound_s_cyl_7_aux_growPieceE c₃ ClD κ N β G R E KO2 hN hβ hG hκ hE
      hER hc₃0 hClD hcK
  have hs := nodeRelN_deriv_bound_s_cyl_7_aux_growPieceS c₃ ClD κ cu N β G R σ KO2 hN hβ hG hR1 hκ
      hσ hcu hσup hc₃0 hClD hc
  have hg := nodeRelN_deriv_bound_s_cyl_7_aux_growPieceG c₃ ClD κ N β G R KO2 hN hG hR0
      hκ hc₃0 hClD hcK
  rw [← hTE] at he; rw [← hTσ] at hs; rw [← hTg] at hg
  calc c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * (TE + Tσ + Tg)
      = c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * TE + c₃ * ClD * Real.sqrt κ * N ^
        (1 - 5 / 8 * β) * Tσ +
        c₃ * ClD * Real.sqrt κ * N ^ (1 - 5 / 8 * β) * Tg := by ring
    _ ≤ (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) +
        (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) +
        (2 / 9) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := add_le_add (add_le_add he hs) hg
    _ = (2 / 3) * (KO2 * (G ^ 2 * R * N ^ (-1 + 35 / 16 * β))) := by ring

/-- The own layer term in the growing phase is at most `N^(-1+23β/16) G²` times a power of the row
scale `R N^(3β/4)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnGrow (j i : ℕ) (hi : i ≤ j + 1)
    (N β G κ σ E R W Kb Kn₀ CS Cw Cϖ ClN ClD cu Sz : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ) (hσ : 0 < σ) (hE : 1 ≤ E)
    (hR1 : 1 ≤ R) (hER : E ≤ R)
    (hκG : κ ≤ G) (hcu : 0 ≤ cu) (hσup : σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2))
    (hKb : 1 ≤ Kb) (hKn₀ : 1 ≤ Kn₀) (hCS : 0 ≤ CS) (hCw : 0 ≤ Cw) (hCϖ : 0 ≤ Cϖ) (hW0 : 0 ≤ W)
    (hW : W ≤ Cϖ * R)
    (hClN0 : 0 ≤ ClN) (hClN : ClN ≤ N ^ (β / 16)) (hClD0 : 0 ≤ ClD) (hClD : ClD ≤ N ^ (β / 16))
    (hSz0 : 0 ≤ Sz) (hSz : Sz ≤
      Kn₀ * ((E * N ^ (-2 + 2 * β) * G + σ * N ^ (-2 + 7 / 4 * β) * G) +
        R * N ^ (-2 + 11 / 4 * β) * G ^ 2)) :
    Cw * (ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ) +
        ClD * (2 * (1 + 2 * Kn₀ * CS)) ^ (5 * j + 21) *
          ((N ^ (-2 + 2 * β) * G + Sz) * N ^ (1 - 13 / 8 * β)) * (Real.sqrt κ * N * N ^ (-1 + β))) *
      (W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1)) ^ i ≤
    ((1 + κ) * (1 + cu) * (Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + 2 * Kn₀ * CS)) ^
      (5 * j + 21) * (1 + Kn₀) + Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1)) * 100 + 1) *
      (N ^ (-1 + 23 / 16 * β) * G ^ 2) *
      (((1 + κ) * (1 + cu) * (Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + 2 * Kn₀ * CS)) ^
        (5 * j + 21) * (1 + Kn₀) + Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1)) * 100 + 1) *
        (R * N ^ (3 / 4 * β))) ^ (i + 1) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hK0 : 0 ≤ Kn₀ := zero_le_one.trans hKn₀
  have hc₂1 : 1 ≤ (2 * (1 + 2 * Kn₀ * CS)) ^ (5 * j + 21) := by
    refine one_le_pow₀ ?_; have := mul_nonneg (mul_nonneg zero_le_two hK0) hCS; linarith
  generalize hc₂g : (2 * (1 + 2 * Kn₀ * CS)) ^ (5 * j + 21) = c₂ at hc₂1 ⊢
  have hc₁1 : 1 ≤ Cϖ + Kb + Kn₀ + 1 := by linarith
  generalize hc₁g : Cϖ + Kb + Kn₀ + 1 = c₁ at hc₁1 ⊢
  have hc₂0 : 0 ≤ c₂ := zero_le_one.trans hc₂1
  have hA0 : 0 ≤ Cw * c₁ ^ (j + 1) := by positivity
  set c₃ : ℝ := Cw * c₁ ^ (j + 1) * c₂ * (1 + Kn₀) with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  set KO : ℝ := (1 + κ) * (1 + cu) * (c₃ + Cw * c₁ ^ (j + 1)) * 100 + 1 with hKO
  have hKO1 : 1 ≤ KO := by cas
  have hKO0 : 0 ≤ KO := zero_le_one.trans hKO1
  have hKOsq : KO ≤ KO ^ 2 := by
    calc KO = KO * 1 := (mul_one _).symm
      _ ≤ KO * KO := mul_le_mul_of_nonneg_left hKO1 hKO0
      _ = KO ^ 2 := (sq KO).symm
  have hbig : ∀ X : ℝ, 0 ≤ X → X ≤ c₃ + Cw * c₁ ^ (j + 1) →
      100 * ((1 + κ) * (1 + cu) * X) ≤ KO ^ 2 := by
    intro X _ hXle
    have h1 : 100 * ((1 + κ) * (1 + cu) * X) ≤ KO := by
      rw [hKO]
      have hP : 0 ≤ (1 + κ) * (1 + cu) := by positivity
      have := mul_le_mul_of_nonneg_left hXle hP
      linarith
    exact h1.trans hKOsq
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have r1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ N ^ a := fun a ha ↦ Real.one_le_rpow hN ha
  set Q : ℝ := R * N ^ (3 / 4 * β) with hQ
  have hQ1 : R ≤ Q := by rw [hQ]; exact le_mul_of_one_le_right hR0 (r1 _ (by positivity))
  have hQ0 : 0 ≤ Q := hR0.trans hQ1
  have hrate : W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1) ≤ c₁ * Q := by
    rw [← hc₁g]
    have : W ≤ Cϖ * Q := hW.trans (mul_le_mul_of_nonneg_left hQ1 hCϖ)
    have : Kb * (R * N ^ (3 / 4 * β)) = Kb * Q := by rw [hQ]
    have : (1 : ℝ) ≤ Q := hR1.trans hQ1
    have : Kn₀ * (R * N ^ (3 / 4 * β)) = Kn₀ * Q := by rw [hQ]
    have : 0 ≤ Kb * Q := mul_nonneg (zero_le_one.trans hKb) hQ0
    linarith
  have hrate0 : 0 ≤ W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1) := by
    positivity
  have hpowR : (W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1)) ^ i ≤
      c₁ ^ (j + 1) * Q ^ i := by
    calc (W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1)) ^ i ≤
          (c₁ * Q) ^ i := pow_le_pow_left₀ hrate0 hrate i
      _ = c₁ ^ i * Q ^ i := mul_pow _ _ _
      _ ≤ c₁ ^ (j + 1) * Q ^ i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₁1 hi) (pow_nonneg hQ0 _)
  set AN : ℝ := ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ) with hAN
  set δ₁ : ℝ := N ^ (-2 + 2 * β) * G + Sz with hδ₁
  set AD : ℝ := ClD * c₂ * (δ₁ * N ^ (1 - 13 / 8 * β)) * (Real.sqrt κ * N * N ^ (-1 + β)) with hAD
  set S : ℝ := N ^ (-1 + 23 / 16 * β) * G ^ 2 with hS
  have htarget : KO ^ 2 * S * Q * Q ^ i ≤ KO * S * (KO * Q) ^ (i + 1) := by
    have h1 : KO * Q ^ (i + 1) ≤ (KO * Q) ^ (i + 1) := by
      calc KO * Q ^ (i + 1) ≤ KO ^ (i + 1) * Q ^ (i + 1) := mul_le_mul_of_nonneg_right
            (le_self_pow₀ hKO1 (Nat.succ_ne_zero i)) (pow_nonneg hQ0 _)
        _ = (KO * Q) ^ (i + 1) := (mul_pow _ _ _).symm
    have h2 : KO ^ 2 * S * Q * Q ^ i = KO * S * (KO * Q ^ (i + 1)) := by rw [pow_succ]; ring
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine le_trans ?_ htarget
  have hstep : Cw * (AN + AD) *
      (W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1)) ^ i ≤
      (Cw * c₁ ^ (j + 1) * (AN + AD)) * Q ^ i := by
    have : 0 ≤ Cw * (AN + AD) := by positivity
    calc Cw * (AN + AD) * (W + (Kb * (R * N ^ (3 / 4 * β)) + Kn₀ * (R * N ^ (3 / 4 * β)) + 1)) ^ i ≤
          Cw * (AN + AD) * (c₁ ^ (j + 1) * Q ^ i) :=
          mul_le_mul_of_nonneg_left hpowR this
      _ = _ := by ring
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ0 _))
  have hSQ : S * Q = G ^ 2 * R * N ^ (-1 + 35 / 16 * β) := by
    rw [hS, hQ];
        calc N ^ (-1 + 23 / 16 * β) * G ^ 2 * (R * N ^ (3 / 4 * β)) =
              G ^ 2 * R * (N ^ (-1 + 23 / 16 * β) * N ^ (3 / 4 * β)) := by ring
      _ = _ := by rw [rp]; ring_nf
  have hpieceN : Cw * c₁ ^ (j + 1) * AN ≤ (1 / 3) * (KO ^ 2 * S * Q) := by
    rw [mul_assoc (KO ^ 2), hSQ, hAN]
    exact nodeRelN_deriv_bound_s_cyl_7_aux_growPieceN (Cw * c₁ ^ (j + 1)) ClN κ cu N β G R (KO ^ 2)
        hN hβ hG hR1 hκ hκG hcu hClN hA0
      (hbig _ hA0 (by linarith))
  have hpieceD : Cw * c₁ ^ (j + 1) * AD ≤ (2 / 3) * (KO ^ 2 * S * Q) := by
    rw [mul_assoc (KO ^ 2), hSQ, hAD, hδ₁]
    exact nodeRelN_deriv_bound_s_cyl_7_aux_growPieceD (Cw * c₁ ^ (j + 1)) c₂ c₃ ClD κ cu N β G E σ R
        Sz Kn₀ (KO ^ 2) hN hβ hG hR1 hκ hσ hcu hσup
      hE hER hK0 hc₂0 hA0 hClD0 hClD hSz (by rw [hc₃]) (hbig _ hc₃0 (by linarith))
  calc Cw * c₁ ^ (j + 1) * (AN + AD) = Cw * c₁ ^ (j + 1) * AN + Cw * c₁ ^ (j + 1) * AD := by ring
    _ ≤ (1 / 3) * (KO ^ 2 * S * Q) + (2 / 3) * (KO ^ 2 * S * Q) := add_le_add hpieceN hpieceD
    _ = KO ^ 2 * S * Q := by ring

/-- Growing phase of `nodeRelN_deriv_bound`: before `t_m` the time derivatives of `⟨ξ_m, nodeRel m⟩`
are at most `Kn SndNGrow (Kn (L + bbar √(κc Aflat4) + RndGrow))^j'`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_mainGrowth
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
  (hramp85 : ∀ (m : ℕ), 1 ≤ m → T.pl.slow (m - 1) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) ≤ 8 / 5)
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
  (KOg CT : ℝ) (hcu0 : 0 ≤ cu) (hrG0 : 0 ≤ rowG 18 (j + 1))
  (hKOg0 : 0 ≤ KOg) (hCT0' : 0 ≤ CT) (Kn : ℝ)
  (hKn_ge1 : Kn₁ ≤ Kn) (hKn0 : 0 ≤ Kn)
  (hKOg_le : KOg ≤ Kn / 3) (hCT_le : CT ≤ Kn / 3) (hKn3 : Kn / 3 ≤ Kn)
  (hKOgF :
    Fact
      (KOg =
        (1 + κc) * (1 + cu) *
              (Cw * (4 * (Cϖ + C0) + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + 2 * Kn₀ * CS)) ^
                          (5 * j + 21) * (1 + Kn₀) +
                Cw * (4 * (Cϖ + C0) + Kb + Kn₀ + 1) ^ (j + 1)) *
            100 +
          1))
  (hCTF :
    Fact
      (CT =
        Ct * (↑j + 2) * 40 ^ (j + 2) * rowG 18 (j + 1) * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
            ((1 + cu) * (1 + κc)) ^ (j + 1) +
          1))
  (m : ℕ) (hm : 1 ≤ m) (hcap : j ≤ (T.pl.P m).m0) (L : ℝ)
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
  (bbar bbarg : ℝ) (hbg0 : 0 ≤ bbarg)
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
  (htIn : T.pl.tIn m ≤ t) (htIn0 : 0 ≤ T.pl.tIn m) (hgrow : t < T.pl.t m) :
  |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m)) t| ≤
    Kn * SndNGrow Cg T m * (Kn * (L + bbarg * √(κc * T.pl.Aflat4 m) + RndGrow Cg T (j + 1) m)) ^
      j' := by
  have hRGdef : RndGrow Cg T (j + 1) m =
      Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := rfl
  rw [hRGdef]
  have hNpos : ∀ l, 0 < T.pl.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl
  have hpN : T.pl.N m = (T.pl.P m).N := ite_eq_right (by omega)
  have hβ := (T.pl.P m).β_pos
  rcases Nat.eq_zero_or_pos j' with rfl | hj1
  · have h0 := ((hNRN m hm (by omega) 0 (Nat.zero_le _) hj'cap t ht htIn).2 hgrow)
    simp only [pow_zero, mul_one] at h0 ⊢
    refine h0.trans (mul_le_mul_of_nonneg_right hKn_ge1 ?_)
    exact mul_nonneg (Real.rpow_nonneg (hNpos m).le _) (sq_nonneg _)
  · set kφ : ℕ := max (m - 1) 1 with hkφ
    have hkφ1 : 1 ≤ kφ := le_max_right _ _
    have hmkφ : m ≤ kφ + 1 := by omega
    set τ' : ℝ := T.pl.t m with hτ'
    have hτ'I : τ' ∈ T.pl.I m := ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
    have hτ'T : τ' < T.pl.Tstar := hSF.t_lt _
    have htIn_lt : T.pl.tIn m < τ' := lt_of_le_of_lt htIn hgrow
    have hτ'φ : τ' ≤ T.pl.t (kφ + 1) := hSF.t_strictMono.monotone (by omega)
    obtain ⟨R, hKin, hAmp, K₃, hRH3, hGl3, -⟩ := (hT.older m hm τ' hτ'I m hm le_rfl).2.2.1
    obtain ⟨K₄, hK₄P, -, -, -, hRH, hGl, hNP⟩ :=
      timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₃ (T.pl.N (m - 1))
        (Cr (T.pl.P m).β) hRH3 hGl3
    have hBg1 : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ (j + 1) L :=
      hlic.2 m le_rfl τ' hτ'I R K₄ hKin hRH hAmp hGl hNP
    have hBg0 : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ j L :=
      Layer.bgTimeDataRing_mono hBg1 (Nat.le_succ _)
    have hNL : T.pl.N (m - 1) ≤ L := hNP.trans hBg1.planar.P_le
    have hL0 : 0 ≤ L := (hNpos _).le.trans hNL
    have hLb0g : 0 ≤ L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m) :=
      add_nonneg hL0 (mul_nonneg hbg0 (Real.sqrt_nonneg _))
    have hN1 : 1 ≤ T.pl.N m := by
      rw [hpN]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
    have hG1 : 1 ≤ T.gaugeL Cg m := by
      change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold Layer.LayerParams.gauge
      refine Real.one_le_rpow ?_ (hΘ.cg _ hβ).le
      exact hRH.gauge.one_le_log_N
    set t₁ : ℝ := T.pl.tIn m + (T.pl.N (m - 1))⁻¹ with ht₁
    set b' : ℝ := if t₁ ≤ t then (t + τ') / 2 else (t + t₁) / 2 with hb'
    have ht₁τ : t₁ ≤ τ' := (hT.state m hm).1.ramp_end m hm le_rfl
    obtain ⟨htb', hb'τ⟩ : t < b' ∧ b' < τ' := by
      rw [hb']; split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith [not_le.mp h]
    have hb't₁ : ¬ t₁ ≤ t → b' ≤ t₁ := fun h ↦ by
      rw [hb', ite_eq_right h]; linarith [not_le.mp h]
    have hb'T : b' < T.pl.Tstar := hb'τ.trans hτ'T
    set RG : ℝ := Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) with hRG
    have hRGeq : RndGrow Cg T (j + 1) m = RG := by rw [hRG]; exact hRGdef
    have hRndnn : 0 ≤ Rnd Cg T (j + 1) m :=
      zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm)
    have hRG_ge : Rnd Cg T (j + 1) m ≤ RG := by
      rw [hRG]; exact le_mul_of_one_le_right hRndnn (Real.one_le_rpow hN1 (by positivity))
    have hRG0 : 0 ≤ RG := hRndnn.trans hRG_ge
    have henvU0 : 0 ≤ envU Cg T (j + 1) m := by
      unfold envU
      have hK : 0 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hN1) _))
          (pow_nonneg (hNpos _).le 3)
    have hσ0 : 0 ≤ T.pl.sigmaFlat m := (hcur m).2.2.le
    have hK0 : 0 ≤ Kn₀ := zero_le_one.trans hKn₀
    have hSndnn : 0 ≤ Snd Cg T (j + 1) m := by unfold Snd; positivity
    have hSndGnn : 0 ≤ SndGrow Cg T (j + 1) m := by unfold SndGrow; positivity
    set Sz : ℝ := Kn₀ * (Snd Cg T (j + 1) m + SndGrow Cg T (j + 1) m) with hSz
    have hSz0 : 0 ≤ Sz := by positivity
    have hdI : ∀ j'', 1 ≤ j'' → j'' ≤ j + 1 → ∀ u ∈ Icc t τ',
        ‖iteratedDerivWithin j'' (T.nodeRel m) (Ici (T.pl.tIn m)) u‖ ≤
          Sz * (Kn₀ * RG) ^ (j'' - 1) := by
      intro j'' h1 h2 u hu
      have hrow := hNR m hm j'' h1 (by omega) (by change j'' ≤ (T.pl.P m).m0 + 2; omega) u
        ⟨(htIn0.trans htIn).trans hu.1, lt_of_le_of_lt hu.2 hτ'T⟩ (htIn.trans hu.1)
      rw [hRGeq] at hrow
      have hpow : (Kn₀ * Rnd Cg T (j + 1) m) ^ (j'' - 1) ≤ (Kn₀ * RG) ^ (j'' - 1) :=
        pow_le_pow_left₀ (mul_nonneg hK0 hRndnn) (mul_le_mul_of_nonneg_left hRG_ge hK0) _
      have hP0 : 0 ≤ (Kn₀ * RG) ^ (j'' - 1) := pow_nonneg (mul_nonneg hK0 hRG0) _
      rcases lt_or_ge u (T.pl.t m) with hu' | hu'
      · refine (hrow.2 hu').trans (mul_le_mul_of_nonneg_right ?_ hP0)
        rw [hSz]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hSndnn) hK0
      · refine (hrow.1 hu').trans ?_
        calc Kn₀ * Snd Cg T (j + 1) m * (Kn₀ * Rnd Cg T (j + 1) m) ^ (j'' - 1)
            ≤ Kn₀ * Snd Cg T (j + 1) m * (Kn₀ * RG) ^ (j'' - 1) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hK0 hSndnn)
          _ ≤ Sz * (Kn₀ * RG) ^ (j'' - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hP0
            rw [hSz]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hSndGnn) hK0
    have hTayW := hTay NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm hcap τ' ⟨htIn_lt, hτ'T⟩ R hKin K₄ hRH L
        hBg1 t b' htb' htIn hb'τ.le Sz (Kn₀ * RG) hSz0 (mul_nonneg hK0 hRG0)
        (fun j'' h1 h2 u hu ↦ hdI j'' h1 h2 u ⟨hu.1, hu.2.trans hb'τ.le⟩) (hbox m hm)
    set ρ : ℝ := T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m with hρ
    set δ₁ : ℝ := ρ + Sz with hδ₁
    set Cδ : ℝ := 1 + 2 * Kn₀ * CS with hCδ
    set Lg : ℝ := Kb * (L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m) + RG) +
        Kn₀ * (L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m) + RG) + 1 with hLg
    have hLg1 : 1 ≤ Lg := by
      rw [hLg]; exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (zero_le_one.trans hKb)
        (add_nonneg hLb0g hRG0)) (mul_nonneg hK0 (add_nonneg hLb0g hRG0)))
    have hρ0 : 0 ≤ ρ :=
      (norm_nonneg _).trans (nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htIn, ht.2⟩)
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
    have hsN := nodeNormalRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right _ _) χ₀ hχ
    have hsD := dispValRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)
    have hCN1 := hsN.1
    have hCD1 := hsD.1
    have hlog : 0 ≤ Real.log (T.pl.P m).N := Real.log_nonneg (hpN ▸ hN1)
    have hOwnW : Layer.FunTimeRows (Icc t b') (fun s ↦
        T.cwt m s * inner ℝ (T.pl.xi m s) (T.pl.uL m s 0)) (j + 1)
        (fun a ↦ Cw * (AN + AD) * (|4 * T.pl.varpiS (m - 1)| + Lg) ^ a) := by
      by_cases hrt : t₁ ≤ t
      · have hσeq : (T.nbg m τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) :=
          (nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' ⟨htIn_lt, hτ'T⟩).2.1
        have hLLg : L + bbarg * (T.nbg m τ').sigma κc ≤ Lg := by
          rw [hσeq, hLg, hKbeq]
          linarith only [hRG0, mul_nonneg hK0 (add_nonneg hLb0g hRG0)]
        have hCδ1 : 1 ≤ Cδ := by
          rw [hCδ]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hK0) hCS0)
        have hδ1C : δ₁ ≤ Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
            (T.pl.P m).gauge (max (Cg (T.pl.P m).β) 0)) := by
          rw [max_eq_left (hΘ.cg _ hβ).le, ← hpN]
          have h1 : ρ ≤ T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
              (T.pl.P m).gauge (Cg (T.pl.P m).β) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (zero_le_one.trans hG1)
          have h4 := mul_le_mul_of_nonneg_left (add_le_add (hS4' m hm).1 (hS4' m hm).2) hK0
          rw [hδ₁, hCδ, hSz]; linarith only [h1, h4]
        have hρδ : ρ ≤ δ₁ := by rw [hδ₁]; linarith
        have hnode : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) :=
          (hΘ.node m).sub (hΘ.xc.mono fun s hs ↦ ⟨htIn0.trans hs.1, hs.2⟩)
        have hdrowsO := nodeRelN_deriv_bound_s_cyl_7_aux_dBddV T m hgrow htIn hτ'T hnode (j + 1) Sz
            (Kn₀ * RG) ρ δ₁ Lg (mul_nonneg hK0 hRG0) hLg1
            (by rw [hLg]; linarith only [mul_nonneg (zero_le_one.trans hKb) (add_nonneg hLb0g hRG0),
                  mul_nonneg hK0 hLb0g]) hρδ
            (by rw [hδ₁]; exact (le_add_of_nonneg_left hρ0).trans
                 (le_mul_of_one_le_right (add_nonneg hρ0 hSz0) hLg1)) hdI
            (fun u hu ↦ nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm u ⟨htIn.trans hu.1,
              lt_of_le_of_lt hu.2 hτ'T⟩)
        have hampO : ∀ a ≤ j, ∀ s ∈ Icc t τ',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t τ') s‖ ≤
            bbarg * L ^ a := by
          have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hpN]; exact hT.thresholds m hm
          obtain ⟨_, _, -, -, hkin⟩ := Layer.nthrRatesRing_kin g K hK Pr (T.pl.P m).β
            (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
          have hsm := (hkin (T.pl.P m) rfl ((hΘ.rateR _ hβ).trans hthr) R K₄ (T.pl.N (m - 1)) hRH
            hAmp j L hBg0).2.1
          intro a ha s hs
          have hsm1 : ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ τ') :=
            hsm.mono (Icc_subset_Icc (by
              change T.pl.tIn m ≤ t₁; linarith [inv_nonneg.mpr (hNpos (m - 1)).le]) le_rfl)
          rw [(Layer.funTimeRows_restrict hgrow hrt le_rfl _ hsm1).2.1 a s hs]
          exact hampG m le_rfl τ' hτ'I R K₄ hKin hRH hAmp hGl hNP a (by omega) s
              ⟨hrt.trans hs.1, hs.2⟩
        have hOwn := nodeRelN_deriv_bound_s_cyl_7_aux_ownT NStar Cr Cg K hK χ₀ hχ η T hT hΘ j m hm
            hcap (hthrN m hm) (hthrD m hm) τ' ⟨htIn_lt, hτ'T⟩ (m + 1) (by omega) (by omega)
            (hSF.t_strictMono.monotone (by omega)) R hKin K₄ hRH hAmp L hBg0 hNL (hNpos _) t bbarg
            hrt hgrow hbg0 hampO Lg hLg1 hLLg δ₁ Cδ hCδ1 hδ1C hρδ (hbox m hm) hdrowsO Cw _ hCw0
            (abs_nonneg _) (hcwt T m hgrow)
        exact (Layer.funTimeRows_restrict htb' le_rfl hb'τ.le _ hOwn.1).2.2 _ _ hOwn
      · have hzero : EqOn (fun s ↦ T.cwt m s * inner ℝ (T.pl.xi m s) (T.pl.uL m s 0))
            (fun _ ↦ (0 : ℝ)) (Icc t b') := by
          intro s hs
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have : T.cwt (m' + 1) s = 0 := by
            rw [Tower.TowerData.cwt_succ_eq]
            have hsm : T.pl.slow m' s ≤ T.pl.slow m' t₁ := by
              have e : ∀ u, T.pl.slow m' u = T.pl.varpiS m' * (u - T.pl.manStart (m' + 1)) :=
                fun u ↦ rfl
              rw [e, e]
              exact mul_le_mul_of_nonneg_left (by linarith [hs.2, hb't₁ hrt]) (hcur m').2.1.le
            have h85 : T.pl.slow m' t₁ ≤ 8 / 5 := by
              rw [ht₁]; simpa using hramp85 (m' + 1) hm
            exact T.chiK_eq_zero_of_slow_le m' s (hsm.trans h85)
          simp [this]
        refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨contDiffOn_const, fun i _ s _ ↦ ?_⟩ hzero
        have hNPm : 0 < (T.pl.P m).N := hpN ▸ hNpos m
        have hθ : 0 ≤ (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos.le
        have hκ : 0 ≤ κc := hT.kpos.le
        rw [iteratedDerivWithin_const, ite_self, norm_zero]; positivity
    set Ξ : ℝ := T.pl.N m * Layer.rowG 18 (j + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) with hΞ
    set cT : ℕ → ℝ := fun i ↦
        Ct * (∑ q ∈ Finset.range (j + 2), (40 * K₄.P ^ 3) ^ (q + 1)) * Ξ * ρ ^ 2 *
        (L + (1 + L + Kn₀ * RG + Sz / ρ)) ^ i with hcT
    set cAll : ℕ → ℕ → ℝ := fun l i ↦
        if l = m then Cw * (AN + AD) * (|4 * T.pl.varpiS (m - 1)| + Lg) ^ i else 0 with hcAll
    have hSl : ∀ l ∈ Finset.Ico m (kφ + 2), Layer.FunTimeRows (Icc t b')
        (fun s ↦ if T.pl.tIn l ≤ s then T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0) else 0)
          (j + 1) (cAll l) := by
      intro l hl
      obtain ⟨hml, hlk⟩ := Finset.mem_Ico.mp hl
      by_cases hlm : l = m
      · subst hlm
        refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨hOwnW.1, fun i hi s hs ↦
          (hOwnW.2 i hi s hs).trans_eq (by simp only [hcAll, ite_true])⟩ fun s hs ↦ ?_
        exact ite_eq_left (htIn.trans hs.1)
      · have hguard : ∀ s ∈ Icc t b', ¬ T.pl.tIn l ≤ s := fun s hs h ↦ by
          have : T.pl.t m ≤ T.pl.tIn l := hSF.t_strictMono.monotone (by change m ≤ l - 1; omega)
          linarith [hs.2]
        refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨contDiffOn_const, fun i _ s _ ↦ ?_⟩
          fun s hs ↦ ite_eq_right (hguard s hs)
        rw [iteratedDerivWithin_const]; simp [hcAll, ite_eq_right hlm]
    have hSm := nodeRelN_deriv_bound_s_cyl_7_aux_rowsSum htb' (Finset.Ico m (kφ + 2)) _
        (j + 1) cAll hSl
    set Tay : ℝ → ℝ := fun s ↦ inner ℝ (T.pl.xi m s)
        ((T.nbg m τ').U s (-T.nodeRel m s) - (T.nbg m τ').U s 0 -
          fderiv ℝ ((T.nbg m τ').U s) 0 (-T.nodeRel m s)) with hTayDef
    set Sm : ℝ → ℝ := fun s ↦ ∑ l ∈ Finset.Ico m (kφ + 2),
        (if T.pl.tIn l ≤
          s then T.cwt l s * inner ℝ (T.pl.xi m s) (T.pl.uL l s 0) else 0) with hSmDef
    set G : ℝ → ℝ := fun s ↦ -Tay s - Sm s with hGdef
    have hT1 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hTayW hTayW (-1)).2
    have hS1 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hSm hSm (-1)).2
    have hG0 := (Layer.funTimeRows_add_smul htb' _ _ (j + 1) _ _ hT1 hS1 1).1
    have hG : Layer.FunTimeRows (Icc t b') G (j + 1) (fun i ↦
        cT i + ∑ l ∈ Finset.Ico m (kφ + 2), cAll l i) := by
      refine nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr ⟨hG0.1, fun i hi s hs ↦
          (hG0.2 i hi s hs).trans (le_of_eq ?_)⟩ ?_
      · simp only [abs_neg, abs_one, one_mul, hcT]
      · intro s _; simp only [hGdef, hTayDef, hSmDef, smul_eq_mul]; ring
    have hder : ∀ s ∈ Icc t b', HasDerivWithinAt (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (G s) (Ici (T.pl.tIn m)) s := by
      intro s hs
      have hsE : s ∈ Ico (T.pl.tIn m) T.pl.Tstar := ⟨htIn.trans hs.1, lt_of_le_of_lt hs.2 hb'T⟩
      have h1 := nodeRelN_deriv_bound_s_cyl_7_aux_phiDeriv NStar Cr Cg K hK χ₀ hχ η T hT kφ
          hkφ1 m hm hmkφ s ⟨htIn.trans hs.1, lt_of_lt_of_le (lt_of_le_of_lt hs.2 hb'τ) hτ'φ⟩
      rwa [nodeRelN_deriv_bound_s_cyl_7_aux_phiValue NStar Cr Cg K hK χ₀ hχ η T hT hΘ kφ m hm τ' s
          hsE (hs.2.trans hb'τ.le) hmkφ] at h1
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
    obtain ⟨_, hgCrG, -⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ
        η T hT hΘ.nreg hΘ.crle hΘ.cg m hm
    obtain ⟨-, -, hβ80, hjβ, -, -, -, hσup, _, hEj8, hψ0, _, hσlo⟩ :=
      nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ
        j m hm hcap (hRH.gauge.gammaStar.trans hgCrG)
    obtain ⟨hE1, -⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg (j + 1) m hm
      (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg (j + 1) (T.pl.P m).β)
    obtain ⟨_, hGpow4j⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg j m hm
      (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg j (T.pl.P m).β)
    have hκG' : κc ≤ T.gaugeL Cg m := le_trans hRH.gauge.kappa.2.1 hgCrG
    set G : ℝ := T.gaugeL Cg m
    set Rr : ℝ := (L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m)) * T.pl.N m ^
        (-(3 / 4 * (T.pl.P m).β)) + Rnd Cg T (j + 1) m with hRr
    set E : ℝ := envU Cg T (j + 1) m with hEdef
    have hN0' : 0 < T.pl.N m := hNpos m
    have hRQ : Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) =
        L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m) + RG := by
      rw [hRr, hRG, add_mul, mul_assoc, ← Real.rpow_add hN0',
        show -(3 / 4 * (T.pl.P m).β) + 3 / 4 * (T.pl.P m).β = 0 by ring, Real.rpow_zero, mul_one]
    change cT i + ∑ l ∈ Finset.Ico m (kφ + 2), cAll l i ≤
      Kn * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
        (Kn * (L + bbarg * Real.sqrt (κc * T.pl.Aflat4 m) + RG)) ^ (i + 1)
    rw [← hRQ, Finset.sum_eq_sum_Ico_succ_bot (by omega : m < kφ + 2)]
    have hRndLe : Rnd Cg T (j + 1) m ≤ Rr := by
      rw [hRr]; exact le_add_of_nonneg_left (mul_nonneg hLb0g (Real.rpow_pos_of_pos hN0' _).le)
    have hER : E ≤ Rr := by
      refine le_trans ?_ hRndLe
      rw [hEdef]; unfold Rnd; exact le_add_of_nonneg_right (mul_nonneg hψ0 hσ0)
    have hR1 : 1 ≤ Rr := (one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm).trans hRndLe
    have hG4N : G ^ 4 ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := (hGpow4j 4 le_rfl).trans hEj8
    have hκG : 1 ≤ κc * G :=
      ((inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le (K₄.P_one.trans hRH.gauge.P))).mp
        hRH.gauge.kappa.2.2).trans (mul_le_mul_of_nonneg_left hgCrG hT.kpos.le)
    have hClN := (hsN.2 (T.pl.P m) rfl (hthrN m hm)).1
    have hClD := (hsD.2 (T.pl.P m) rfl (hthrD m hm)).1
    rw [← hpN] at hClN hClD hlog
    have hW : |4 * T.pl.varpiS (m - 1)| ≤ (4 * (Cϖ + C0)) * Rr := by
      rw [abs_of_pos (by linarith [(hcur (m - 1)).2.1])]
      linarith [hϖall m hm, mul_le_mul_of_nonneg_left hRndLe (add_nonneg hCϖ0 hC00)]
    have hκ := hT.kpos
    have hσpos : 0 < T.pl.sigmaFlat m := (hcur m).2.2
    have hKP1 : 1 ≤ K₄.P := K₄.P_one
    have hPG : K₄.P ≤ G := by rw [hK₄P]; exact hgCrG
    have hLKb : L ≤ Kb * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := by
      rw [hKbeq, one_mul, hRQ]
      linarith only [hRG0, mul_nonneg hbg0 (Real.sqrt_nonneg (κc * T.pl.Aflat4 m))]
    have hRGle : RG ≤ Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by rw [hRQ]; linarith only [hLb0g]
    have hRt : Kn₀ * RG ≤ Kn₀ * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) :=
      mul_le_mul_of_nonneg_left hRGle hK0
    have hSndE : Snd Cg T (j + 1) m = E * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * G := rfl
    have hSGle : SndGrow Cg T (j + 1) m ≤ Rr * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * G ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRndLe
        (Real.rpow_pos_of_pos hN0' _).le) (pow_nonneg (zero_le_one.trans hG1) 2)
    have hQ0 : 0 ≤ Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) :=
      mul_nonneg (zero_le_one.trans hR1) (Real.rpow_pos_of_pos hN0' _).le
    have hX0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G :=
      mul_nonneg (Real.rpow_pos_of_pos hN0' _).le (zero_le_one.trans hG1)
    have hSz2 : Sz ≤ 2 * Kn₀ * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G) *
        (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * G + T.pl.sigmaFlat m) := by
      have hQ : E ≤ Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * G :=
        (hER.trans (le_mul_of_one_le_right (zero_le_one.trans hR1)
          (Real.one_le_rpow hN1 (by positivity)))).trans (le_mul_of_one_le_right hQ0 hG1)
      have hN74 : T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hN58 : T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) =
          T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := by
        rw [← Real.rpow_add hN0']; ring_nf
      rw [hN58] at hSGle
      have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hQ hX0)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN74 (zero_le_one.trans hG1))
          hσ0)) hK0
      rw [hSz, hSndE]
      linarith [mul_le_mul_of_nonneg_left hSGle hK0, mul_nonneg (mul_nonneg hK0 hX0) hσ0]
    have hSz3 : Sz ≤ Kn₀ * ((E * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G + T.pl.sigmaFlat m *
        T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * G) +
        Rr * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * G ^ 2) := by
      rw [hSz, hSndE]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSGle) hK0
    have hGpow : G ^ (5 * j + 11) ≤ T.pl.N m ^ (1 / 2 : ℝ) := calc
      G ^ (5 * j + 11) ≤ (G ^ 4) ^ (2 * j + 3) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hG1 (by omega)
      _ ≤ (T.pl.N m ^ ((T.pl.P m).β / 8)) ^ (2 * j + 3) := by gcongr
      _ = T.pl.N m ^ ((T.pl.P m).β / 8 * (2 * j + 3 : ℕ)) :=
        (Real.rpow_mul_natCast (zero_le_one.trans hN1) _ _).symm
      _ ≤ T.pl.N m ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [hjβ, hβ80, hβ])
    have hS0 : 0 ≤ T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2 :=
      mul_nonneg (Real.rpow_pos_of_pos hN0' _).le (pow_nonneg (zero_le_one.trans hG1) 2)
    have hTg :=
      (nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylor j i hi (T.pl.N m) (T.pl.P m).β G K₄.P
        (Layer.rowG 18 (j + 1)) Ct κc (T.pl.sigmaFlat m) Rr L (Kn₀ * RG) Sz Kb Kn₀ cu hN1 hβ hβ80
        hjβ hKP1 hPG hrG0 hCt0 hκ hκG hσpos hcu0 (by rw [hcu]; exact hσup) hR1 hL0 hLKb hKb
        hKn₀ (mul_nonneg hK0 hRG0) hRt hSz0 hSz2 hGpow hσlo).2
    have hcT_eq : cT i = Ct * (∑ q ∈ Finset.range (j + 2), (40 * K₄.P ^ 3) ^ (q + 1)) *
        (T.pl.N m * Layer.rowG 18 (j + 1) * K₄.P) *
        (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G) ^ 2 *
          (L + (1 + L + Kn₀ * RG + Sz / (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * G))) ^ i := by
      cas
    rw [← hcT_eq, ← hCTF.out] at hTg
    have hT1 : cT i ≤ (Kn / 3) * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
        ((Kn / 3) * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (i + 1) :=
      hTg.trans (nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe _ _ _ _ _ hCT0' hCT_le hS0 hQ0)
    have hθ : (T.pl.P m).thetaPark = (T.pl.P m).N ^ (-1 + (T.pl.P m).β) := rfl
    have hP2' := nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnGrow j i hi (T.pl.N m) (T.pl.P m).β G κc
        (T.pl.sigmaFlat m) E Rr (|4 * T.pl.varpiS (m - 1)|) Kb Kn₀ CS Cw (4 * (Cϖ + C0)) _ _ cu Sz
        hN1 hβ hG1 hκ hσpos hE1 hR1 hER hκG' hcu0 (by rw [hcu]; exact hσup) hKb hKn₀ hCS0 hCw0
        (by positivity) (abs_nonneg _) hW (by positivity) hClN (by positivity) hClD hSz0 hSz3
    rw [← hKOgF.out] at hP2'
    have hO1 : cAll m i ≤ (Kn / 3) * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
        ((Kn / 3) * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (i + 1) := by
      simp only [hcAll, ite_true]
      rw [hAN, hAD, hCδ, hδ₁, hρ, hθ, ← hpN, hLg, ← hRQ]
      exact hP2'.trans (nodeRelN_deriv_bound_s_cyl_7_aux_pieceLe _ _ _ _ _ hKOg0 hKOg_le hS0 hQ0)
    have hY0 : ∑ l ∈ Finset.Ico (m + 1) (kφ + 2), cAll l i = 0 := by cas
    have hfin : (Kn / 3) * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
        ((Kn / 3) * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (i + 1) ≤
        (Kn / 3) * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
          (Kn * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (i + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (div_nonneg hKn0 (by norm_num)) hQ0)
        (mul_le_mul_of_nonneg_right hKn3 hQ0) _) (mul_nonneg (div_nonneg hKn0 (by norm_num)) hS0)
    have hA0 : 0 ≤ (Kn / 3) * (T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * G ^ 2) *
        (Kn * (Rr * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (i + 1) :=
      mul_nonneg (mul_nonneg (div_nonneg hKn0 (by norm_num)) hS0)
        (pow_nonneg (mul_nonneg hKn0 hQ0) _)
    rw [hY0, add_zero]
    exact (add_le_add (hT1.trans hfin) (hO1.trans hfin)).trans
      ((le_add_of_nonneg_right hA0).trans_eq (by ring))

/-- The component of the relative node position along `ξ_m` has graded time rows: after `t_m` with
the pinned scale `SndN` and before it with the growing scale `SndNGrow`, at rates
`L + bbar √(κc Aflat4) + Rnd` and `L + bbar' √(κc Aflat4) + RndGrow`. -/
theorem nodeRelN_deriv_bound (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hthrN : ∀ m, 1 ≤ m → NthrNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right _ _) χ₀ hχ ≤ (T.pl.P m).N)
    (hthrD : ∀ m, 1 ≤ m → NthrDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ (T.pl.P m).N)
    (hnodeRel : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 2 →
      j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T (j + 1) m) * (Kn * Rnd Cg T (j + 1) m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T (j + 1) m) * (Kn * RndGrow Cg T (j + 1) m) ^ (j' - 1)))
    (hS4 : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ m : ℕ, 1 ≤ m →
      Snd Cg T (j + 1) m ≤ CS *
        (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) ∧
      SndGrow Cg T (j + 1) m ≤ CS *
        (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)))
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hramp85 : ∀ m, 1 ≤ m → T.pl.slow (m - 1) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) ≤ 8 / 5) :
    ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ (m : ℕ), 1 ≤ m → j ≤ (T.pl.P m).m0 →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ (j + 1) L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ j + 1, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ j + 1, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
      ∀ j', j' ≤ j + 2 → j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
        (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
          (Ici (T.pl.tIn m)) t| ≤
          (Kn * SndN T m) *
            (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m)) ^ j') ∧
        (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
          (Ici (T.pl.tIn m)) t| ≤
          (Kn * SndNGrow Cg T m) * (Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
            RndGrow Cg T (j + 1) m)) ^ j') := by
  classical
  obtain ⟨Kb, hKbeq⟩ : ∃ Kb : ℝ, Kb = 1 := ⟨1, rfl⟩
  have hKb : 1 ≤ Kb := hKbeq.ge
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨Kn₀, hKn₀, hNR⟩ := hnodeRel
  obtain ⟨Kn₁, hKn₁, hNRN⟩ := hj.nodeRelN
  have hcur := (SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1
  obtain ⟨Kc, hKc, hsites⟩ := hj.sites
  obtain ⟨CS, hCS0, hS4'⟩ := hS4
  obtain ⟨Ct, hCt0, hTay⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_taylorT (g := g) (κc := κc)
      (Pr := Pr) (b := b) j
  obtain ⟨Cw, hCw0, hcwt⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_cwtRows (g := g) (κc := κc)
      (Pr := Pr) (j + 1)
  obtain ⟨Cϖ, hCϖ0, hϖ⟩ := varpiS_le_Rnd NStar Cr Cg K hK χ₀ hχ η T hT (j + 1)
  obtain ⟨C0, hC00, hC0⟩ := varpiS_zero_le_envU NStar Cr Cg K hK χ₀ hχ η T hT (j + 1)
  obtain ⟨Kσ, hKσ0, hKσ⟩ :=
    Snd_scale4_ring_aux_sigma_sharp NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle hΘ.cg
  have hϖall : ∀ m, 1 ≤ m → T.pl.varpiS (m - 1) ≤ (Cϖ + C0) * Rnd Cg T (j + 1) m := by
    intro m hm
    have hR1 : 1 ≤ Rnd Cg T (j + 1) m := one_le_Rnd NStar Cr Cg T hT hΘ.cg (j + 1) m hm
    have hER : envU Cg T (j + 1) m ≤ Rnd Cg T (j + 1) m := by
      unfold Rnd; have := mul_nonneg ((hcur m).1.le) ((hcur m).2.2.le); linarith
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      have h := hC0.trans (mul_le_mul_of_nonneg_left hER hC00)
      have : 0 ≤ Cϖ * Rnd Cg T (j + 1) 1 := mul_nonneg hCϖ0 (zero_le_one.trans hR1)
      simpa using (by linarith : T.pl.varpiS 0 ≤ (Cϖ + C0) * Rnd Cg T (j + 1) 1)
    · have h := hϖ (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h
      have : 0 ≤ C0 * Rnd Cg T (j + 1) m := mul_nonneg hC00 (zero_le_one.trans hR1)
      linarith
  obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, cu = Kσ / Real.sqrt κc := ⟨_, rfl⟩
  obtain ⟨KOp, hKOp⟩ : ∃ x : ℝ, x =
      20 * (Cw * ((4 * (Cϖ + C0)) + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + Kn₀ * CS)) ^
        (5 * j + 21) * (1 + Kn₀) +
      Cw * ((4 * (Cϖ + C0)) + Kb + Kn₀ + 1) ^ (j + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨KOg, hKOg⟩ : ∃ x : ℝ, x =
      ((1 + κc) * (1 + cu) * (Cw * ((4 * (Cϖ + C0)) + Kb + Kn₀ + 1) ^ (j + 1) *
        (2 * (1 + 2 * Kn₀ * CS)) ^ (5 * j + 21) * (1 + Kn₀) +
      Cw * ((4 * (Cϖ + C0)) + Kb + Kn₀ + 1) ^ (j + 1)) * 100 + 1) := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ x : ℝ, x = Ct * (j + 2) * 40 ^ (j + 2) * Layer.rowG 18 (j + 1) *
      (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) * ((1 + cu) * (1 + κc)) ^ (j + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨CY, hCY⟩ : ∃ x : ℝ, x =
      2 * Kc ^ 2 * ((1 + cu) * (1 + κc)) * (Kb + Kc * ((1 + cu) * (1 + κc))) ^ (j + 1) := ⟨_, rfl⟩
  obtain ⟨KYf, hKYf⟩ : ∃ x : ℝ, x = 2 * CY * Layer.rowG 18 (j + 1) + 1 := ⟨_, rfl⟩
  have hκ0 := hT.kpos.le
  have hcu0 : 0 ≤ cu := by rw [hcu]; exact div_nonneg hKσ0 (Real.sqrt_nonneg _)
  have hrG0 : 0 ≤ Layer.rowG 18 (j + 1) := by unfold Layer.rowG; positivity
  have hKOp0 : 0 ≤ KOp := by rw [hKOp]; positivity
  have hKOg0 : 0 ≤ KOg := by rw [hKOg]; positivity
  have hCT0' : 0 ≤ CT := by rw [hCT]; positivity
  have hCY0 : 0 ≤ CY := by rw [hCY]; positivity
  have hKYf0 : 0 ≤ KYf := by rw [hKYf]; positivity
  obtain ⟨Kn, hKnDef⟩ : ∃ x : ℝ, x = 3 * (KOp + KOg + CT + KYf) + Kn₁ + 1 := ⟨_, rfl⟩
  have hKn1 : 1 ≤ Kn := by rw [hKnDef]; linarith [zero_le_one.trans hKn₁]
  have hKn_ge1 : Kn₁ ≤ Kn := by rw [hKnDef]; linarith
  have hKn0 : 0 ≤ Kn := zero_le_one.trans hKn1
  have hKOp_le : KOp ≤ Kn / 3 := by rw [hKnDef]; linarith [zero_le_one.trans hKn₁]
  have hKOg_le : KOg ≤ Kn / 3 := by rw [hKnDef]; linarith [zero_le_one.trans hKn₁]
  have hCT_le : CT ≤ Kn / 3 := by rw [hKnDef]; linarith [zero_le_one.trans hKn₁]
  have hKYf_le : KYf ≤ Kn / 3 := by rw [hKnDef]; linarith [zero_le_one.trans hKn₁]
  have hKn3 : Kn / 3 ≤ Kn := by linarith
  have hKOpF := Fact.mk hKOp
  have hKOgF := Fact.mk hKOg
  have hCTF := Fact.mk hCT
  have hCYF := Fact.mk hCY
  have hKYfF := Fact.mk hKYf
  clear hKOp hKOg hCT hCY hKYf
  refine ⟨Kn, hKn1, ?_⟩
  intro m hm hcap L hlic bbar bbarg hb0 hbg0 hampR hampG j' hj' hj'cap t ht htIn
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨k, hk1, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
  have hkm : m - 1 ≤ k := by
    by_contra hc; push Not at hc
    have : T.pl.t (k + 1) ≤ T.pl.tIn m := hSF.t_strictMono.monotone (by change k + 1 ≤ m - 1; omega)
    linarith
  constructor
  · intro hpark
    exact nodeRelN_deriv_bound_s_cyl_7_aux_mainParked NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hthrN hthrD
        hbox Kb hKbeq hKb hSF Kn₀ hKn₀ hNR Kn₁ hNRN hcur Kc hKc hsites CS hCS0 hS4' Ct hCt0 hTay Cw
        hCw0 hcwt Cϖ hCϖ0 C0 hC00 Kσ hKσ hϖall cu hcu KOp CT CY KYf hcu0 hrG0 hKOp0 hCT0' hCY0
        hKYf0 Kn hKn1 hKn_ge1 hKOp_le hCT_le hKYf_le hKn3 hKOpF hCTF hCYF hKYfF m hm hcap L hlic
        bbar bbarg hb0 hampR hampG j' hj' hj'cap t ht htIn htIn0 k hk1 hk2 hkm hpark
  · intro hgrow
    exact nodeRelN_deriv_bound_s_cyl_7_aux_mainGrowth NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hthrN hthrD
        hbox hramp85 Kb hKbeq hKb hSF Kn₀ hKn₀ hNR Kn₁ hNRN hcur CS hCS0 hS4' Ct hCt0 hTay Cw hCw0
        hcwt Cϖ hCϖ0 C0 hC00 Kσ hKσ hϖall cu hcu KOg CT hcu0 hrG0 hKOg0 hCT0' Kn hKn_ge1 hKn0
        hKOg_le hCT_le hKn3 hKOgF hCTF m hm hcap L hlic bbar bbarg hbg0 hampR hampG j' hj' hj'cap t
        ht htIn htIn0 hgrow

end SolutionConstruction
end Ring
end EulerBlowup
