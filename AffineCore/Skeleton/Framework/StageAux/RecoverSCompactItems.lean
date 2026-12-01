/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.RecoverG

import AffineCore.Skeleton.Framework.StageAux.WedgePlanting
public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState
import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun

/-!
# Items of the compact set of the steer

Pointwise consequences of the assumed steer boxes of a later stage that the compact recovery of the
steer uses: the vorticity, covector length, angle, amplitude and gradient amplitude ratio of each
layer lie in explicit bands. Two facts hold along any solution of a stage field: the flow maps keep
determinant `1` (`det_eq_one_along`) and grow at most linearly in time under bounded shears
(`frame_factor_segment`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSCompactItems

open Protocol Protocol.StageSetup BoxesGeneric SteerBoxesState

/-- In the assumed steer boxes, the vorticity of the layer below the newest is at most
`max |omPrevLoA| |omPrevHiA| · sigma (j - 1)`. -/
theorem abs_Omega_prev_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (hσ : 0 ≤ sigAt pd (j - 1)) :
    |y.Omega (prevIdx j)| ≤ max |c.omPrevLoA| |c.omPrevHiA| * sigAt pd (j - 1) := by
  have hb := bound_of_inAssumed_steer hA (spec_OmegaPrevS_mem c pd j)
  simp only [specOmegaPrevS] at hb
  rw [abs_le]
  constructor
  · have h1 : -(max |c.omPrevLoA| |c.omPrevHiA|) ≤ c.omPrevLoA :=
      le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le _)
    have := mul_le_mul_of_nonneg_right h1 hσ
    linarith [hb.1]
  · have h1 : c.omPrevHiA ≤ max |c.omPrevLoA| |c.omPrevHiA| :=
      le_trans (le_abs_self _) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right h1 hσ
    linarith [hb.2]

/-- In the assumed steer boxes, the newest covector length lies in `[lenLoA, lenHiA]`. -/
theorem zetaTop_norm_mem {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) :
    c.lenLoA ≤ ‖Readings.zeta (setupAt pd j).P y (Fin.last j)‖ ∧
      ‖Readings.zeta (setupAt pd j).P y (Fin.last j)‖ ≤ c.lenHiA := by
  have hb := bound_of_inAssumed_steer hA (spec_zetaLenTopS_mem c pd j)
  simpa only [specZetaLenTopS] using hb

/-- In the assumed steer boxes, `psi` lies within `1 ± psiTolA` of `s*`. -/
private theorem psi_window_of_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) :
    (1 - c.psiTolA) * sStarAt pd ≤ y.psi ∧ y.psi ≤ (1 + c.psiTolA) * sStarAt pd := by
  have hb := bound_of_inAssumed_steer hA (spec_psiS_mem c pd j)
  simpa only [specPsiS, psiSpec] using hb

/-- In the assumed steer boxes with `0 ≤ psiTolA ≤ 1`, `|psi| ≤ (1 + psiTolA) s*`. -/
theorem abs_psi_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (hs : 0 ≤ sStarAt pd)
    (htol : 0 ≤ c.psiTolA) (htol1 : c.psiTolA ≤ 1) :
    |y.psi| ≤ (1 + c.psiTolA) * sStarAt pd := by
  obtain ⟨h1, h2⟩ := psi_window_of_box hA
  rw [abs_le]
  refine ⟨?_, h2⟩
  have : 0 ≤ (1 - c.psiTolA) * sStarAt pd := mul_nonneg (by linarith) hs
  have : 0 ≤ (1 + c.psiTolA) * sStarAt pd := mul_nonneg (by linarith) hs
  linarith

/-- A layer with gradient amplitude at most `(1 + tol) σ^2`, covector at least `ζlo` and frequency
`N` has `|Theta| ≤ (1 + tol) σ^2 / (N ζlo)`. -/
theorem abs_Theta_le_of_Aratio {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    {σ tol N ζlo : ℝ} (hN : P.Nlay i = N) (hN0 : 0 < N) (hζ : ζlo ≤ ‖Readings.zeta P y i‖)
    (hζ0 : 0 < ζlo) (hP : 0 ≤ Readings.Pamp y i)
    (hA : Readings.Aamp P y i / σ ^ 2 ≤ 1 + tol) (hσ : 0 < σ) :
    |y.Theta i| ≤ (1 + tol) * σ ^ 2 / (N * ζlo) := by
  have hΘ : |y.Theta i| = Readings.Pamp y i := by
    unfold Readings.Pamp at hP ⊢; rw [abs_of_nonpos (by linarith)]
  rw [hΘ]
  have hA' : Readings.Aamp P y i ≤ (1 + tol) * σ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hA
  unfold Readings.Aamp at hA'
  rw [hN] at hA'
  rw [le_div_iff₀ (by positivity)]
  have h1 : Readings.Pamp y i * (N * ζlo) ≤ Readings.Pamp y i * (N * ‖Readings.zeta P y i‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζ hN0.le) hP
  calc Readings.Pamp y i * (N * ζlo) ≤ Readings.Pamp y i * (N * ‖Readings.zeta P y i‖) := h1
    _ = N * ‖Readings.zeta P y i‖ * Readings.Pamp y i := by ring
    _ ≤ (1 + tol) * σ ^ 2 := hA'

/-- An upward covector of length at least `ζlo` with tilt at most `φhi ≤ π` has vertical component
at least `ζlo cos φhi`. -/
theorem zeta2_ge_of_chart {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    (h2 : 0 < Readings.zeta P y i 1) {ζlo φhi : ℝ} (hζ : ζlo ≤ ‖Readings.zeta P y i‖)
    (hζ0 : 0 ≤ ζlo) (hφ : |BoxesGrowth.tiltChart P y i| ≤ φhi) (hφhi : φhi ≤ Real.pi) :
    ζlo * Real.cos φhi ≤ Readings.zeta P y i 1 := by
  have hc := WedgePlanting.cos_tilt_eq P y i h2
  have hn : 0 < ‖Readings.zeta P y i‖ := by
    have : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
    exact norm_pos_iff.2 this
  have heq : Readings.zeta P y i 1 = ‖Readings.zeta P y i‖ *
      Real.cos (BoxesGrowth.tiltChart P y i) := by
    unfold BoxesGrowth.tiltChart; rw [hc]; field_simp
  rw [heq]
  have hcos : Real.cos φhi ≤ Real.cos (BoxesGrowth.tiltChart P y i) := by
    rw [← Real.cos_abs (BoxesGrowth.tiltChart P y i)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφhi hφ
  by_cases hcs : 0 ≤ Real.cos φhi
  · exact mul_le_mul hζ hcos hcs (norm_nonneg _)
  · have : ζlo * Real.cos φhi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ0 (le_of_lt (not_le.1 hcs))
    have : 0 ≤ ‖Readings.zeta P y i‖ * Real.cos (BoxesGrowth.tiltChart P y i) := by linarith
    linarith

/-- Along a solution with shear bounds `B k` and covector lengths in `[ζlo, ζhi]`, the flow map of
layer `i` grows at most by the factor `(ζhi/ζlo)(1 + 2 (ζhi/ζlo)^2 (Σ B / 2)(t - a)) + ζhi/ζlo`. -/
theorem frame_factor_segment {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta P (x s) i‖ ∧ ‖Readings.zeta P (x s) i‖ ≤ ζhi)
    (B : Fin m → ℝ) (hB : ∀ s ∈ Icc a b, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ B k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(x t).M i‖ ≤ ‖(x a).M i‖ *
      ((ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) * (t - a))) +
        ζhi / ζlo) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hkey := FrameAlongRun.frame_norm_along_run_of_shears heta hx i hdet hD hζlo hζ ht
  obtain ⟨hlo, hhi⟩ := hζ a ha
  have hζa : 0 < ‖Readings.zeta P (x a) i‖ := hζlo.trans_le hlo
  have hζhi : 0 ≤ ζhi := hζa.le.trans hhi
  have hint := FrameAlongRun.integral_shearMajorant_le_of_boxes heta heta01 hx (i.val + 1) B hB ht
  have hint0 : 0 ≤ ∫ s in a..t, FrameAlongRun.shearMajorant eta P x (i.val + 1) s := by
    refine intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ?_
    unfold FrameAlongRun.shearMajorant
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  set I := ∫ s in a..t, FrameAlongRun.shearMajorant eta P x (i.val + 1) s
  set Mass := ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) * (t - a)
  have h1 : ζhi / ‖Readings.zeta P (x a) i‖ ≤ ζhi / ζlo :=
    div_le_div_of_nonneg_left hζhi hζlo hlo
  have h2 : ‖Readings.zeta P (x a) i‖ / ζlo ≤ ζhi / ζlo :=
    div_le_div_of_nonneg_right hhi hζlo.le
  have h2' : 0 ≤ ‖Readings.zeta P (x a) i‖ / ζlo := by positivity
  have h3 : (‖Readings.zeta P (x a) i‖ / ζlo) ^ 2 ≤ (ζhi / ζlo) ^ 2 :=
    pow_le_pow_left₀ h2' h2 2
  have h4 : 1 + 2 * (‖Readings.zeta P (x a) i‖ / ζlo) ^ 2 * I ≤ 1 + 2 * (ζhi / ζlo) ^ 2 * Mass := by
    have := mul_le_mul h3 hint hint0 (by positivity)
    linarith
  have h5 : ζhi / ‖Readings.zeta P (x a) i‖ * (1 + 2 * (‖Readings.zeta P (x a) i‖ / ζlo) ^ 2 * I) ≤
      ζhi / ζlo * (1 + 2 * (ζhi / ζlo) ^ 2 * Mass) :=
    mul_le_mul h1 h4 (by positivity) (by positivity)
  calc ‖(x t).M i‖ ≤ _ := hkey
    _ ≤ ‖(x a).M i‖ * (ζhi / ζlo * (1 + 2 * (ζhi / ζlo) ^ 2 * Mass) + ζhi / ζlo) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        linarith

/-- Along a solution of a stage field, a flow map that starts with determinant `1` keeps it. -/
theorem det_eq_one_along {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (h0 : Mat2.det ((x a).M i) = 1) : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1 :=
  fun s hs ↦ (Along.det_M_const hx i s hs).trans h0

/-- A layer with negative `Theta`, slope at most `S` and `Pamp ≤ Pmax` has `|Omega| ≤ S Pmax`. -/
theorem abs_Omega_le_of_slope {m : ℕ} (y : StageState m) (i : Fin m) (hΘ : y.Theta i < 0)
    {S Pmax : ℝ} (hu : |Readings.slope y i| ≤ S) (hP : Readings.Pamp y i ≤ Pmax) :
    |y.Omega i| ≤ S * Pmax := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hu
  have hPpos : 0 < Readings.Pamp y i := by unfold Readings.Pamp; linarith
  have hΩ : y.Omega i = Readings.slope y i * y.Theta i := by
    unfold Readings.slope; field_simp [hΘ.ne]
  rw [hΩ, abs_mul]
  have : |y.Theta i| = Readings.Pamp y i := by
    unfold Readings.Pamp; rw [abs_of_neg hΘ]
  rw [this]
  exact mul_le_mul hu hP hPpos.le hS

/-- In the assumed steer boxes, `Pamp` of the newest layer lies in `[pTopLoA, pTopHiA]` times the
target. -/
theorem PampTop_window {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y)
    (htar : 0 < (setupAt pd j).inp.target) :
    c.pTopLoA * (setupAt pd j).inp.target ≤ Readings.Pamp y (Fin.last j) ∧
      Readings.Pamp y (Fin.last j) ≤ c.pTopHiA * (setupAt pd j).inp.target := by
  have hb := bound_of_inAssumed_steer hA (spec_PampTop_mem c pd j)
  simp only [specPampTop] at hb
  exact ⟨by rw [← le_div_iff₀ htar]; exact hb.1, by rw [← div_le_iff₀ htar]; exact hb.2⟩

/-- In the assumed steer boxes with `pTopLoA > 0`, `Theta` of the newest layer is negative. -/
theorem ThetaTop_neg {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y)
    (htar : 0 < (setupAt pd j).inp.target) (hlo : 0 < c.pTopLoA) : y.Theta (Fin.last j) < 0 := by
  have h := (PampTop_window hA htar).1
  have : 0 < c.pTopLoA * (setupAt pd j).inp.target := mul_pos hlo htar
  unfold Readings.Pamp at h; linarith

/-- In the assumed steer boxes, the covector length of the layer below the newest lies within the
factor `e^{± rhoDriftPrevA}` of its planted value. -/
theorem zetaPrev_norm_window {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y)
    (hz : Readings.zeta (setupAt pd j).P y (prevIdx j) ≠ 0)
    (hz0 : Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ≠ 0) :
    ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖ *
        Real.exp (-c.carried.rhoDriftPrevA) ≤ ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ ∧
      ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ ≤
        ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖ *
          Real.exp c.carried.rhoDriftPrevA := by
  obtain ⟨h1, h2⟩ := rhoDrift_box hA
  rw [RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ hz,
    RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ hz0, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- In the assumed steer boxes, each older gradient amplitude lies within `1 ± aOldTolA` of
`sigma i ^ 2`. -/
theorem AratioOld_window {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (i : Fin (j - 1)) :
    1 - c.carried.aOldTolA ≤ Readings.Aamp (setupAt pd j).P y ⟨i.val, by omega⟩ / sigAt pd i ^ 2 ∧
      Readings.Aamp (setupAt pd j).P y ⟨i.val, by omega⟩ / sigAt pd i ^ 2 ≤
        1 + c.carried.aOldTolA := by
  have hb := bound_of_inAssumed_steer hA (spec_AratioOld_mem_steer c pd j i)
  simpa only [spec_AratioOld] using hb

/-- A layer whose gradient amplitude ratio is at least `lo > 0` has positive `Pamp`. -/
theorem Pamp_pos_of_Aratio {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m) {σ lo : ℝ}
    (hσ : 0 < σ) (hlo : 0 < lo) (hN : 0 < P.Nlay i) (hζ : Readings.zeta P y i ≠ 0)
    (hA : lo ≤ Readings.Aamp P y i / σ ^ 2) : 0 < Readings.Pamp y i := by
  have hA' : 0 < Readings.Aamp P y i := by
    have : 0 < Readings.Aamp P y i / σ ^ 2 := hlo.trans_le hA
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  unfold Readings.Aamp at hA'
  have hnz : 0 < P.Nlay i * ‖Readings.zeta P y i‖ := mul_pos hN (norm_pos_iff.2 hζ)
  by_contra h
  have : P.Nlay i * ‖Readings.zeta P y i‖ * Readings.Pamp y i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hnz.le (not_lt.1 h)
  linarith

end RecoverSCompactItems
end StageAux
end Skeleton
end AffineCore
