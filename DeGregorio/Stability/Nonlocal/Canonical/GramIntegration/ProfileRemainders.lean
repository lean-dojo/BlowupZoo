/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin

/-!
# Explicit profile remainders on the two endpoint panels

The checked Bernstein bounds include the transfer to the exact spline slopes.
Two applications of the mean value theorem turn these curvature bounds into
quadratic remainders. At ten only continuity of the profile is used; its
derivative outside the support need not match its interior trace.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

local notation "f₀" => interpolatedProfile exactSlopes

private theorem curvature_mem {i : Fin 8000} {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hcell : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (ReserveCells.inputs i).q.MemReal (deriv (deriv f₀) x) :=
  (ReserveCells.inputs_jets_sound i hx (by
    simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc]
      using hcell)).2.2

/-- Sixteen checked panels give a quantitative curvature bound up to `1/50`. -/
private theorem abs_curvature_origin_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    |deriv (deriv f₀) x| ≤ 1 / 400 := by
  have hc : ∀ j : Fin 16,
      -(1 / 400 : ℚ) ≤ (ReserveCells.inputs ⟨j.val, by omega⟩).q.lo ∧
        (ReserveCells.inputs ⟨j.val, by omega⟩).q.hi ≤ 1 / 400 := by cega [fast]
  have hblock : x ∈ Icc (((0 : ℕ) : ℝ) / 800) (((0 + 16 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨hx.1.le, hx.2⟩
  obtain ⟨i, _, hi, hcell⟩ := ReserveCells.exists_cell_mem_block
    (base := 0) (count := 16) (by norm_num) (by norm_num) hblock
  have h := curvature_mem (i := i) ⟨hx.1, by linarith [hx.2]⟩ (by
    simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc]
      using hcell)
  have hlo := (Rat.cast_le.mpr (hc ⟨i.val, hi⟩).1).trans h.1
  have hhi := h.2.trans (Rat.cast_le.mpr (hc ⟨i.val, hi⟩).2)
  norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- The last profile panel has bounded curvature, even though the velocity does not. -/
private theorem abs_curvature_right_le {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    |deriv (deriv f₀) x| ≤ 1 / 5 := by
  have hc : -(1 / 5 : ℚ) ≤ (ReserveCells.inputs 7999).q.lo ∧
      (ReserveCells.inputs 7999).q.hi ≤ 1 / 5 := by cega [fast]
  have h := curvature_mem (i := 7999) ⟨by linarith [hx.1], hx.2⟩
    (by
      norm_num [← panelLeftQ_cast, ← panelRightQ_cast, panelLeftQ, panelRightQ]
      exact ⟨hx.1, hx.2.le⟩)
  have hlo := (Rat.cast_le.mpr hc.1).trans h.1
  have hhi := h.2.trans (Rat.cast_le.mpr hc.2)
  norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

private theorem abs_deriv_sub_le {a b C : ℝ} (hab : a < b)
    (hs : Icc a b ⊆ Ioo (-10 : ℝ) 10)
    (hC : ∀ z ∈ Ioo a b, |deriv (deriv f₀) z| ≤ C) :
    |deriv f₀ b - deriv f₀ a| ≤ C * (b - a) := by
  have hd := contDiffOn_two_interpolatedProfile_exactSlopes.deriv_of_isOpen
    isOpen_Ioo (m := 1) (by norm_num)
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope (deriv f₀) hab
    (hd.continuousOn.mono hs)
    ((hd.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hs))
  have heq := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  rw [← heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hC z hz) (sub_pos.mpr hab).le

/-- The origin cancellation is quantitative on the explicitly specified collar. -/
theorem abs_originRemainder_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    |f₀ x - x * deriv f₀ x| ≤ x ^ 2 / 400 := by
  have hs : Icc 0 x ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hr := contDiffOn_two_interpolatedProfile_exactSlopes
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.1
    (hr.continuousOn.mono hs)
    ((hr.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hs))
  simp only [(odd_interpolatedProfile exactSlopes).map_zero, sub_zero] at he
  have heq := (eq_div_iff hx.1.ne').mp he
  have hd := abs_deriv_sub_le hy.2
    (Icc_subset_Icc hy.1.le le_rfl |>.trans hs)
    (fun z hz ↦ abs_curvature_origin_le ⟨hy.1.trans hz.1, hz.2.le.trans hx.2⟩)
  calc
    |f₀ x - x * deriv f₀ x| = x * |deriv f₀ x - deriv f₀ y| := by
      rw [← heq, show deriv f₀ y * x - x * deriv f₀ x =
        -(x * (deriv f₀ x - deriv f₀ y)) by ring, abs_neg, abs_mul,
        abs_of_pos hx.1]
    _ ≤ x * ((1 / 400) * (x - y)) := mul_le_mul_of_nonneg_left hd hx.1.le
    _ ≤ x ^ 2 / 400 := by nlinarith [mul_nonneg hx.1.le hy.1.le]

/-- The right cancellation uses the zero profile trace and only interior derivatives. -/
theorem abs_rightRemainder_le {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    |f₀ x - (x - 10) * deriv f₀ x| ≤ (10 - x) ^ 2 / 5 := by
  have hs : Ioo x 10 ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    exact ⟨by linarith [hy.1, hx.1], hy.2⟩
  have hr := contDiffOn_two_interpolatedProfile_exactSlopes
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.2
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
    ((hr.differentiableOn (by norm_num)).mono hs)
  rw [interpolatedProfile_eq_zero exactSlopes (by norm_num), zero_sub] at he
  have heq := (eq_div_iff (sub_pos.mpr hx.2).ne').mp he
  have hd := abs_deriv_sub_le hy.1 (by
      intro z hz
      exact ⟨by linarith [hz.1, hx.1], hz.2.trans_lt hy.2⟩)
    (fun z hz ↦ abs_curvature_right_le
      ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩)
  calc
    |f₀ x - (x - 10) * deriv f₀ x| = (10 - x) *
        |deriv f₀ y - deriv f₀ x| := by
      have hf : f₀ x - (x - 10) * deriv f₀ x =
          -((10 - x) * (deriv f₀ y - deriv f₀ x)) := by linarith [heq]
      rw [hf, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hx.2)]
    _ ≤ (10 - x) * ((1 / 5) * (y - x)) :=
      mul_le_mul_of_nonneg_left hd (sub_pos.mpr hx.2).le
    _ ≤ (10 - x) ^ 2 / 5 := by
      nlinarith [mul_nonneg (sub_pos.mpr hx.2).le (sub_pos.mpr hy.2).le]

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
