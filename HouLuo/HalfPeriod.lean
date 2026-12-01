/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PDE.Analysis.Calculus.MeanValue.LinearGrowth
import PDE.Analysis.Integration.BoundedIntegrand

/-!
# The weight `cot (π x / L)` on the half period

Section 4 of Choi, Hou, Kiselev, Luo, Šverák and Yao integrates over the half period `(0, L / 2)`
against the weight `cot (μ x)`, `μ = π / L`: in (4.2), in the functional `I` of (4.7) and in
`J`. The weight is positive on `(0, L / 2)`, vanishes at `L / 2`, and is of the size `1 / (μ x)`
at `0`. In Lean `cot 0 = 0`; the point `x = 0` plays no role.

* Signs and values: `HouLuo.pi_mul_div_mem_Ioo`, `HouLuo.pi_mul_div_mem_Icc`,
  `HouLuo.sin_pi_mul_div_pos`, `HouLuo.cot_pos`, `HouLuo.cot_nonneg`, `HouLuo.cot_half`.
* Bounds: Jordan's inequality `sin (μ x) ≥ 2 x / L` (`HouLuo.two_mul_div_le_sin`) gives, for
  `|a| ≤ M x`, the bounds `|a| / sin (μ x) ≤ M L / 2` and `|a cot (μ x)| ≤ M L / 2`
  (`HouLuo.abs_div_sin_le`, `HouLuo.abs_mul_cot_le`).
* Calculus: the derivative `-μ / sin² (μ x)` of the weight and its continuity
  (`HouLuo.hasDerivAt_cot`, `HouLuo.continuousOn_cot`).
* A linear rate at `0`: `|w x| ≤ M x` on `[0, b]` when `w (0) = 0` and `|w'| ≤ M`, by the mean
  value inequality (`HouLuo.abs_le_mul_of_hasDerivAt`), and `|g x - g 0| ≤ M x` for some `M` when
  `g` is `C¹`, by LeanPDE's `PDE.exists_norm_le_mul_norm_of_contDiff`
  (`HouLuo.exists_abs_sub_le_mul`).
* Integrability on `(0, L / 2)` of `w cot (μ x)`, of `v w / sin² (μ x)` and of
  `(g - g (0)) g' cot (μ x)` for continuous functions that vanish at `0` at a linear rate
  (`HouLuo.intervalIntegrable_mul_cot`, `HouLuo.intervalIntegrable_mul_div_sin_sq`,
  `HouLuo.intervalIntegrable_sub_mul_deriv_mul_cot`).
-/

@[expose] public noncomputable section

open Set Real MeasureTheory
open PDE.Analysis (intervalIntegrable_of_norm_le)

namespace HouLuo

variable {L : ℝ} {g : ℝ → ℝ}

/-- The half period `(0, L / 2]` is inside `(0, L)`. -/
theorem Ioc_half_subset (hL : 0 < L) : Ioc 0 (L / 2) ⊆ Ioo 0 L :=
  Ioc_subset_Ioo_right (half_lt_self hL)

/-- For `0 ≤ x ≤ L / 2` the angle `π x / L` is in `[0, π / 2]`. -/
theorem pi_mul_div_mem_Icc (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 (L / 2)) :
    π * x / L ∈ Icc 0 (π / 2) := by
  refine ⟨div_nonneg (mul_nonneg pi_pos.le hx.1) hL.le, ?_⟩
  rw [div_le_div_iff₀ hL two_pos]
  cas using [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]

/-- For `0 < x < L / 2` the angle `π x / L` is in `(0, π / 2)`. -/
theorem pi_mul_div_mem_Ioo (hL : 0 < L) {x : ℝ} (hx : x ∈ Ioo 0 (L / 2)) :
    π * x / L ∈ Ioo 0 (π / 2) := by
  refine ⟨div_pos (mul_pos pi_pos hx.1) hL, ?_⟩
  rw [div_lt_div_iff₀ hL two_pos]
  cas using [mul_lt_mul_of_pos_left hx.2 pi_pos]

/-- `sin (π x / L) > 0` for `0 < x < L`. -/
theorem sin_pi_mul_div_pos (hL : 0 < L) {x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < sin (π * x / L) :=
  sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos hx.1) hL)
    ((div_lt_iff₀ hL).2 (mul_lt_mul_of_pos_left hx.2 pi_pos))

/-- `cot (π x / L) ≥ 0` for `0 ≤ x ≤ L / 2`. -/
theorem cot_nonneg (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 (L / 2)) : 0 ≤ cot (π * x / L) := by
  have h := pi_mul_div_mem_Icc hL hx
  rw [cot_eq_cos_div_sin]
  exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by cas using [h.1, pi_pos], h.2⟩)
    (sin_nonneg_of_nonneg_of_le_pi h.1 (by cas using [h.2, pi_pos]))

/-- `cot (π x / L) > 0` for `0 < x < L / 2`. -/
theorem cot_pos (hL : 0 < L) {x : ℝ} (hx : x ∈ Ioo 0 (L / 2)) : 0 < cot (π * x / L) := by
  have h := pi_mul_div_mem_Ioo hL hx
  rw [cot_eq_cos_div_sin]
  exact div_pos (cos_pos_of_mem_Ioo ⟨by cas using [h.1, pi_pos], h.2⟩)
    (sin_pos_of_pos_of_lt_pi h.1 (by cas using [h.2, pi_pos]))

/-- `cot (π x / L) = 0` at `x = L / 2`. -/
theorem cot_half (hL : L ≠ 0) : cot (π * (L / 2) / L) = 0 := by
  have h : π * (L / 2) / L = π / 2 := by cas using [hL]
  rw [h, cot_eq_cos_div_sin, cos_pi_div_two, zero_div]

/-- `(a cot x)² = (a² / sin² x) cos² x`. -/
theorem mul_cot_sq (a x : ℝ) : (a * cot x) ^ 2 = a * a / sin x ^ 2 * cos x ^ 2 := by
  cas [cot_eq_cos_div_sin]

/-- Jordan's inequality on the half period: `2 x / L ≤ sin (π x / L)` for `0 ≤ x ≤ L / 2`. -/
theorem two_mul_div_le_sin (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 (L / 2)) :
    2 * x / L ≤ sin (π * x / L) := by
  have h := pi_mul_div_mem_Icc hL hx
  calc 2 * x / L = 2 / π * (π * x / L) := by cas using [hL.ne']
    _ ≤ sin (π * x / L) := mul_le_sin h.1 h.2

/-- If `|a| ≤ M x` with `0 < x ≤ L / 2`, then `|a| / sin (π x / L) ≤ M L / 2`. -/
theorem abs_div_sin_le (hL : 0 < L) {x a M : ℝ} (hx : x ∈ Ioc 0 (L / 2)) (ha : |a| ≤ M * x) :
    |a| / sin (π * x / L) ≤ M * (L / 2) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg a).trans ha) hx.1
  rw [div_le_iff₀ (sin_pi_mul_div_pos hL (Ioc_half_subset hL hx))]
  calc |a| ≤ M * x := ha
    _ = M * (L / 2) * (2 * x / L) := by cas using [hL.ne']
    _ ≤ M * (L / 2) * sin (π * x / L) :=
      mul_le_mul_of_nonneg_left (two_mul_div_le_sin hL (Ioc_subset_Icc_self hx))
        (mul_nonneg hM (half_pos hL).le)

/-- If `|a| ≤ M x` with `0 < x ≤ L / 2`, then `|a cot (π x / L)| ≤ M L / 2`. -/
theorem abs_mul_cot_le (hL : 0 < L) {x a M : ℝ} (hx : x ∈ Ioc 0 (L / 2)) (ha : |a| ≤ M * x) :
    |a * cot (π * x / L)| ≤ M * (L / 2) := by
  have hs := sin_pi_mul_div_pos hL (Ioc_half_subset hL hx)
  have h := abs_div_sin_le hL hx ha
  calc |a * cot (π * x / L)| = |a| / sin (π * x / L) * |cos (π * x / L)| := by
        rw [cot_eq_cos_div_sin, abs_mul, abs_div, abs_of_pos hs]
        cas
    _ ≤ M * (L / 2) * 1 :=
      mul_le_mul h (abs_cos_le_one _) (abs_nonneg _) ((div_nonneg (abs_nonneg a) hs.le).trans h)
    _ = M * (L / 2) := mul_one _

/-- The derivative of `cot (π x / L)` is `-(π / L) / sin² (π x / L)`, where the sine does not
vanish. -/
theorem hasDerivAt_cot {x : ℝ} (hx : sin (π * x / L) ≠ 0) :
    HasDerivAt (fun y ↦ cot (π * y / L)) (-(π / L) / sin (π * x / L) ^ 2) x := by
  simp only [cot_eq_cos_div_sin]
  cas using [hx]

/-- The weight `cot (π x / L)` is continuous on `(0, L)`. -/
theorem continuousOn_cot (hL : 0 < L) : ContinuousOn (fun x ↦ cot (π * x / L)) (Ioo 0 L) :=
  fun _ hx ↦ (hasDerivAt_cot (sin_pi_mul_div_pos hL hx).ne').continuousAt.continuousWithinAt

/-- The weight `cot (π x / L)` is continuous on the half period `(0, L / 2]`. -/
theorem continuousOn_cot_half (hL : 0 < L) :
    ContinuousOn (fun x ↦ cot (π * x / L)) (Ioc 0 (L / 2)) :=
  (continuousOn_cot hL).mono (Ioc_half_subset hL)

/-! ### A linear rate at `0` -/

/-- A function that vanishes at `0` and whose derivative is bounded by `M` on `[0, b]` satisfies
`|w x| ≤ M x` on `[0, b]`, by the mean value inequality. -/
theorem abs_le_mul_of_hasDerivAt {w w' : ℝ → ℝ} {M b : ℝ} (hw0 : w 0 = 0)
    (hw : ∀ y, HasDerivAt w (w' y) y) (hM : ∀ y ∈ Icc 0 b, |w' y| ≤ M) {x : ℝ}
    (hx : x ∈ Icc 0 b) : |w x| ≤ M * x := by
  have h := (convex_Icc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hw y).hasDerivWithinAt) hM (left_mem_Icc.2 (hx.1.trans hx.2)) hx
  rwa [hw0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at h

/-- A function of class `C¹` grows at most linearly from its value at `0`: there is `M` with
`|g x - g 0| ≤ M x` on `[0, b]`. This is LeanPDE's `PDE.exists_norm_le_mul_norm_of_contDiff` for
`g - g (0)` on `[0, b]`. -/
theorem exists_abs_sub_le_mul (hg : ContDiff ℝ 1 g) (b : ℝ) :
    ∃ M, ∀ x ∈ Icc 0 b, |g x - g 0| ≤ M * x := by
  obtain ⟨M, -, hM⟩ := PDE.exists_norm_le_mul_norm_of_contDiff (f := fun y ↦ g y - g 0)
    (hg.sub contDiff_const) (sub_self _) b
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := (hM x (by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)).2
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at h

/-! ### Integrability on the half period -/

/-- For a continuous `w` with `|w x| ≤ M x` on the half period, `w (x) cot (π x / L)` is
integrable on `(0, L / 2)`. -/
theorem intervalIntegrable_mul_cot (hL : 0 < L) {w : ℝ → ℝ} {M : ℝ} (hw : Continuous w)
    (hM : ∀ x ∈ Icc 0 (L / 2), |w x| ≤ M * x) :
    IntervalIntegrable (fun x ↦ w x * cot (π * x / L)) volume 0 (L / 2) :=
  intervalIntegrable_of_norm_le (half_pos hL).le (hw.continuousOn.mul (continuousOn_cot_half hL))
    fun x hx ↦ abs_mul_cot_le hL hx (hM x (Ioc_subset_Icc_self hx))

/-- For continuous `v` and `w` with `|v x| ≤ M x` and `|w x| ≤ N x` on the half period,
`v (x) w (x) / sin² (π x / L)` is integrable on `(0, L / 2)`. -/
theorem intervalIntegrable_mul_div_sin_sq (hL : 0 < L) {v w : ℝ → ℝ} {M N : ℝ}
    (hv : Continuous v) (hw : Continuous w) (hvM : ∀ x ∈ Icc 0 (L / 2), |v x| ≤ M * x)
    (hwN : ∀ x ∈ Icc 0 (L / 2), |w x| ≤ N * x) :
    IntervalIntegrable (fun x ↦ v x * w x / sin (π * x / L) ^ 2) volume 0 (L / 2) := by
  refine intervalIntegrable_of_norm_le (C := M * (L / 2) * (N * (L / 2))) (half_pos hL).le
    ((hv.fun_mul hw).continuousOn.div₀ (by fun_prop) fun x hx ↦
      (pow_pos (sin_pi_mul_div_pos hL (Ioc_half_subset hL hx)) 2).ne') fun x hx ↦ ?_
  have hs := sin_pi_mul_div_pos hL (Ioc_half_subset hL hx)
  have h1 := abs_div_sin_le hL hx (hvM x (Ioc_subset_Icc_self hx))
  have h2 := abs_div_sin_le hL hx (hwN x (Ioc_subset_Icc_self hx))
  calc |v x * w x / sin (π * x / L) ^ 2|
      = |v x| / sin (π * x / L) * (|w x| / sin (π * x / L)) := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hs 2)]
        cas
    _ ≤ M * (L / 2) * (N * (L / 2)) :=
      mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) hs.le)
        ((div_nonneg (abs_nonneg _) hs.le).trans h1)

/-- For a temperature `g` of class `C¹`, `(g (x) - g (0)) g' (x) cot (π x / L)` is integrable
on `(0, L / 2)`. -/
theorem intervalIntegrable_sub_mul_deriv_mul_cot (hL : 0 < L) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (fun x ↦ (g x - g 0) * deriv g x * cot (π * x / L)) volume 0 (L / 2) := by
  obtain ⟨M, hM⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  exact ((intervalIntegrable_mul_cot hL hθ hM).mul_continuousOn
    hg.continuous_deriv_one.continuousOn).congr fun _ _ ↦ mul_right_comm _ _ _

end HouLuo
