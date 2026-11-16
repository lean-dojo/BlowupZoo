/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
module

public import PDE.Analysis.ODE.SturmComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A unit-slope companion for a positive scalar solution

Reduction of order constructs the second solution directly from the positive first solution.
The integral uses a constant extension of the denominator to negative times, so the fundamental
theorem of calculus applies at the initial endpoint without assumptions on the original
solution at negative times. No new ODE existence hypothesis is needed.
-/

public section

noncomputable section

namespace PDE.Analysis.ODE.Sturm

open Set Real

/-- A positive solution on the nonnegative half-line supplies a second solution with initial
data `(0, 1)`. The coefficient `κ` need not be continuous for this construction. -/
theorem exists_unit_slope_companion
    {ρ κ w p : ℝ → ℝ}
    (hρ : Continuous ρ)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (ρ t * p t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (ρ t * κ t * w t) t)
    (hwpos : ∀ t, 0 ≤ t → 0 < w t) (hw0 : w 0 = 1) :
    ∃ w₁ p₁ : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt w₁ (ρ t * p₁ t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt p₁ (ρ t * κ t * w₁ t) t) ∧
      w₁ 0 = 0 ∧ p₁ 0 = 1 := by
  let f : ℝ → ℝ := fun t ↦ ρ t / w (max 0 t) ^ 2
  have hcw : Continuous (fun t ↦ w (max 0 t)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (hw (max 0 t) (le_max_left _ _)).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hf : Continuous f := hρ.div (hcw.pow 2) fun t ↦
    pow_ne_zero 2 (hwpos (max 0 t) (le_max_left _ _)).ne'
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hH : ∀ t, 0 ≤ t → HasDerivAt H (ρ t / w t ^ 2) t := by
    intro t ht
    simpa only [H, f, max_eq_right ht] using
      (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  let w₁ : ℝ → ℝ := fun t ↦ w t * H t
  let p₁ : ℝ → ℝ := fun t ↦ p t * H t + (w t)⁻¹
  refine ⟨w₁, p₁, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply ((hw t ht).mul (hH t ht)).congr_deriv
    dsimp [p₁]
    field_simp [(hwpos t ht).ne']
  · intro t ht
    apply (((hp t ht).mul (hH t ht)).add ((hw t ht).inv (hwpos t ht).ne')).congr_deriv
    dsimp [w₁]
    field_simp [(hwpos t ht).ne']
    ring
  · simp [w₁, H]
  · simp [p₁, H, hw0]

/-- The unit-slope companion is nonnegative and no larger than the zero-slope reference when
`κ ≥ 1`. The comparison with `tanh` uses no bound on the elapsed clock. -/
theorem Solves.unit_slope_companion_le
    {ρ κ w p v q θ : ℝ → ℝ} {a b hi : ℝ}
    (h : Solves ρ κ w p a b) (hv : Solves ρ κ v q a b)
    (hθ : ∀ t ∈ Icc a b, HasDerivAt θ (ρ t) t)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hκ : ∀ t ∈ Icc a b, (1 : ℝ) ^ 2 ≤ κ t ∧ κ t ≤ hi ^ 2)
    (hw0 : w a = 1) (hp0 : p a = 0) (hv0 : v a = 0) (hq0 : q a = 1) :
    ∀ t ∈ Icc a b, 0 ≤ v t ∧ v t ≤ w t := by
  have hwpos := h.pos hρ (fun t ht ↦ (by norm_num : (0 : ℝ) ≤ 1 ^ 2).trans (hκ t ht).1)
    (by rw [hw0]; norm_num) (by rw [hp0])
  have hc : ∀ t ∈ Icc a b, cosh (θ t - θ a) ≤ w t := by
    simpa only [hw0, one_mul] using h.cosh_le hθ hρ hκ
      (by rw [hw0]; norm_num) (by rw [hp0])
  have hr : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ v s / w s) (ρ t / w t ^ 2) t := by
    intro t ht
    have hW := h.wronskian_eq hv t ht
    simp only [hw0, hp0, hv0, hq0, one_mul, zero_mul, sub_zero] at hW
    simpa only [hW, mul_one] using h.hasDerivAt_div hv ht (hwpos t ht).1.ne'
  have hd : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ sinh (θ s - θ a) / cosh (θ s - θ a) - v s / w s)
        (ρ t / cosh (θ t - θ a) ^ 2 - ρ t / w t ^ 2) t := by
    intro t ht
    have htan : HasDerivAt (fun s ↦ sinh (θ s - θ a) / cosh (θ s - θ a))
        (ρ t / cosh (θ t - θ a) ^ 2) t := by
      apply (((hθ t ht).sub_const (θ a)).sinh.div
        ((hθ t ht).sub_const (θ a)).cosh (cosh_pos _).ne').congr_deriv
      congr 1
      linear_combination (ρ t) * cosh_sq_sub_sinh_sq (θ t - θ a)
    exact htan.sub (hr t ht)
  have hm : MonotoneOn (fun s ↦ v s / w s) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hr)
      (fun t ht ↦ (hr t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ div_nonneg (hρ t (interior_subset ht)) (sq_nonneg _))
  have hmd : MonotoneOn
      (fun s ↦ sinh (θ s - θ a) / cosh (θ s - θ a) - v s / w s) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hd)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) (by
        intro t ht
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (hρ t (interior_subset ht))
          (sq_pos_of_pos (cosh_pos _))
          (pow_le_pow_left₀ (cosh_pos _).le (hc t (interior_subset ht)) 2)))
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hn : 0 ≤ v t / w t := by simpa only [hv0, zero_div] using hm ha ht ht.1
  have hu : v t / w t ≤ tanh (θ t - θ a) := by
    have hd0 := hmd ha ht ht.1
    simp only [sub_self, sinh_zero, cosh_zero, zero_div, hv0] at hd0
    rw [tanh_eq_sinh_div_cosh]
    linarith
  constructor
  · have hnonneg := (le_div_iff₀ (hwpos t ht).1).mp hn
    simpa only [zero_mul] using hnonneg
  · have hle := (div_le_iff₀ (hwpos t ht).1).mp (hu.trans (tanh_lt_one _).le)
    simpa only [one_mul] using hle

end PDE.Analysis.ODE.Sturm
