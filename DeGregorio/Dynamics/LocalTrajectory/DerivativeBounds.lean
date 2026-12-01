/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Origin bounds for differentiated equal-rate transport

The differentiated transport value is `g u'' - (c x + u) g''`. The origin
zeros and first derivative bounds give a linear zero in space. Continuous
derivative traces over a compact parameter space supply one uniform bound.
The parameter can be any closed time interval, including a continued slab.
-/

@[expose] public noncomputable section

open Set

namespace DeGregorio

private theorem derivative_transport_rhs_bound
    {g u : ℝ → ℝ} {c M L : ℝ} (hM : 0 ≤ M)
    (hg : Differentiable ℝ g) (hu : Differentiable ℝ u)
    (hg0 : g 0 = 0) (hu0 : u 0 = 0)
    (hbound : ∀ y ∈ Icc (0 : ℝ) L,
      ‖deriv g y‖ ≤ M ∧ ‖c + deriv u y‖ ≤ M ∧
        ‖deriv (deriv u) y‖ ≤ M ∧ ‖deriv (deriv g) y‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) L) :
    ‖g x * deriv (deriv u) x - (c * x + u x) * deriv (deriv g) x‖ ≤
      (2 * M ^ 2) * x := by
  have hgb : ‖g x‖ ≤ M * x := by
    have hb := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hg y)
      (fun y (hy : y ∈ Icc (0 : ℝ) x) ↦ (hbound y ⟨hy.1, hy.2.trans hx.2⟩).1)
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa only [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] using hb
  have hbb : ‖c * x + u x‖ ≤ M * x := by
    have hd (y : ℝ) : HasDerivAt (fun z ↦ c * z + u z) (c + deriv u y) y := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id y).const_mul c).fun_add (hu y).hasDerivAt
    have hb := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (hd y).differentiableAt)
      (fun y hy ↦ by
        rw [(hd y).deriv]
        exact (hbound y ⟨hy.1, hy.2.trans hx.2⟩).2.1)
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa only [hu0, mul_zero, add_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hx.1] using hb
  calc
    _ ≤ ‖g x * deriv (deriv u) x‖ + ‖(c * x + u x) * deriv (deriv g) x‖ :=
      norm_sub_le _ _
    _ = ‖g x‖ * ‖deriv (deriv u) x‖ + ‖c * x + u x‖ * ‖deriv (deriv g) x‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ (M * x) * M + (M * x) * M :=
      add_le_add (mul_le_mul hgb (hbound x hx).2.2.1 (norm_nonneg _) (mul_nonneg hM hx.1))
        (mul_le_mul hbb (hbound x hx).2.2.2 (norm_nonneg _) (mul_nonneg hM hx.1))
    _ = _ := by ring

/-- Compactness turns continuous spatial derivative traces into a uniform
linear origin bound for the differentiated equal-rate transport value. -/
theorem exists_uniform_derivative_transport_bound
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {g u : ℝ → ι → ℝ} {c : ι → ℝ} (L : ℝ)
    (hg : ∀ t, Differentiable ℝ (fun x ↦ g x t))
    (hu : ∀ t, Differentiable ℝ (fun x ↦ u x t))
    (hg0 : ∀ t, g 0 t = 0) (hu0 : ∀ t, u 0 t = 0)
    (hc : Continuous c)
    (hgx : Continuous (fun z : ℝ × ι ↦ deriv (fun y ↦ g y z.2) z.1))
    (hgxx : Continuous (fun z : ℝ × ι ↦ deriv (deriv (fun y ↦ g y z.2)) z.1))
    (hux : Continuous (fun z : ℝ × ι ↦ deriv (fun y ↦ u y z.2) z.1))
    (huxx : Continuous (fun z : ℝ × ι ↦ deriv (deriv (fun y ↦ u y z.2)) z.1)) :
    ∃ K ≥ 0, ∀ t x, x ∈ Icc (0 : ℝ) L →
      ‖g x t * deriv (deriv (fun y ↦ u y t)) x -
        (c t * x + u x t) * deriv (deriv (fun y ↦ g y t)) x‖ ≤ K * x := by
  have hsum := ((hgx.norm.add ((hc.comp continuous_snd).add hux).norm).add huxx.norm).add
    hgxx.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) L ×ˢ univ) hsum.continuousOn
  refine ⟨2 * |B| ^ 2, by positivity, fun t x hx ↦ ?_⟩
  apply derivative_transport_rhs_bound (abs_nonneg B) (hg t) (hu t) (hg0 t) (hu0 t) _ hx
  intro y hy
  have hb := hB (y, t) ⟨hy, mem_univ _⟩
  change ‖‖deriv (fun z ↦ g z t) y‖ + ‖c t + deriv (fun z ↦ u z t) y‖ +
    ‖deriv (deriv (fun z ↦ u z t)) y‖ + ‖deriv (deriv (fun z ↦ g z t)) y‖‖ ≤ B at hb
  have hle := (le_abs_self _).trans (hb.trans (le_abs_self B))
  have hg := norm_nonneg (deriv (fun z ↦ g z t) y)
  have hu := norm_nonneg (c t + deriv (fun z ↦ u z t) y)
  have huu := norm_nonneg (deriv (deriv (fun z ↦ u z t)) y)
  have hgg := norm_nonneg (deriv (deriv (fun z ↦ g z t)) y)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end DeGregorio
