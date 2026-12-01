/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.PDE.Rows.RowHypotheses

/-!
# The separation of consecutive nodes

The calculus behind row 11: the split of a separation `δ` along `ξ̂` and `Jξ̂`, the cancellation
in the phase equation (`row11_Lnode_ring_s_cyl_0_aux_frameD1`) and the along-crest equation
(`row11_Lnode_ring_s_cyl_0_aux_frameD2`). The separation of consecutive nodes solves
`δ' = Vlt m(x_m + δ) - Vlt m(x_m)` (`row11_Lnode_ring_s_unq_2_aux_sepODE`), and a barrier
argument bootstraps its bound (`row11_Lnode_ring_s_unq_2_aux_boot`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Product rule for the pairing `⟪ξ, δ⟫` of two paths. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_projPhi (δ δ' ξ ξ' : ℝ → R2) (a b : ℝ)
    (hδ : ∀ t ∈ Icc a b, HasDerivWithinAt δ (δ' t) (Icc a b) t)
    (hξ : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (ξ' t) (Icc a b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ inner ℝ (ξ s) (δ s))
      (inner ℝ (ξ' t) (δ t) + inner ℝ (ξ t) (δ' t)) (Icc a b) t := fun t ht ↦
  ((hξ t ht).inner (𝕜 := ℝ) (hδ t ht)).congr_deriv (add_comm _ _)

/-- Derivative of `‖ξ‖` along a nonvanishing path: `⟪ξ, ξ'⟫/‖ξ‖`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_projNorm (ξ ξ' : ℝ → R2) (a b : ℝ)
    (hξ : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (ξ' t) (Icc a b) t) (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ‖ξ s‖) (inner ℝ (ξ t) (ξ' t) / ‖ξ t‖) (Icc a b) t := by
  intro t ht
  have hpos : 0 < ‖ξ t‖ := norm_pos_iff.2 (hξ0 t ht)
  have h := ((hξ t ht).norm_sq).sqrt (by positivity)
  have e1 : (fun s ↦ √((‖ξ ·‖ ^ 2) s)) = fun s ↦ ‖ξ s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  have e2 : 2 * inner ℝ (ξ t) (ξ' t) / (2 * √((‖ξ ·‖ ^ 2) t)) = inner ℝ (ξ t) (ξ' t) / ‖ξ t‖ := by
    cas
  rw [e1, e2] at h
  exact h

/-- Facts on the rotation `J` of `R2`: its coordinates, linearity, isometry, skew-adjointness,
`⟪v, Jv⟫ = 0`, and its derivative along a path. -/
theorem row11_Lnode_ring_s_cyl_0_aux_J (ξ ξ' : ℝ → R2) (a b : ℝ)
    (hξ : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (ξ' t) (Icc a b) t) :
    (∀ v : R2, Frame.rotJ v = (-(v 1)) • e 0 + (v 0) • e 1) ∧
    (∀ (r : ℝ) (v : R2), Frame.rotJ (r • v) = r • Frame.rotJ v) ∧
    (∀ v : R2, ‖Frame.rotJ v‖ = ‖v‖) ∧
    (∀ v w : R2, inner ℝ (Frame.rotJ v) w = -inner ℝ v (Frame.rotJ w)) ∧
    (∀ v : R2, inner ℝ v (Frame.rotJ v) = 0) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ Frame.rotJ (ξ s)) (Frame.rotJ (ξ' t)) (Icc a b) t := by
  have hJe : ∀ v : R2, Frame.rotJ v = (-(v 1)) • e 0 + (v 0) • e 1 := by
    intro v; ext j; fin_cases j <;> simp [Frame.rotJ, e]
  refine ⟨hJe, fun r v ↦ ?_, fun v ↦ ?_, fun v w ↦ ?_, fun v ↦ ?_, fun t ht ↦ ?_⟩
  · ext j; fin_cases j <;> simp [Frame.rotJ]
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Frame.rotJ, Fin.sum_univ_two, add_comm]
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · have h0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hξ t ht)
    have h1 :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
    have h := (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))
    rw [show (fun s ↦ Frame.rotJ (ξ s)) = fun s ↦
        (-(ξ s 1)) • e 0 + (ξ s 0) • e 1 from funext fun s ↦ hJe _, hJe]
    exact h

/-- Calculus of the split of a separation `δ` along `ξ̂` and `Jξ̂`: derivatives of both components,
the identity `‖δ‖² = ⟪ξ̂, δ⟫² + ⟪Jξ̂, δ⟫²`, and continuity of all pieces. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_proj (δ δ' ξ ξ' : ℝ → R2) (a b : ℝ)
    (hδ : ∀ t ∈ Icc a b, HasDerivWithinAt δ (δ' t) (Icc a b) t)
    (hξ : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (ξ' t) (Icc a b) t) (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0) :
    (∀ s, inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s) = inner ℝ (ξ s) (δ s) / ‖ξ s‖) ∧
    (∀ s, inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s) = inner ℝ (Frame.rotJ (ξ s)) (δ s) / ‖ξ s‖) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s))
      (((inner ℝ (ξ' t) (δ t) + inner ℝ (ξ t) (δ' t)) * ‖ξ t‖ -
        inner ℝ (ξ t) (δ t) * (inner ℝ (ξ t) (ξ' t) / ‖ξ t‖)) / ‖ξ t‖ ^ 2) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s))
      (((inner ℝ (Frame.rotJ (ξ' t)) (δ t) + inner ℝ (Frame.rotJ (ξ t)) (δ' t)) * ‖ξ t‖ -
        inner ℝ (Frame.rotJ (ξ t)) (δ t) * (inner ℝ (ξ t) (ξ' t) / ‖ξ t‖)) / ‖ξ t‖ ^
          2) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, inner ℝ (ξ t) (δ t) = ‖ξ t‖ * inner ℝ (‖ξ t‖⁻¹ • ξ t) (δ t)) ∧
    (∀ t ∈ Icc a b, ‖δ t‖ ^ 2 =
      inner ℝ (‖ξ t‖⁻¹ • ξ t) (δ t) ^ 2 + inner ℝ (Frame.rotJ (‖ξ t‖⁻¹ • ξ t)) (δ t) ^ 2) ∧
    ContinuousOn δ (Icc a b) ∧ ContinuousOn ξ (Icc a b) ∧ ContinuousOn (fun s ↦ ‖ξ s‖) (Icc a b) ∧
    ContinuousOn (fun s ↦ inner ℝ (ξ s) (δ s)) (Icc a b) ∧
    ContinuousOn (fun s ↦ inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s)) (Icc a b) ∧
    ContinuousOn (fun s ↦ inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s)) (Icc a b) := by
  obtain ⟨hJe, hJsmul, _, _, _, hJd⟩ := row11_Lnode_ring_s_cyl_0_aux_J ξ ξ' a b hξ
  have e1 : ∀ s, inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s) = inner ℝ (ξ s) (δ s) / ‖ξ s‖ := fun s ↦ by
    rw [real_inner_smul_left, inv_mul_eq_div]
  have e2 : ∀ s, inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s) =
      inner ℝ (Frame.rotJ (ξ s)) (δ s) / ‖ξ s‖ :=
    fun s ↦ by
    rw [hJsmul, real_inner_smul_left, inv_mul_eq_div]
  have hPhi := row11_Lnode_ring_s_cyl_0_aux_projPhi δ δ' ξ ξ' a b hδ hξ
  have hN := row11_Lnode_ring_s_cyl_0_aux_projNorm ξ ξ' a b hξ hξ0
  have hPhiJ : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ inner ℝ (Frame.rotJ (ξ s)) (δ s))
      (inner ℝ (Frame.rotJ (ξ' t)) (δ t) + inner ℝ (Frame.rotJ (ξ t)) (δ' t)) (Icc a b) t :=
        fun t ht ↦
    ((hJd t ht).inner (𝕜 := ℝ) (hδ t ht)).congr_deriv (add_comm _ _)
  have hne : ∀ t ∈ Icc a b, ‖ξ t‖ ≠ 0 := fun t ht ↦ (norm_pos_iff.2 (hξ0 t ht)).ne'
  have hcδ : ContinuousOn δ (Icc a b) := fun t ht ↦ (hδ t ht).continuousWithinAt
  have hcξ : ContinuousOn ξ (Icc a b) := fun t ht ↦ (hξ t ht).continuousWithinAt
  have hcN : ContinuousOn (fun s ↦ ‖ξ s‖) (Icc a b) := hcξ.norm
  have hcJ : Continuous Frame.rotJ := by
    rw [show Frame.rotJ = fun v : R2 ↦ (-(v 1)) • e 0 + (v 0) • e 1 from funext hJe]
    fun_prop
  refine ⟨e1, e2, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, hcδ, hcξ, hcN,
    hcξ.inner hcδ, ?_, ?_⟩
  · rw [show (fun s ↦ inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s)) = fun s ↦
        inner ℝ (ξ s) (δ s) / ‖ξ s‖ from funext e1]
    exact (hPhi t ht).div (hN t ht) (hne t ht)
  · rw [show (fun s ↦ inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s)) = fun s ↦
        inner ℝ (Frame.rotJ (ξ s)) (δ s) / ‖ξ s‖
      from funext e2]
    exact (hPhiJ t ht).div (hN t ht) (hne t ht)
  · rw [e1, mul_div_cancel₀ _ (hne t ht)]
  · rw [e1, e2, div_pow, div_pow, ← add_div, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [eq_div_iff (by
      have := hne t ht
      intro h0; apply this
      have h2 : ‖ξ t‖ ^ 2 = 0 := by rw [EuclideanSpace.norm_sq_eq]; exact h0
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, hJe,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
    simp
    ring
  · rw [show (fun s ↦ inner ℝ (‖ξ s‖⁻¹ • ξ s) (δ s)) = fun s ↦
        inner ℝ (ξ s) (δ s) / ‖ξ s‖ from funext e1]
    exact (hcξ.inner hcδ).div hcN hne
  · rw [show (fun s ↦ inner ℝ (Frame.rotJ (‖ξ s‖⁻¹ • ξ s)) (δ s)) = fun s ↦
        inner ℝ (Frame.rotJ (ξ s)) (δ s) / ‖ξ s‖
      from funext e2]
    exact ((hcJ.comp_continuousOn hcξ).inner hcδ).div hcN hne

/-- `p² + q² = r²` gives `|p| + |q| ≤ √2 r`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_datum (p q r : ℝ) (hr : 0 ≤ r)
    (h : r ^ 2 = p ^ 2 + q ^ 2) :
    |p| + |q| ≤ Real.sqrt 2 * r := by
  have h2 : (|p| + |q|) ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h]
    nlinarith [sq_abs p, sq_abs q, sq_nonneg (|p| - |q|)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2

/-- Mean value bound: with `‖DV - A‖ ≤ ε` on the segment, `‖V y - V x - A(y - x)‖ ≤ ε ‖y - x‖`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_mvtA (V : R2 → R2) (A : R2 →L[ℝ] R2) (x y : R2) (ε : ℝ)
    (hV : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ V z ∧ ‖fderiv ℝ V z - A‖ ≤ ε) :
    ‖V y - V x - A (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hg : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (fun w ↦ V w - A w) z :=
    fun z hz ↦ (hV z hz).1.sub A.differentiableAt
  have hg' : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fun w ↦ V w - A w) z‖ ≤ ε := fun z hz ↦ by
    rw [fderiv_fun_sub (hV z hz).1 A.differentiableAt, ContinuousLinearMap.fderiv];
        exact (hV z hz).2
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hg hg'
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have e : V y - A y - (V x - A x) = V y - V x - A (y - x) := by rw [map_sub]; abel
  rwa [e] at h

/-- The cancellation in the phase equation: with `ξ' = -Dᵀξ` and `δ' = Dδ + w`,
`⟪ξ', δ⟫ + ⟪ξ, δ'⟫ = ⟪ξ, w⟫`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_frameD1 (D : R2 →L[ℝ] R2) (ξ ξ' δ δ' w : R2)
    (hξ' : ξ' = -(ContinuousLinearMap.adjoint D ξ)) (hδ' : δ' = D δ + w) :
    inner ℝ ξ' δ + inner ℝ ξ δ' = inner ℝ ξ w := by
  subst hξ' hδ'
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, inner_add_right]
  ring

/-- The shear map `shearCLM ξ` sends `v` to `⟪ξ, v⟫ Jξ/‖ξ‖²`, is orthogonal to `ξ`, has the right
`Jξ̂` component and norm at most `‖v‖`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_shear (ξ v : R2) (hξ : ξ ≠ 0) :
    Layer.shearCLM ξ v = (‖ξ‖ ^ 2)⁻¹ • (inner ℝ ξ v • Frame.rotJ ξ) ∧
    inner ℝ ξ (Layer.shearCLM ξ v) = 0 ∧
    inner ℝ (Frame.rotJ (‖ξ‖⁻¹ • ξ)) (Layer.shearCLM ξ v) = inner ℝ (‖ξ‖⁻¹ • ξ) v ∧
    ‖Layer.shearCLM ξ v‖ ≤ ‖v‖ := by
  obtain ⟨hJe, hJsmul, hJnorm, _, hJself, -⟩ :=
    row11_Lnode_ring_s_cyl_0_aux_J (fun _ ↦ ξ) (fun _ ↦ (0 : R2)) 0 0 (fun t _ ↦
      hasDerivWithinAt_const _ _ _)
  have hperp : Layer.perp ξ = Frame.rotJ ξ := by rw [hJe]; rfl
  have hval : Layer.shearCLM ξ v = (‖ξ‖ ^ 2)⁻¹ • (inner ℝ ξ v • Frame.rotJ ξ) := by
    simp only [Layer.shearCLM, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, hperp]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [hval, real_inner_smul_right, real_inner_smul_right, hJself]
    ring
  · rw [hval, hJsmul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left,
      real_inner_self_eq_norm_sq, hJnorm]
    field_simp
  · rw [hval, norm_smul, norm_smul, norm_inv, norm_pow, norm_norm, Real.norm_eq_abs, hJnorm]
    have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm _ _
    rw [inv_mul_le_iff₀ (by positivity)]
    calc |inner ℝ ξ v| * ‖ξ‖ ≤ ‖ξ‖ * ‖v‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right h1 hn.le
      _ = ‖ξ‖ ^ 2 * ‖v‖ := by ring

/-- Decomposition of a vector along a unit vector `u` and `Ju`. -/
theorem row11_Lnode_ring_s_cyl_0_aux_decomp (u v : R2) (hu : ‖u‖ = 1) :
    v = inner ℝ u v • u + inner ℝ (Frame.rotJ u) v • Frame.rotJ u := by
  have h2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu] at h
    simpa [Fin.sum_univ_two, sq_abs] using h.symm
  ext i
  fin_cases i
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-(v 0)) * h2
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-(v 1)) * h2

/-- The along-crest equation: the derivative of `⟪Jξ, δ⟫/‖ξ‖` is `⟪Jξ̂, w⟫` plus the symmetric part
of `D` in the frame `(ξ̂, Jξ̂)` applied to `δ`. -/
private theorem row11_Lnode_ring_s_cyl_0_aux_frameD2 (D : R2 →L[ℝ] R2)
    (ξ ξ' δ δ' w : R2) (hξ : ξ ≠ 0)
    (hξ' : ξ' = -(ContinuousLinearMap.adjoint D ξ)) (hδ' : δ' = D δ + w) :
    ((inner ℝ (Frame.rotJ ξ') δ + inner ℝ (Frame.rotJ ξ) δ') * ‖ξ‖ -
        inner ℝ (Frame.rotJ ξ) δ * (inner ℝ ξ ξ' / ‖ξ‖)) / ‖ξ‖ ^ 2 =
      inner ℝ (Frame.rotJ (‖ξ‖⁻¹ • ξ)) w +
        (inner ℝ (D (Frame.rotJ (‖ξ‖⁻¹ • ξ))) (‖ξ‖⁻¹ • ξ) +
          inner ℝ (Frame.rotJ (‖ξ‖⁻¹ • ξ)) (D (‖ξ‖⁻¹ • ξ))) *
          inner ℝ (‖ξ‖⁻¹ • ξ) δ +
        inner ℝ (Frame.rotJ (‖ξ‖⁻¹ • ξ)) (D (Frame.rotJ (‖ξ‖⁻¹ • ξ))) *
          inner ℝ (Frame.rotJ (‖ξ‖⁻¹ • ξ)) δ := by
  obtain ⟨_, hJsmul, _, hJskew, _, -⟩ :=
    row11_Lnode_ring_s_cyl_0_aux_J (fun _ ↦ ξ) (fun _ ↦ (0 : R2)) 0 0 (fun t _ ↦
      hasDerivWithinAt_const _ _ _)
  have hJadd : ∀ a b : R2, Frame.rotJ (a + b) = Frame.rotJ a + Frame.rotJ b := by
    intro a b; ext i; fin_cases i <;> simp [Frame.rotJ]; ring
  have hJJ : ∀ a : R2, Frame.rotJ (Frame.rotJ a) = -a := by
    intro a; ext i; fin_cases i <;> simp [Frame.rotJ]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨u, hu⟩ : ∃ u : R2, u = ‖ξ‖⁻¹ • ξ := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hξu : ξ = ‖ξ‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← hu]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = inner ℝ u δ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = inner ℝ (Frame.rotJ u) δ := ⟨_, rfl⟩
  have hdec : δ = p • u + q • Frame.rotJ u := by
    rw [hp, hq]; exact row11_Lnode_ring_s_cyl_0_aux_decomp u δ hu1
  rw [← hp, ← hq]
  obtain ⟨a, ha⟩ : ∃ a : R2, a = D u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : R2, b = D (Frame.rotJ u) := ⟨_, rfl⟩
  have hDδ : D δ = p • a + q • b := by rw [hdec, map_add, map_smul, map_smul, ← ha, ← hb]
  have hDJδ : D (Frame.rotJ δ) = p • b - q • a := by
    rw [hdec, hJadd, hJsmul, hJsmul, hJJ, map_add, map_smul, map_smul, map_neg, ← ha, ← hb,
        smul_neg, sub_eq_add_neg]
  have hDξ : D ξ = ‖ξ‖ • a := by
    conv_lhs => rw [hξu]
    rw [map_smul, ← ha]
  have hJξ : Frame.rotJ ξ = ‖ξ‖ • Frame.rotJ u := by grind
  have hξin : ∀ x : R2, inner ℝ ξ x = ‖ξ‖ * inner ℝ u x := by
    intro x
    conv_lhs => rw [hξu]
    exact real_inner_smul_left _ _ _
  subst hξ' hδ'
  have e1 : inner ℝ (Frame.rotJ (-(ContinuousLinearMap.adjoint D ξ))) δ =
      ‖ξ‖ * (p * inner ℝ u b - q * inner ℝ u a) := by
    rw [show -(ContinuousLinearMap.adjoint D ξ) =
        (-1 : ℝ) • ContinuousLinearMap.adjoint D ξ by rw [neg_one_smul], hJsmul,
      real_inner_smul_left, hJskew, ContinuousLinearMap.adjoint_inner_left, hDJδ, hξin,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : inner ℝ (Frame.rotJ ξ) (D δ + w) =
      ‖ξ‖ * (p * inner ℝ (Frame.rotJ u) a + q * inner ℝ (Frame.rotJ u) b +
        inner ℝ (Frame.rotJ u) w) := by
    rw [hDδ, hJξ, real_inner_smul_left, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
  have e3 : inner ℝ (Frame.rotJ ξ) δ = ‖ξ‖ * q := by
    rw [hJξ, real_inner_smul_left, hq]
  have e4 : inner ℝ ξ (-(ContinuousLinearMap.adjoint D ξ)) = -(‖ξ‖ ^ 2 * inner ℝ u a) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hDξ, real_inner_smul_left,
        real_inner_comm, hξin]
    ring
  rw [e1, e2, e3, e4, ← ha, ← hb, real_inner_comm b u]
  field_simp
  ring

/-- Barrier argument: if staying below `R` up to `t` always forces staying below `R/2` up to `t`,
the path stays below `R/2` on the whole interval. -/
theorem row11_Lnode_ring_s_cyl_0_aux_barrier {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ → E) (a b R : ℝ)
    (hab : a ≤ b) (hR : 0 < R) (hc : ContinuousOn δ (Icc a b)) (h0 : ‖δ a‖ ≤ R / 2)
    (H : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ‖δ u‖ ≤ R) → ∀ u ∈ Icc a t, ‖δ u‖ ≤ R / 2) :
    ∀ t ∈ Icc a b, ‖δ t‖ ≤ R / 2 := by
  set A : Set ℝ := ⋂ u ∈ {u | u ∈ Icc a b ∧ R / 2 < ‖δ u‖}, Iic u with hA
  set C : Set ℝ := Icc a b ∩ δ ⁻¹' Metric.closedBall 0 (R / 2) with hC
  have hAc : IsClosed A := isClosed_biInter fun u _ ↦ isClosed_Iic
  have hCc : IsClosed C := hc.preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall
  have hmemA : ∀ t, t ∈ A ↔ ∀ u ∈ Icc a b, R / 2 < ‖δ u‖ → t ≤ u := by
    intro t; simp only [hA, mem_iInter, mem_ofPred_eq, mem_Iic, and_imp]
  have hmemC : ∀ t, t ∈ C ↔ t ∈ Icc a b ∧ ‖δ t‖ ≤ R / 2 := by
    intro t; simp only [hC, mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hgood : ∀ t ∈ Icc a b, t ∈ A ∩ C → ∀ u ∈ Icc a t, ‖δ u‖ ≤ R / 2 := by grind
  have hsub : Icc a b ⊆ A ∩ C := by
    refine (hAc.inter hCc |>.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
    · refine ⟨(hmemA a).2 fun u hu _ ↦ hu.1, (hmemC a).2 ⟨left_mem_Icc.2 hab, h0⟩⟩
    · rintro x ⟨hxs, hxI⟩
      have hxab : x ∈ Icc a b := ⟨hxI.1, hxI.2.le⟩
      have hgx := hgood x hxab hxs
      have hcx : ContinuousWithinAt δ (Icc a b) x := hc x hxab
      obtain ⟨ε, hε, hεb⟩ := Metric.continuousWithinAt_iff.1 hcx (R / 2) (by linarith)
      set ε' := min ε (b - x)
      have hε'0 : 0 < ε' := lt_min hε (by linarith [hxI.2])
      have hnear : ∀ y, x < y → y < x + ε' → y ∈ Icc a b ∧ ∀ u ∈ Icc a y, ‖δ u‖ ≤ R := by
        intro y hxy hyε
        have hyb : y ≤ b := by linarith [min_le_right ε (b - x)]
        have hyI : y ∈ Icc a b := ⟨hxI.1.trans hxy.le, hyb⟩
        refine ⟨hyI, fun u hu ↦ ?_⟩
        rcases le_or_gt u x with hux | hux
        · exact (hgx u ⟨hu.1, hux⟩).trans (by linarith)
        · have huI : u ∈ Icc a b := ⟨hu.1, hu.2.trans hyb⟩
          have hd : dist u x < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left ε (b - x), hu.2]
          have := hεb huI hd
          rw [dist_eq_norm] at this
          have : ‖δ u‖ ≤ ‖δ u - δ x‖ + ‖δ x‖ := norm_le_norm_sub_add _ _
          linarith [hgx x ⟨hxI.1, le_rfl⟩]
      have hIoo : Ioo x (x + ε') ∈ 𝓝[>] x := Ioo_mem_nhdsGT (by linarith)
      refine Filter.mem_of_superset hIoo fun y hy ↦ ?_
      obtain ⟨hyI, hyR⟩ := hnear y hy.1 hy.2
      have hy2 := H y hyI hyR
      refine ⟨(hmemA y).2 fun u hu hu' ↦ ?_, (hmemC y).2 ⟨hyI, hy2 y ⟨hyI.1, le_rfl⟩⟩⟩
      by_contra hyu
      push Not at hyu
      have := hy2 u ⟨hu.1, hyu.le⟩
      linarith
  intro t ht
  exact hgood t ht (hsub ht) t ⟨ht.1, le_rfl⟩

/-- Equation of the node separation: `δ' = Vlt m(x_m + δ) - Vlt m(x_m) + v_m(δ)`, from the node
kinematics and the velocity law of layer `m`. -/
private theorem row11_Lnode_ring_s_unq_2_aux_sepODE {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (s : ℝ) {k : ℕ} (hNK : T.NodeKinematics k s)
    (hmk : m + 1 ≤ k + 1)
    (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (h0 : 0 ≤ T.pl.tIn (m + 1))
    (R'' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
      T.pl.uL m t' x = Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ t'
        (x - T.nodeRel m t')) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      HasDerivWithinAt (T.sepVec m)
        (T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) +
          Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
            (T.pl.tIn (m + 1)) s) u := by
  intro u hu
  have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
  have h2 := hNK.nodes (m + 1) hmk u hu (h0.trans hu.1)
  have h1 := (hNK.nodes m (by omega) u hu' (h0.trans hu.1)).mono (Icc_subset_Icc_left htin)
  have hV : T.Vlt (m + 1) u (T.nodeRel (m + 1) u) =
      T.Vlt m u (T.nodeRel (m + 1) u) + T.pl.uL m u (T.nodeRel (m + 1) u) := by
    simp [Tower.TowerData.Vlt, Finset.sum_range_succ, add_assoc]
  have hrel : T.nodeRel (m + 1) u = T.nodeRel m u + T.sepVec m u := by
    unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
  have hw : T.pl.uL m u (T.nodeRel (m + 1) u) =
      Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) := by
    cas
  have h := h2.sub h1
  refine (h.congr_deriv ?_)
  rw [hV, hw, hrel]
  abel

/-- The velocity gradient of the node background of layer `m` is `D Vlt m` at the node. -/
theorem row11_Lnode_ring_s_unq_2_aux_D {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (u : ℝ)
    (hu : T.pl.tIn m ≤ u) :
    (T.nbg m u).D u = fderiv ℝ (T.Vlt m u) (T.nodeRel m u) := by
  change fderiv ℝ ((T.nbg m u).U u) 0 = _
  have hU : (T.nbg m u).U u = fun x ↦ T.Vlt m u (T.nodeRel m u + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) u) u := by
    funext x; simp [Tower.TowerData.nbg, min_self, max_eq_left hu]
  rw [hU, fderiv_sub_const, fderiv_comp_add_left, add_zero]

set_option maxHeartbeats 800000 in
-- 598434 heartbeats: 21 `linarith`, 10 `simp`, 3 `nlinarith`; 515-line proof, 90-line statement
/-- Packaging of the separation equations of consecutive nodes into the scalar hypotheses
`DriftHyps` of the separation lemma. -/
private theorem row11_Lnode_ring_s_unq_2_aux_pkg {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (s : ℝ) (Cg : ℝ → ℝ) (Csh A : ℝ) (Ω : ℝ → ℝ)
    (R'' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (ha : T.pl.tIn (m + 1) ≤ s) (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (h0 : 0 ≤ T.pl.tIn (m + 1))
    (hlen : s - T.pl.tIn (m + 1) ≤ 2)
    (hβ : 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80)
    (hNe : Real.exp 1 ≤ T.pl.N m) (hG1 : 1 ≤ T.gaugeL Cg m) (hσ0 : 0 < T.pl.sigmaFlat m)
    (hσN : 1 ≤ T.pl.sigmaFlat m * T.pl.N m) (hψ0 : 0 < T.pl.psi0 m) (hψ1 : 0 < T.pl.psi0 (m + 1))
    (hσle : T.pl.sigmaFlat m ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg m)
    (hψ0le : (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cg m)
    (hψ1le : (T.pl.psi0 (m + 1))⁻¹ ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg m)
    (hA1 : 3 ≤ A) (hAC : |Csh * Real.log (T.pl.N m) ^ Csh| ≤ A)
    (hvn0 : ∀ u ∈ Icc (T.pl.tIn m) s,
      |inner ℝ ((‖R''.xi (T.pl.N m) u‖)⁻¹ • R''.xi (T.pl.N m) u)
          (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)| ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β / 2))
    (hsite : ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 * (T.pl.P m).β / 2))
    (hresid : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ ∧
      ‖fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ +
          Ω u • Layer.shearCLM (T.pl.xi m u)‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)))
    (hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R''.xiN u = T.pl.xiN m u)
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
      T.pl.uL m t' x = Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t'))
    (hxiT : Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m))
    (hH2 : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u)
    (hV : ∀ u ∈ Icc (T.pl.tIn m) s,
          ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ T.gaugeL Cg m)
    {k : ℕ} (hNK : T.NodeKinematics k s) (hmk : m + 1 ≤ k + 1)
    (hcont9 : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel m u‖ ≤
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β))
    (hdat : ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ∧
      |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| ≤
        T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m)
    (hΩi : IntervalIntegrable (fun u ↦ |T.pl.Omega m u|) volume (T.pl.tIn (m + 1)) s)
    (hΛi : IntervalIntegrable (fun u ↦ inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
      inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))) volume (T.pl.tIn (m + 1)) s)
    (hΛle : (∫ u in (T.pl.tIn (m + 1))..s, (|T.pl.Omega m u| +
      |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|))
        ≤ 20 / T.pl.psi0 (m + 1))
    (hαi : IntervalIntegrable (fun u ↦
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))) volume
          (T.pl.tIn (m + 1)) s)
    (hαc : ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
          (Icc (T.pl.tIn (m + 1)) s))
    (hαle : (∫ u in (T.pl.tIn (m + 1))..s,
          |inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))|) ≤ 0.9)
    {E0 : ℝ} (hE0 : 0 ≤ E0) (hE0le : (s - T.pl.tIn (m + 1)) * E0 ≤ 1e-6)
    (hcv0 : ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)
          (Icc (T.pl.tIn (m + 1)) s))
    (hcw : ContinuousOn (fun u ↦ T.Vlt m u (T.nodeRel m u + T.sepVec m u) -
          T.Vlt m u (T.nodeRel m u) +
      Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
          (T.pl.tIn (m + 1)) s))
    (hcD : ContinuousOn (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn (m + 1)) s))
    (hΩc : ContinuousOn Ω (Icc (T.pl.tIn (m + 1)) s))
    (hΩabs : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, |Ω u| ≤ 3 * |T.pl.Omega m u|)
    (b' : ℝ) (hb' : b' ∈ Icc (T.pl.tIn (m + 1)) s)
    (hbar : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', ‖T.sepVec m u‖ ≤
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β))
    (hcδv : ContinuousOn (fun u ↦
          Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u))
          (Icc (T.pl.tIn (m + 1)) b')) :
    Tower.DriftHyps (T.pl.N m) (T.pl.P m).β (T.gaugeL Cg m * A) (T.pl.sigmaFlat m) (T.pl.psi0 m)
          (T.pl.psi0 (m + 1) / 3)
      (T.gaugeL Cg m) (T.pl.tIn (m + 1)) b'
      (T.sepPerp m) (T.sepPar m) (T.phaseOff m) (T.Nprime m)
      (fun u ↦ inner ℝ (T.xiHat m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0))
      (fun u ↦ inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0))
      (fun _ ↦ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-(3 * (T.pl.P m).β / 2)))
      (fun _ ↦ 0) (fun _ ↦ E0)
      (fun u ↦ inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
        inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u)) - Ω u)
      (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
      (fun u ↦ inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0))
      (fun u ↦ inner ℝ (T.xiHatPerp m u)
        ((T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
          (T.nbg m u).D u (T.sepVec m u)) +
         (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) -
            Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 +
            Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)))) := by
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hG0 : 0 ≤ T.gaugeL Cg m := by linarith
  have hA1' : 1 ≤ A := by linarith
  have hGA1 : 1 ≤ T.gaugeL Cg m * A := one_le_mul_of_one_le_of_one_le hG1 hA1'
  have hGA : T.gaugeL Cg m ≤ T.gaugeL Cg m * A := le_mul_of_one_le_right hG0 hA1'
  have hA0 : 0 ≤ A := by linarith
  have hAC' : Csh * Real.log (T.pl.N m) ^ Csh ≤ A := (le_abs_self _).trans hAC
  have hs' : s ∈ Icc (T.pl.tIn m) s := ⟨htin.trans ha, le_rfl⟩
  have hsub : Icc (T.pl.tIn (m + 1)) s ⊆ Icc (T.pl.tIn m) s := Icc_subset_Icc_left htin
  have hJ : Icc (T.pl.tIn (m + 1)) b' ⊆ Icc (T.pl.tIn (m + 1)) s := Icc_subset_Icc_right hb'.2
  have hJ' : Icc (T.pl.tIn (m + 1)) b' ⊆ Icc (T.pl.tIn m) s := hJ.trans hsub
  have hstretch : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m ≤ T.Nprime m u ∧
      T.Nprime m u ≤ 6.5 * T.pl.N m / T.pl.psi0 m :=
    fun u hu ↦ (hH2 s hs').2 u (hJ' hu)
  have hξ0 : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', T.pl.xi m u ≠ 0 := by
    intro u hu
    have h := (hstretch u hu).1
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m := by positivity
    exact norm_pos_iff.1 (lt_of_lt_of_le hp h)
  have hNp0 : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', 0 < T.Nprime m u :=
    fun u hu ↦ norm_pos_iff.2 (hξ0 u hu)
  have hδ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', HasDerivWithinAt (T.sepVec m)
      (T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) +
        Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
          (T.pl.tIn (m + 1)) b') u :=
    fun u hu ↦
      (row11_Lnode_ring_s_unq_2_aux_sepODE K χ₀ T m s hNK hmk htin h0 R'' huL u (hJ hu)).mono hJ
  have hξ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', HasDerivWithinAt (T.pl.xi m)
      (-(ContinuousLinearMap.adjoint ((T.nbg m u).D u) (T.pl.xi m u)))
        (Icc (T.pl.tIn (m + 1)) b') u :=
    fun u hu ↦ (hxiT u (hJ' hu)).mono hJ'
  have hproj := row11_Lnode_ring_s_cyl_0_aux_proj (T.sepVec m) _ (T.pl.xi m) _
      (T.pl.tIn (m + 1)) b' hδ hξ hξ0
  obtain ⟨_, _, _, hp4, hp5, hp6, hcδ, hcξ, hcN, _, hcperp, hcpar⟩ := hproj
  have exiHat : ∀ u, T.xiHat m u = (‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u := fun u ↦ rfl
  have exiHatPerp : ∀ u, T.xiHatPerp m u = Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) :=
    fun u ↦ rfl
  have eperp : T.sepPerp m = fun u ↦ inner ℝ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) (T.sepVec m u) := rfl
  have epar : T.sepPar m = fun u ↦
      inner ℝ (Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)) (T.sepVec m u) := rfl
  have eΦ : T.phaseOff m = fun u ↦ inner ℝ (T.pl.xi m u) (T.sepVec m u) := rfl
  have eNp : T.Nprime m = fun u ↦ ‖T.pl.xi m u‖ := rfl
  have hunit : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', ‖T.xiHat m u‖ = 1 := by
    intro u hu
    rw [exiHat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hξ0 u hu))]
  have hunitJ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', ‖T.xiHatPerp m u‖ = 1 := by
    intro u hu
    rw [exiHatPerp, (row11_Lnode_ring_s_cyl_0_aux_J (T.pl.xi m) _ _ _ hξ).2.2.1,
        ← exiHat, hunit u hu]
  have fpos : Real.exp 1 ≤ T.pl.N m ∧ 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 ∧
      1 ≤ T.gaugeL Cg m * A ∧
      0 < T.pl.sigmaFlat m ∧ 0 < T.pl.psi0 m ∧ 0 < T.pl.psi0 (m + 1) / 3 ∧ 0 ≤ T.gaugeL Cg m ∧
      T.pl.tIn (m + 1) ≤ b' :=
    ⟨hNe, hβ.1, hβ.2, hGA1, hσ0, hψ0, by linarith, hG0, hb'.1⟩
  have hNβ0 : 0 ≤ T.pl.N m ^ ((T.pl.P m).β / 2) := Real.rpow_nonneg hNpos.le _
  have fgauge : T.pl.sigmaFlat m ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * (T.gaugeL Cg m * A) ∧
      (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cg m * A ∧
      (T.pl.psi0 (m + 1) / 3)⁻¹ ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * (T.gaugeL Cg m * A) ∧
      T.gaugeL Cg m ≤ T.gaugeL Cg m * A := by
    refine ⟨hσle.trans ?_, hψ0le.trans hGA, ?_, hGA⟩
    · exact mul_le_mul_of_nonneg_left hGA hNβ0
    · rw [inv_div, div_eq_mul_inv, mul_comm]
      calc (T.pl.psi0 (m + 1))⁻¹ * 3 ≤ (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg m) * A :=
            mul_le_mul hψ1le hA1 (by norm_num) (mul_nonneg hNβ0 hG0)
        _ = _ := by ring
  have fphase : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', T.phaseOff m u = T.Nprime m u * T.sepPerp m u :=
    fun u hu ↦ by rw [eΦ, eNp, eperp]; exact hp5 u hu
  have hxiHat'' : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      (‖R''.xi (T.pl.N m) u‖)⁻¹ • R''.xi (T.pl.N m) u = T.xiHat m u := by
    intro u hu
    rw [exiHat, Layer.NodeRecipeKin.xi, hxiN u (hJ' hu), Tower.TowerData.xi]
  have hNe1 : T.pl.N m ^ (-2 + (T.pl.P m).β / 2) ≤ T.pl.N m ^ (-2 + (T.pl.P m).β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.1])
  have fnodevel : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      |inner ℝ (T.xiHat m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)| ≤
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β) * (T.gaugeL Cg m * A) ∧
        |inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)| ≤
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β) * (T.gaugeL Cg m * A) := by
    intro u hu
    have hσe : ∀ e : ℝ, 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ e :=
      fun e ↦ mul_nonneg hσ0.le (Real.rpow_nonneg hNpos.le _)
    constructor
    · have h := hvn0 u (hJ' hu)
      rw [hxiHat'' u hu] at h
      calc _ ≤ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
            (-2 + (T.pl.P m).β / 2) := h
        _ = (Csh * Real.log (T.pl.N m) ^ Csh) *
            (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β / 2)) := by ring
        _ ≤ A * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β)) :=
            mul_le_mul hAC' (mul_le_mul_of_nonneg_left hNe1 hσ0.le) (hσe _) hA0
        _ ≤ (T.gaugeL Cg m * A) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β)) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA0 hG1) (hσe _)
        _ = _ := by ring
    · have h := hsite u (hJ' hu)
      calc _ ≤ ‖T.xiHatPerp m u‖ * ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u
            0‖ := abs_real_inner_le_norm _ _
        _ = ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0‖ := by
          rw [hunitJ u hu, one_mul]
        _ ≤ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
            (-2 + 3 * (T.pl.P m).β / 2) := h
        _ = (Csh * Real.log (T.pl.N m) ^ Csh) *
            (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β)) := by
            ring_nf
        _ ≤ (T.gaugeL Cg m * A) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β)) :=
            mul_le_mul_of_nonneg_right (hAC'.trans (le_mul_of_one_le_left hA0 hG1)) (hσe _)
        _ = _ := by ring
  have ferow : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      |Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2))| ≤
        T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) * (T.gaugeL Cg m * A) := by
    intro u _
    have hσe : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) :=
      mul_nonneg hσ0.le (Real.rpow_nonneg hNpos.le _)
    rw [show Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
        (-(3 * (T.pl.P m).β / 2)) =
      (Csh * Real.log (T.pl.N m) ^ Csh) *
        (T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2))) by ring,
      abs_mul, abs_of_nonneg hσe]
    calc _ ≤ (T.gaugeL Cg m * A) * (T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2))) :=
          mul_le_mul_of_nonneg_right (hAC.trans (le_mul_of_one_le_left hA0 hG1)) hσe
      _ = _ := by ring
  have ferowfine : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      |(0 : ℝ)| ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-1 + 5 / 2 * (T.pl.P m).β) *
          (T.gaugeL Cg m * A) := by
    intro u _; rw [abs_zero]; exact mul_nonneg
        (mul_nonneg hσ0.le (Real.rpow_nonneg hNpos.le _)) (by linarith)
  have feold : IntervalIntegrable (fun _ : ℝ ↦ E0) volume (T.pl.tIn (m + 1)) b' ∧
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) b', 0 ≤ E0) ∧ (∫ _ in (T.pl.tIn (m + 1))..b', E0) ≤ 1e-6 := by
    refine ⟨intervalIntegrable_const, fun _ _ ↦ hE0, ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (b' - T.pl.tIn (m + 1)) * E0 ≤ (s - T.pl.tIn (m + 1)) * E0 :=
      mul_le_mul_of_nonneg_right (by linarith [hb'.2]) hE0
    linarith
  have fdatum : |T.sepPerp m (T.pl.tIn (m + 1))| + |T.sepPar m (T.pl.tIn (m + 1))| ≤
        T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.gaugeL Cg m * A) ∧
      |T.phaseOff m (T.pl.tIn (m + 1))| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * (T.gaugeL Cg m * A) := by
    have haI : T.pl.tIn (m + 1) ∈ Icc (T.pl.tIn (m + 1)) b' := ⟨le_rfl, hb'.1⟩
    obtain ⟨hd1, hd2⟩ := hdat
    have hNe0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
    constructor
    · have hsq := hp6 _ haI
      have h := row11_Lnode_ring_s_cyl_0_aux_datum (T.sepPerp m (T.pl.tIn (m + 1)))
          (T.sepPar m (T.pl.tIn (m + 1)))
        ‖T.sepVec m (T.pl.tIn (m + 1))‖ (norm_nonneg _) hsq
      have h2 : Real.sqrt 2 ≤ 2 := by norm_num
      calc _ ≤ Real.sqrt 2 * ‖T.sepVec m (T.pl.tIn (m + 1))‖ := h
        _ ≤ 2 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
            mul_le_mul h2 hd1 (norm_nonneg _) (by norm_num)
        _ ≤ A * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
            mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ A) (mul_nonneg hNe0 hG0)
        _ = _ := by ring
    · rw [eΦ]; simp only
      calc _ ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m := hd2
        _ ≤ _ := mul_le_mul_of_nonneg_left hGA (Real.rpow_nonneg hNpos.le _)
  have fcont : ContinuousOn (T.sepPerp m) (Icc (T.pl.tIn (m + 1)) b') ∧
      ContinuousOn (T.sepPar m) (Icc (T.pl.tIn (m + 1)) b') ∧
      ContinuousOn (T.Nprime m) (Icc (T.pl.tIn (m + 1)) b') ∧
      ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
        (Icc (T.pl.tIn (m + 1)) b') := by
    rw [eperp, epar, eNp]; exact ⟨hcperp, hcpar, hcN, hαc.mono hJ⟩
  have hNq0 : 0 < T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := Real.rpow_pos_of_pos hNpos _
  have hnorm_le : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', ‖T.sepVec m u‖ ≤
      |T.sepPerp m u| + |T.sepPar m u| := by
    intro u hu
    have hsq := hp6 u hu
    have e1 : T.sepPerp m u = inner ℝ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) (T.sepVec m u) := rfl
    have e2 : T.sepPar m u = inner ℝ (Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u))
        (T.sepVec m u) := rfl
    rw [← e1, ← e2] at hsq
    have h0 : 0 ≤ |T.sepPerp m u| + |T.sepPar m u| := by positivity
    have h2 : ‖T.sepVec m u‖ ^ 2 ≤ (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 := by
      have e : (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 =
          T.sepPerp m u ^ 2 + T.sepPar m u ^ 2 + 2 * (|T.sepPerp m u| * |T.sepPar m u|) := by
        rw [add_sq, sq_abs, sq_abs]; ring
      rw [hsq, e]
      linarith [mul_nonneg (abs_nonneg (T.sepPerp m u)) (abs_nonneg (T.sepPar m u))]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 h2
  have hseg : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      ∀ z ∈ segment ℝ (T.nodeRel m u) (T.nodeRel m u + T.sepVec m u),
      z ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) := by
    intro u hu z hz
    have h1 : ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := hcont9 u (hJ hu)
    have h2 : ‖T.nodeRel m u + T.sepVec m u‖ ≤ 2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) :=
      (norm_add_le _ _).trans (by linarith [hbar u hu])
    have hx : T.nodeRel m u ∈
        Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) := by
      rw [mem_closedBall_zero_iff]; linarith [hNq0]
    have hy : T.nodeRel m u + T.sepVec m u ∈
        Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) := by
      rw [mem_closedBall_zero_iff]; exact h2
    exact (convex_closedBall _ _).segment_subset hx hy hz
  have hremV : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      ‖T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
        (T.nbg m u).D u (T.sepVec m u)‖ ≤
        T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 := by
    intro u hu
    have h := row11_Lnode_ring_s_cyl_0_aux_taylor2 (T.Vlt m u) (T.nodeRel m u)
        (T.nodeRel m u + T.sepVec m u)
      (T.gaugeL Cg m) (fun z hz ↦ by
        exact hV u (hJ' hu) z (hseg u hu z hz))
    rw [row11_Lnode_ring_s_unq_2_aux_D T m u (htin.trans hu.1), add_sub_cancel_left] at *
    simpa [add_sub_cancel_left] using h
  have hremS : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) -
          Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 +
          Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)‖ ≤
        (Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-(3 * (T.pl.P m).β / 2))) *
          ‖T.sepVec m u‖ := by
    intro u hu
    have h :=
      row11_Lnode_ring_s_cyl_0_aux_mvtA (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u)
      (-(Ω u • Layer.shearCLM (T.pl.xi m u))) 0 (T.sepVec m u)
      (Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)))
      (fun z hz ↦ by
        have hz' : ‖z‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
          have hzb : z ∈ Metric.closedBall (0 : R2) ‖T.sepVec m u‖ :=
            (convex_closedBall _ _).segment_subset (by simp) (by simp) hz
          exact (mem_closedBall_zero_iff.1 hzb).trans (hbar u hu)
        obtain ⟨d1, d2⟩ := hresid u (hJ hu) z hz'
        exact ⟨d1, by rwa [sub_neg_eq_add]⟩)
    simpa [sub_zero, neg_apply, smul_apply, sub_neg_eq_add] using h
  have hδ' : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
      T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) +
          Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) =
        (T.nbg m u).D u (T.sepVec m u) +
          ((T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
            (T.nbg m u).D u (T.sepVec m u)) +
            Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u
              (T.sepVec m u)) := fun u _ ↦ by abel
  have h3σ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b', 1 ≤ 3 * T.pl.sigmaFlat m * T.Nprime m u := by
    intro u hu
    have h1 := (hstretch u hu).1
    have h2 : (0.7 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have h3 : 0.7 * T.pl.N m ≤ T.Nprime m u := le_trans (mul_le_mul_of_nonneg_right h2 hNpos.le) h1
    nlinarith [hσ0, hσN]
  have ftime : b' - T.pl.tIn (m + 1) ≤ 2 := by linarith [hb'.2]
  refine ⟨fpos, ftime, fgauge, hstretch, fphase, fnodevel, ferow, ferowfine, feold, ?_, ?_,
      ?_, ?_, fdatum, fcont⟩
  · intro u hu
    have hΦ' := row11_Lnode_ring_s_cyl_0_aux_projPhi (T.sepVec m) _ (T.pl.xi m) _ _ _ hδ hξ u hu
    refine ⟨_, by rw [eΦ]; exact hΦ', ?_⟩
    have hNp := hNp0 u hu
    have hξn : T.pl.xi m u = T.Nprime m u • T.xiHat m u := by cas
    have hA := hremV u hu
    have hC := hremS u hu
    have hδle := hnorm_le u hu
    have h3 := h3σ u hu
    set v0 := Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0
    set vδ := Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)
    set remV := T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
        (T.nbg m u).D u (T.sepVec m u)
    set sh := Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u) with hsh_def
    set remS := vδ - v0 + sh with hremS_def
    set S := |T.sepPerp m u| + |T.sepPar m u| with hS_def
    set ε := Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
        (-(3 * (T.pl.P m).β / 2))
    have hD1 := row11_Lnode_ring_s_cyl_0_aux_frameD1 ((T.nbg m u).D u) (T.pl.xi m u) _
        (T.sepVec m u) _ _ rfl (hδ' u hu)
    have hsplit : vδ = v0 + remS - sh := by rw [hremS_def]; abel
    have hB0 : inner ℝ (T.pl.xi m u) v0 = T.Nprime m u * inner ℝ (T.xiHat m u) v0 := by
      rw [hξn, real_inner_smul_left]
    have hsh0 : inner ℝ (T.pl.xi m u) sh = 0 := by
      rw [hsh_def, real_inner_smul_right,
          (row11_Lnode_ring_s_cyl_0_aux_shear _ _ (hξ0 u hu)).2.1, mul_zero]
    have hkey : inner ℝ (T.pl.xi m u) (remV + vδ) =
        inner ℝ (T.pl.xi m u) remV + T.Nprime m u * inner ℝ (T.xiHat m u) v0 +
          inner ℝ (T.pl.xi m u) remS := by
      rw [hsplit]; simp only [inner_add_right, inner_sub_right, hsh0, hB0]; ring
    rw [hD1, hkey]
    have hA' : |inner ℝ (T.pl.xi m u) remV| ≤ T.Nprime m u * (T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
    have hC' : |inner ℝ (T.pl.xi m u) remS| ≤ T.Nprime m u * (ε * ‖T.sepVec m u‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hC (norm_nonneg _))
    have hS0 : 0 ≤ S := by rw [hS_def]; positivity
    have hsq : ‖T.sepVec m u‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδle 2
    have hεabs : ε ≤ |ε| := le_abs_self _
    have t1 : |T.Nprime m u * inner ℝ (T.xiHat m u) v0| =
        T.Nprime m u * |inner ℝ (T.xiHat m u) v0| := by
      rw [abs_mul, abs_of_pos hNp]
    have t2 : T.Nprime m u * (ε * ‖T.sepVec m u‖) ≤ T.Nprime m u * |ε| * S :=
      calc T.Nprime m u * (ε * ‖T.sepVec m u‖) ≤ T.Nprime m u * (|ε| * S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hεabs hδle (norm_nonneg _) (abs_nonneg _)) hNp.le
        _ = T.Nprime m u * |ε| * S := (mul_assoc _ _ _).symm
    have t3 : T.Nprime m u * (T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2) ≤
        T.Nprime m u * (T.gaugeL Cg m * (3 * T.pl.sigmaFlat m * T.Nprime m u)) * S ^ 2 := by
      have hq : T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 ≤
          T.gaugeL Cg m * (3 * T.pl.sigmaFlat m * T.Nprime m u) * S ^ 2 := by
        calc T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 ≤ T.gaugeL Cg m * 1 * S ^ 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq hG0
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hG0) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left hq hNp.le
      linarith only [this]
    calc _ ≤ |inner ℝ (T.pl.xi m u) remV| + |T.Nprime m u * inner ℝ (T.xiHat m u) v0| +
          |inner ℝ (T.pl.xi m u) remS| :=
          abs_add_three _ _ _
      _ ≤ T.Nprime m u * |inner ℝ (T.xiHat m u) v0| + T.Nprime m u * |ε| * S +
          T.Nprime m u * (T.gaugeL Cg m * (3 * T.pl.sigmaFlat m * T.Nprime m u)) * S ^ 2 := by
          linarith
  · intro u hu
    have h4 := hp4 u hu
    rw [epar]
    refine h4.congr_deriv ?_
    have hD2 := row11_Lnode_ring_s_cyl_0_aux_frameD2 ((T.nbg m u).D u) (T.pl.xi m u) _
        (T.sepVec m u) _ _
      (hξ0 u hu) rfl (hδ' u hu)
    rw [hD2]
    have eJ : Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) = T.xiHatPerp m u := (exiHatPerp u).symm
    have eJ2 : Frame.rotJ (T.xiHat m u) = T.xiHatPerp m u := by rw [exiHat]; exact eJ
    simp only [← exiHat, eJ2]
    have e1 : T.sepPerp m u = inner ℝ (T.xiHat m u) (T.sepVec m u) := rfl
    have e2 : T.sepPar m u = inner ℝ (T.xiHatPerp m u) (T.sepVec m u) := rfl
    rw [← e1, ← e2]
    have hshJ : inner ℝ (T.xiHatPerp m u) (Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)) =
        Ω u * T.sepPerp m u := by
      rw [real_inner_smul_right, exiHatPerp,
          (row11_Lnode_ring_s_cyl_0_aux_shear _ _ (hξ0 u hu)).2.2.1, ← exiHat, ← e1]
    have hw : inner ℝ (T.xiHatPerp m u)
        ((T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
          (T.nbg m u).D u (T.sepVec m u)) +
          Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) =
        inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0) -
          Ω u * T.sepPerp m u +
        inner ℝ (T.xiHatPerp m u)
          ((T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
            (T.nbg m u).D u (T.sepVec m u)) +
            (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) -
              Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 +
              Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u))) := by
      rw [← hshJ]
      simp only [inner_add_right, inner_sub_right]
      ring
    rw [hw]
    ring
  · intro u hu
    have hδle := hnorm_le u hu
    have hS0 : 0 ≤ |T.sepPerp m u| + |T.sepPar m u| := by positivity
    have h3 := h3σ u hu
    have hsq : ‖T.sepVec m u‖ ^ 2 ≤ (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδle 2
    have h1 := hremV u hu
    have h2 := hremS u hu
    have hε := ferow u hu
    have hεle := (le_abs_self _).trans hε
    calc _ ≤ ‖T.xiHatPerp m u‖ * ‖(T.Vlt m u (T.nodeRel m u + T.sepVec m u) -
        T.Vlt m u (T.nodeRel m u) -
            (T.nbg m u).D u (T.sepVec m u)) +
          (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) -
            Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 +
            Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u))‖ := abs_real_inner_le_norm _ _
      _ ≤ T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 +
          (Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
            (-(3 * (T.pl.P m).β / 2))) * ‖T.sepVec m u‖ := by
          rw [hunitJ u hu, one_mul]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 2 * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) * (T.gaugeL Cg m * A) *
            (|T.sepPerp m u| + |T.sepPar m u|) +
          2 * T.gaugeL Cg m * (2 * T.pl.sigmaFlat m * T.Nprime m u) *
            (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 := by
          have hq : T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 ≤
              2 * T.gaugeL Cg m * (2 * T.pl.sigmaFlat m * T.Nprime m u) *
                (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 := by
            calc T.gaugeL Cg m * ‖T.sepVec m u‖ ^ 2 ≤
                  T.gaugeL Cg m * 1 * (|T.sepPerp m u| + |T.sepPar m u|) ^ 2 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq hG0
              _ ≤ _ := by
                  have : T.gaugeL Cg m * 1 ≤
                      2 * T.gaugeL Cg m * (2 * T.pl.sigmaFlat m * T.Nprime m u) := by
                    nlinarith [hG0]
                  exact mul_le_mul_of_nonneg_right this (by positivity)
          have hl : (Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
              (-(3 * (T.pl.P m).β / 2))) * ‖T.sepVec m u‖
              ≤ 2 * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) * (T.gaugeL Cg m * A) *
                (|T.sepPerp m u| + |T.sepPar m u|) := by
            have hpos : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) *
                (T.gaugeL Cg m * A) :=
              mul_nonneg (mul_nonneg hσ0.le (Real.rpow_nonneg hNpos.le _)) (by linarith)
            calc _ ≤
                  (T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)) * (T.gaugeL Cg m * A)) *
                  (|T.sepPerp m u| + |T.sepPar m u|) := mul_le_mul hεle hδle (norm_nonneg _) hpos
              _ ≤ _ := by nlinarith [mul_nonneg hpos hS0]
          linarith
  · have hcξ' : ContinuousOn (T.xiHat m) (Icc (T.pl.tIn (m + 1)) b') := by
      have : T.xiHat m = fun u ↦ (‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u := funext exiHat
      rw [this]
      exact (hcN.inv₀ (fun u hu ↦ norm_ne_zero_iff.2 (hξ0 u hu))).smul hcξ
    have hcJ : ContinuousOn (T.xiHatPerp m) (Icc (T.pl.tIn (m + 1)) b') := by
      have : T.xiHatPerp m = fun u ↦ Frame.rotJ (T.xiHat m u) := funext fun u ↦ by
        rw [exiHatPerp, exiHat]
      rw [this]
      have hrot : Continuous (Frame.rotJ : R2 → R2) := by
        have : (Frame.rotJ : R2 → R2) = fun v ↦
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(v 1), v 0] := by
          rfl
        rw [this]
        refine (PiLp.continuous_toLp 2 _).comp ?_
        refine continuous_pi (fun i ↦ ?_)
        fin_cases i
        · exact ((PiLp.continuous_apply 2 _ 1)).neg
        · exact (PiLp.continuous_apply 2 _ 0)
      exact hrot.comp_continuousOn hcξ'
    have hcspar : ContinuousOn (fun u ↦
        inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0))
        (Icc (T.pl.tIn (m + 1)) b') := hcJ.inner (hcv0.mono hJ)
    have hcΛD : ContinuousOn (fun u ↦ inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
        inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))) (Icc (T.pl.tIn (m + 1)) b') :=
      (((hcD.mono hJ).clm_apply hcJ).inner hcξ').add (hcJ.inner ((hcD.mono hJ).clm_apply hcξ'))
    have hcΩ : IntervalIntegrable (fun u ↦ Ω u) volume (T.pl.tIn (m + 1)) b' :=
      (hΩc.mono hJ).intervalIntegrable_of_Icc hb'.1
    have hcrem : ContinuousOn (fun u ↦
        inner ℝ (T.xiHatPerp m u)
          ((T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) -
            (T.nbg m u).D u (T.sepVec m u)) +
            (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) -
              Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 +
              Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)))) (Icc (T.pl.tIn (m + 1)) b') := by
      have hsh : ContinuousOn (fun u ↦ Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u))
          (Icc (T.pl.tIn (m + 1)) b') := by
        have e : (fun u ↦ Ω u • Layer.shearCLM (T.pl.xi m u) (T.sepVec m u)) =
            fun u ↦
              Ω u • ((‖T.pl.xi m u‖ ^ 2)⁻¹ •
                (inner ℝ (T.pl.xi m u) (T.sepVec m u) • Frame.rotJ (T.pl.xi m u))) := by
          funext u
          by_cases h : T.pl.xi m u = 0
          · simp [Layer.shearCLM, h]
          · rw [(row11_Lnode_ring_s_cyl_0_aux_shear _ _ h).1]
        rw [e]
        have hrot : Continuous (Frame.rotJ : R2 → R2) := by
          have : (Frame.rotJ : R2 → R2) = fun v ↦
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(v 1), v 0] := by
            rfl
          rw [this]
          refine (PiLp.continuous_toLp 2 _).comp ?_
          refine continuous_pi (fun i ↦ ?_)
          fin_cases i
          · exact ((PiLp.continuous_apply 2 _ 1)).neg
          · exact (PiLp.continuous_apply 2 _ 0)
        have h1 : ContinuousOn (fun u ↦
            inner ℝ (T.pl.xi m u) (T.sepVec m u) • Frame.rotJ (T.pl.xi m u))
            (Icc (T.pl.tIn (m + 1)) b') :=
          ((ContinuousOn.inner (𝕜 := ℝ) hcξ hcδ).smul (hrot.comp_continuousOn hcξ) :)
        have h2 : ContinuousOn (fun u ↦
            (‖T.pl.xi m u‖ ^ 2)⁻¹ • (inner ℝ (T.pl.xi m u) (T.sepVec m u) •
              Frame.rotJ (T.pl.xi m u)))
            (Icc (T.pl.tIn (m + 1)) b') :=
          (((hcN.pow 2).inv₀ (fun u hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hξ0 u hu)))).smul h1 :)
        exact ((hΩc.mono hJ).smul h2 :)
      refine hcJ.inner ?_
      refine (((hcw.mono hJ).sub hcδv).sub ((hcD.mono hJ).clm_apply hcδ)).add
        ((hcδv.sub (hcv0.mono hJ)).add hsh) |>.congr (fun u _ ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    refine ⟨hcspar.intervalIntegrable_of_Icc hb'.1, ?_,
        hαi.mono_set (by rw [uIcc_of_le hb'.1, uIcc_of_le ha]; exact hJ),
      hcrem.intervalIntegrable_of_Icc hb'.1, ?_, ?_, ?_⟩
    · exact (hcΛD.intervalIntegrable_of_Icc hb'.1).sub hcΩ
    · have hb := fun u (hu : u ∈ Icc (T.pl.tIn (m + 1)) b') ↦ (fnodevel u hu).2
      calc (∫ u in (T.pl.tIn (m + 1))..b',
          |inner ℝ (T.xiHatPerp m u) (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)|)
          ≤ ∫ _ in (T.pl.tIn (m + 1))..b',
            T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β) * (T.gaugeL Cg m * A) :=
            intervalIntegral.integral_mono_on hb'.1 ((hcspar.abs).intervalIntegrable_of_Icc hb'.1)
              intervalIntegrable_const hb
        _ = (b' - T.pl.tIn (m + 1)) *
            (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β) * (T.gaugeL Cg m * A)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 2 * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * (T.pl.P m).β) * (T.gaugeL Cg m * A)) :=
            mul_le_mul_of_nonneg_right ftime
              (mul_nonneg (mul_nonneg hσ0.le (Real.rpow_nonneg hNpos.le _)) (by linarith))
        _ = _ := by ring
    · have hnn : ∀ u ∈ Icc (T.pl.tIn (m + 1)) b',
          |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u)) -
            Ω u| ≤
          3 * (|T.pl.Omega m u| + |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
            inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|) := by
        intro u hu
        have h1 := abs_sub (inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))) (Ω u)
        have h2 := hΩabs u (hJ hu)
        linarith [abs_nonneg (inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u)))]
      have hI1 : IntervalIntegrable (fun u ↦
          3 * (|T.pl.Omega m u| + |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|)) volume
            (T.pl.tIn (m + 1)) s :=
        (hΩi.add hΛi.abs).const_mul 3
      calc (∫ u in (T.pl.tIn (m + 1))..b',
          |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u)) - Ω u|)
          ≤ ∫ u in (T.pl.tIn (m + 1))..b',
            3 * (|T.pl.Omega m u| + |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|) :=
            intervalIntegral.integral_mono_on hb'.1
              (((hcΛD.sub (hΩc.mono hJ)).abs).intervalIntegrable_of_Icc hb'.1)
              (hI1.mono_set (by rw [uIcc_of_le hb'.1, uIcc_of_le ha]; exact hJ)) hnn
        _ ≤ ∫ u in (T.pl.tIn (m + 1))..s,
            3 * (|T.pl.Omega m u| + |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|) :=
            intervalIntegral.integral_mono_interval le_rfl hb'.1 hb'.2
              (Filter.Eventually.of_forall fun u ↦ by positivity) hI1
        _ = 3 * ∫ u in (T.pl.tIn (m + 1))..s,
            (|T.pl.Omega m u| + |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u)
                ((T.nbg m u).D u (T.xiHat m u))|) := intervalIntegral.integral_const_mul _ _
        _ ≤ 3 * (20 / T.pl.psi0 (m + 1)) := by linarith [hΛle]
        _ = 20 / (T.pl.psi0 (m + 1) / 3) := by rw [div_div_eq_mul_div]; ring
    · calc (∫ u in (T.pl.tIn (m + 1))..b',
          |inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))|)
          ≤ ∫ u in (T.pl.tIn (m + 1))..s,
            |inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))| :=
            intervalIntegral.integral_mono_interval le_rfl hb'.1 hb'.2
              (Filter.Eventually.of_forall fun u ↦ abs_nonneg _) hαi.abs
        _ ≤ _ := hαle

/-- Bootstrap for the node separation: with the drift hypotheses and a starting separation below
half the bar, `N'|δ_⊥| ≤ driftC (P A)^driftK N^(-1+3β/2)` and
`|δ_⊥| + |δ_∥| ≤ driftC (P A)^driftK N^(-2+2β)`. -/
theorem row11_Lnode_ring_s_unq_2_aux_boot {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (s : ℝ) (Cg : ℝ → ℝ) (Csh A : ℝ) (Ω : ℝ → ℝ)
    (R'' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (ha : T.pl.tIn (m + 1) ≤ s) (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (h0 : 0 ≤ T.pl.tIn (m + 1))
    (hlen : s - T.pl.tIn (m + 1) ≤ 2)
    (hβ : 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80)
    (hNe : Real.exp 1 ≤ T.pl.N m) (hG1 : 1 ≤ T.gaugeL Cg m) (hσ0 : 0 < T.pl.sigmaFlat m)
    (hσN : 1 ≤ T.pl.sigmaFlat m * T.pl.N m) (hψ0 : 0 < T.pl.psi0 m) (hψ1 : 0 < T.pl.psi0 (m + 1))
    (hσle : T.pl.sigmaFlat m ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg m)
    (hψ0le : (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cg m)
    (hψ1le : (T.pl.psi0 (m + 1))⁻¹ ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg m)
    (hA1 : 3 ≤ A) (hAC : |Csh * Real.log (T.pl.N m) ^ Csh| ≤ A)
    (hvn0 : ∀ u ∈ Icc (T.pl.tIn m) s,
      |inner ℝ ((‖R''.xi (T.pl.N m) u‖)⁻¹ • R''.xi (T.pl.N m) u)
          (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)| ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-2 + (T.pl.P m).β / 2))
    (hsite : ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 * (T.pl.P m).β / 2))
    (hresid : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ ∧
      ‖fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ +
          Ω u • Layer.shearCLM (T.pl.xi m u)‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^ (-(3 * (T.pl.P m).β / 2)))
    (hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R''.xiN u = T.pl.xiN m u)
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
      T.pl.uL m t' x = Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t'))
    (hxiT : Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m))
    (hH2 : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u)
    (hV : ∀ u ∈ Icc (T.pl.tIn m) s,
          ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ T.gaugeL Cg m)
    {k : ℕ} (hNK : T.NodeKinematics k s) (hmk : m + 1 ≤ k + 1)
    (hcont9 : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel m u‖ ≤
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β))
    (hdat : ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ∧
      |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| ≤
        T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m)
    (hΩi : IntervalIntegrable (fun u ↦ |T.pl.Omega m u|) volume (T.pl.tIn (m + 1)) s)
    (hΛi : IntervalIntegrable (fun u ↦ inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
      inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))) volume (T.pl.tIn (m + 1)) s)
    (hΛle : (∫ u in (T.pl.tIn (m + 1))..s, (|T.pl.Omega m u| +
      |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|))
        ≤ 20 / T.pl.psi0 (m + 1))
    (hαi : IntervalIntegrable (fun u ↦
          inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))) volume
          (T.pl.tIn (m + 1)) s)
    (hαc : ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
          (Icc (T.pl.tIn (m + 1)) s))
    (hαle : (∫ u in (T.pl.tIn (m + 1))..s,
          |inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))|) ≤ 0.9)
    {E0 : ℝ} (hE0 : 0 ≤ E0) (hE0le : (s - T.pl.tIn (m + 1)) * E0 ≤ 1e-6)
    (hcv0 : ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)
          (Icc (T.pl.tIn (m + 1)) s))
    (hcw : ContinuousOn (fun u ↦ T.Vlt m u (T.nodeRel m u + T.sepVec m u) -
          T.Vlt m u (T.nodeRel m u) +
      Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
          (T.pl.tIn (m + 1)) s))
    (hcD : ContinuousOn (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn (m + 1)) s))
    (hΩc : ContinuousOn Ω (Icc (T.pl.tIn (m + 1)) s))
    (hΩabs : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, |Ω u| ≤ 3 * |T.pl.Omega m u|)
    (hcδv' : ∀ t ∈ Icc (T.pl.tIn (m + 1)) s,
          (∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤
            T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
      ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u))
          (Icc (T.pl.tIn (m + 1)) t))
    (hthr2 : 2 * (Tower.driftC * (T.gaugeL Cg m * A) ^ Tower.driftK) ≤
              T.pl.N m ^ ((T.pl.P m).β / 4))
    (hdat9 : ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) / 2) :
    ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      T.Nprime m u * |T.sepPerp m u| ≤
          Tower.driftC * (T.gaugeL Cg m * A) ^ Tower.driftK * T.pl.N m ^
              (-1 + 3 / 2 * (T.pl.P m).β) ∧
        |T.sepPerp m u| + |T.sepPar m u| ≤
          Tower.driftC * (T.gaugeL Cg m * A) ^ Tower.driftK * T.pl.N m ^
            (-2 + 2 * (T.pl.P m).β) := by
  have hspec := Classical.choose_spec (Classical.choose_spec Tower.node_separation_le)
  obtain ⟨hc0, _, hsep⟩ := hspec
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  set Rb : ℝ := T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) with hRb
  have hRb0 : 0 < Rb := Real.rpow_pos_of_pos hNpos _
  set Q : ℝ := Tower.driftC * (T.gaugeL Cg m * A) ^ Tower.driftK
  have hthr1 : Q ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    have hQ0 : 0 ≤ Q := by have : 0 < Tower.driftC := hc0; positivity
    linarith
  have hsub : Icc (T.pl.tIn (m + 1)) s ⊆ Icc (T.pl.tIn m) s := Icc_subset_Icc_left htin
  have hδc : ContinuousOn (T.sepVec m) (Icc (T.pl.tIn (m + 1)) s) :=
    fun u hu ↦
      (row11_Lnode_ring_s_unq_2_aux_sepODE K χ₀ T m s hNK hmk
        htin h0 R'' huL u hu).continuousWithinAt
  have hnormle : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.sepVec m u‖ ≤
      |T.sepPerp m u| + |T.sepPar m u| := by
    intro u hu
    have hst := (hH2 s ⟨htin.trans ha, le_rfl⟩).2 u (hsub hu)
    have hξ0 : T.pl.xi m u ≠ 0 := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m := by positivity
      exact norm_pos_iff.1 (lt_of_lt_of_le hp hst.1)
    have hu1 : ‖(‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ0)]
    have hdec := row11_Lnode_ring_s_cyl_0_aux_decomp ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)
        (T.sepVec m u) hu1
    have e1 : T.sepPerp m u = inner ℝ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) (T.sepVec m u) := rfl
    have e2 : T.sepPar m u = inner ℝ (Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u))
        (T.sepVec m u) := rfl
    have hJ1 : ‖Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ = 1 := by
      rw [(row11_Lnode_ring_s_cyl_0_aux_J (fun _ ↦ (‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)
          (fun _ ↦ (0 : R2)) 0 0
        (fun t _ ↦ hasDerivWithinAt_const _ _ _)).2.2.1, hu1]
    calc ‖T.sepVec m u‖ = ‖T.sepPerp m u • ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) +
          T.sepPar m u • Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ := by
            rw [e1, e2]; exact congrArg _ hdec
      _ ≤ ‖T.sepPerp m u • ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ +
          ‖T.sepPar m u • Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ :=
          norm_add_le _ _
      _ = |T.sepPerp m u| + |T.sepPar m u| := by
          have a1 : ‖T.sepPerp m u • ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ = |T.sepPerp m u| := by
            rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
          have a2 : ‖T.sepPar m u • Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ =
              |T.sepPar m u| := by
            rw [norm_smul, hJ1, mul_one, Real.norm_eq_abs]
          rw [a1, a2]
  have hon : ∀ t ∈ Icc (T.pl.tIn (m + 1)) s, (∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤ Rb) →
      ∀ u ∈ Icc (T.pl.tIn (m + 1)) t,
        T.Nprime m u * |T.sepPerp m u| ≤ Q * T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) ∧
        |T.sepPerp m u| + |T.sepPar m u| ≤ Q * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := by
    intro t ht hbar u hu
    have hpkg := row11_Lnode_ring_s_unq_2_aux_pkg K χ₀ T m s Cg Csh A Ω R'' ha htin h0 hlen hβ hNe
        hG1 hσ0 hσN hψ0 hψ1 hσle hψ0le hψ1le hA1 hAC hvn0 hsite hresid hxiN huL hxiT hH2 hV hNK hmk
        hcont9 hdat hΩi hΛi hΛle hαi hαc hαle hE0 hE0le hcv0 hcw hcD hΩc hΩabs t ht hbar
        (hcδv' t ht hbar)
    have h := hsep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpkg hthr1
    exact ⟨h.1 u hu, h.2.2 u hu⟩
  have hreopen : Q * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) ≤ Rb / 2 := by
    have he : T.pl.N m ^ ((T.pl.P m).β / 4) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) = Rb := by
      rw [hRb, ← Real.rpow_add hNpos]; congr 1; ring
    have := mul_le_mul_of_nonneg_right hthr2 (Real.rpow_nonneg hNpos.le (-2 + 2 * (T.pl.P m).β))
    rw [mul_assoc, he] at this
    linarith
  have hall := row11_Lnode_ring_s_cyl_0_aux_barrier (T.sepVec m) (T.pl.tIn (m + 1)) s Rb ha hRb0 hδc
    (by linarith [hdat9]) (fun t ht hbar u hu ↦
      ((hnormle u ⟨hu.1, hu.2.trans ht.2⟩).trans (hon t ht hbar u hu).2).trans hreopen)
  intro u hu
  exact hon s ⟨ha, le_rfl⟩ (fun v hv ↦ (hall v hv).trans (by linarith)) u hu

/-- With `|μ| ≤ 10⁻⁷` and `y = e^(-μ) x` or `y = x`, `x ≤ 3y`. -/
theorem row11_Lnode_ring_s_unq_2_aux_conj (x y μ : ℝ) (hμ : |μ| ≤ 1e-7) (hx : 0 ≤ x)
    (h : y = Real.exp (-μ) * x ∨ y = x) : x ≤ 3 * y := by
  rcases h with h | h
  · rw [h]
    have he : 1 ≤ 3 * Real.exp (-μ) := by cega
    nlinarith only [he, hx]
  · rw [h]; linarith

set_option maxHeartbeats 800000 in
-- 467395 heartbeats: 12 `simp`, 6 `linarith`, 2 `omega`; 161-line proof, 27-line statement
/-- Continuity facts for the separation equation: right-hand side, node background gradient and
shear are continuous, and the layer velocity is differentiable near the centre. -/
theorem row11_Lnode_ring_s_unq_2_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (s : ℝ) {k : ℕ} (hNK : T.NodeKinematics k s)
    (hmk' : m + 1 ≤ k + 1)
    (R'' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (hs : T.pl.tIn m ≤ s) (htin : T.pl.tIn m ≤ T.pl.tIn (m + 1)) (h0 : 0 ≤ T.pl.tIn (m + 1))
    (hβ2 : (T.pl.P m).β ≤ 1 / 80) (hN1 : 1 ≤ T.pl.N m) (hNsmall : (T.pl.N m)⁻¹ ≤ g.r₀ / 2)
    (hwf : (T.nbg m s).WellFormed)
    (hsm : ∀ u ∈ Icc (T.pl.tIn m) s,
      ContDiffOn ℝ ∞ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u)
        (Layer.halfPlaneN g ((T.nbg m s).xc u)))
    (huL : ∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
      T.pl.uL m t' x = Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ t'
        (x - T.nodeRel m t')) :
    (∀ t ∈ Icc (T.pl.tIn (m + 1)) s,
        (∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
        ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u))
          (Icc (T.pl.tIn (m + 1)) t)) ∧
    ContinuousOn (fun u ↦ T.Vlt m u (T.nodeRel m u + T.sepVec m u) - T.Vlt m u (T.nodeRel m u) +
        Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
          (T.pl.tIn (m + 1)) s) ∧
    ContinuousOn (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn (m + 1)) s) ∧
    ContinuousOn (fun u ↦ R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u)
        (Icc (T.pl.tIn (m + 1)) s) ∧
    (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
        DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ) := by
  have hcδv' : ∀ t ∈ Icc (T.pl.tIn (m + 1)) s,
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) t, ‖T.sepVec m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
      ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u))
        (Icc (T.pl.tIn (m + 1)) t) := by
    intro t ht hbar
    have hts : Icc (T.pl.tIn (m + 1)) t ⊆ Icc (T.pl.tIn (m + 1)) s := Icc_subset_Icc_right ht.2
    have hδc : ContinuousOn (T.sepVec m) (Icc (T.pl.tIn (m + 1)) t) := fun u hu ↦
      ((row11_Lnode_ring_s_unq_2_aux_sepODE K χ₀ T m s hNK hmk' htin
        h0 R'' huL u (hts hu)).continuousWithinAt).mono hts
    have hUid : ∀ u ∈ Icc (T.pl.tIn m) s, ∀ x,
        T.Vlt m u (T.nodeRel m u + x) = (T.nbg m s).U u x + T.Vlt m u (T.nodeRel m u) := by
      intro u hu x
      have hrest := hwf.restU u hu
      have hUux : (T.nbg m s).U u x = T.Vlt m u (T.nodeRel m u + x) -
          derivWithin (T.node m) (Icc (T.pl.tIn m) s) u := by
        simp [Tower.TowerData.nbg, min_eq_left hu.2, max_eq_left hu.1]
      have hUu0 : (T.nbg m s).U u 0 = T.Vlt m u (T.nodeRel m u) -
          derivWithin (T.node m) (Icc (T.pl.tIn m) s) u := by
        simp [Tower.TowerData.nbg, min_eq_left hu.2, max_eq_left hu.1]
      rw [hUu0] at hrest
      rw [hUux, show derivWithin (T.node m) (Icc (T.pl.tIn m) s) u = T.Vlt m u (T.nodeRel m u) from
        (sub_eq_zero.mp hrest).symm]
      abel
    have hmemδ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) t, T.sepVec m u ∈
        Layer.halfPlaneN g ((T.nbg m s).xc u) := by
      intro u hu
      have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2.trans ht.2⟩
      have hnode : ‖(T.nbg m s).xc u‖ ≤ g.R₀ / 2 := hwf.node_ok u hu'
      have hsmall : ‖T.sepVec m u‖ ≤ g.r₀ / 2 := by
        have h1 : T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ2])
        rw [Real.rpow_neg_one] at h1
        exact (hbar u hu).trans (h1.trans hNsmall)
      change 0 < g.r₀ + ((T.nbg m s).xc u + T.sepVec m u) 1
      have h1 : |((T.nbg m s).xc u + T.sepVec m u) 1| ≤ ‖(T.nbg m s).xc u + T.sepVec m u‖ := by
        have := PiLp.norm_apply_le ((T.nbg m s).xc u + T.sepVec m u) 1; simpa using this
      have h2 : ‖(T.nbg m s).xc u + T.sepVec m u‖ ≤ g.R₀ / 2 + g.r₀ / 2 :=
        (norm_add_le _ _).trans (add_le_add hnode hsmall)
      have h3 := (abs_le.mp (h1.trans h2)).1
      linarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
    have hg : ContinuousOn (fun u ↦ ((u, T.sepVec m u) : ℝ × R2)) (Icc (T.pl.tIn (m + 1)) t) :=
      continuousOn_id.prodMk hδc
    have hUδ : ContinuousOn (fun u ↦ (T.nbg m s).U u (T.sepVec m u))
        (Icc (T.pl.tIn (m + 1)) t) := by
      exact hwf.smoothU.continuousOn.comp hg (fun u hu ↦
          ⟨⟨htin.trans hu.1, hu.2.trans ht.2⟩, hmemδ u hu⟩)
    have h1 := (hNK.nodes_cont (m + 1) hmk').mono hts
    have h2 := (hNK.nodes_cont m (by omega)).mono ((Icc_subset_Icc_left htin).trans' hts)
    refine (h1.sub (hUδ.add h2)).congr (fun u hu ↦ ?_)
    have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2.trans ht.2⟩
    have hrel : T.nodeRel (m + 1) u = T.nodeRel m u + T.sepVec m u := by
      unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
    have hVs : T.Vlt (m + 1) u (T.nodeRel (m + 1) u) =
        T.Vlt m u (T.nodeRel (m + 1) u) + T.pl.uL m u (T.nodeRel (m + 1) u) := by
      simp [Tower.TowerData.Vlt, Finset.sum_range_succ, add_assoc]
    have hw : T.pl.uL m u (T.nodeRel (m + 1) u) =
        Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u) := by
      cas
    change _ = T.Vlt (m + 1) u (T.nodeRel (m + 1) u) -
        ((T.nbg m s).U u (T.sepVec m u) + T.Vlt m u (T.nodeRel m u))
    rw [← hUid u hu', hVs, hw, hrel]
    abel
  have hcw : ContinuousOn (fun u ↦ T.Vlt m u (T.nodeRel m u + T.sepVec m u) -
      T.Vlt m u (T.nodeRel m u) +
      Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u (T.sepVec m u)) (Icc
        (T.pl.tIn (m + 1)) s) := by
    have h1 := hNK.nodes_cont (m + 1) hmk'
    have h2 := (hNK.nodes_cont m (by omega)).mono (Icc_subset_Icc_left htin)
    refine (h1.sub h2).congr (fun u hu ↦ ?_)
    have hrel : T.nodeRel (m + 1) u = T.nodeRel m u + T.sepVec m u := by
      unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
    have hVs : T.Vlt (m + 1) u (T.nodeRel (m + 1) u) =
        T.Vlt m u (T.nodeRel (m + 1) u) + T.pl.uL m u (T.nodeRel (m + 1) u) := by
      simp [Tower.TowerData.Vlt, Finset.sum_range_succ, add_assoc]
    change _ = T.Vlt (m + 1) u (T.nodeRel (m + 1) u) - T.Vlt m u (T.nodeRel m u)
    rw [hVs, huL u ⟨htin.trans hu.1, hu.2⟩, hrel, add_sub_cancel_left]
    abel
  have hcD : ContinuousOn (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn (m + 1)) s) := by
    have hlt : (T.nbg m s).tIn < (T.nbg m s).τ := hwf.tIn_lt
    have hVopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      have : Ring3D.halfPlane (3 * g.r₀ / 4) = (fun x : R2 ↦ x 1) ⁻¹' Ioi (-(3 * g.r₀ / 4)) := by
        rfl
      rw [this]; exact (PiLp.continuous_apply 2 _ 1).isOpen_preimage _ isOpen_Ioi
    have hV0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
      simp [Ring3D.halfPlane]; linarith [g.r₀_pos]
    have hsub : ∀ z : ℝ × R2, z ∈ Icc (T.pl.tIn m) s ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) →
        z.2 ∈ Layer.halfPlaneN g ((T.nbg m s).xc z.1) := by
      intro z hz
      have hnode : ‖(T.nbg m s).xc z.1‖ ≤ g.R₀ / 2 := hwf.node_ok z.1 hz.1
      have h1 : |((T.nbg m s).xc z.1) 1| ≤ ‖(T.nbg m s).xc z.1‖ := by
        have := PiLp.norm_apply_le ((T.nbg m s).xc z.1) 1; simpa using this
      have h2 := (abs_le.mp (h1.trans hnode)).1
      have h3 : -(3 * g.r₀ / 4) < z.2 1 := by simpa [Ring3D.halfPlane] using hz.2
      change 0 < g.r₀ + ((T.nbg m s).xc z.1 + z.2) 1
      simp only [PiLp.add_apply]
      linarith [g.R₀_le, g.r₀_pos]
    have hU2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m s).U z.1 z.2)
        (Icc (T.pl.tIn m) s ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      exact hwf.smoothU.mono (fun z hz ↦ ⟨hz.1, hsub z hz⟩)
    have hsl :=
      (Kit.fderiv_slice_contDiffOn_open (fun t x ↦ (T.nbg m s).U t x)
          (T.pl.tIn m) s hlt _ hVopen hU2).2
    have hg0 : ContinuousOn (fun u ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T.pl.tIn (m + 1)) s) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps0 : MapsTo (fun u ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T.pl.tIn (m + 1)) s)
        (Icc (T.pl.tIn m) s ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
          fun u hu ↦ ⟨⟨htin.trans hu.1, hu.2⟩, hV0⟩
    have hc := hsl.continuousOn.comp hg0 hmaps0
    refine hc.congr (fun u hu ↦ ?_)
    have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
    have hUs : (T.nbg m s).U u = fun x ↦ T.Vlt m u (T.nodeRel m u + x) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) s) u := by
      funext x; simp [Tower.TowerData.nbg, min_eq_left hu'.2, max_eq_left hu'.1]
    change (T.nbg m u).D u = fderiv ℝ ((T.nbg m s).U u) 0
    rw [row11_Lnode_ring_s_unq_2_aux_D T m u hu'.1, hUs, fderiv_sub_const,
        fderiv_comp_add_left, add_zero]
  have hΩc : ContinuousOn (fun u ↦
      R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed u)
      (Icc (T.pl.tIn (m + 1)) s) := by
    have htI : (T.nbg m s).tIn ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := ⟨le_rfl, hs⟩
    have hR : ContinuousOn (fun u ↦ R''.Rhat u (T.nbg m s).tIn) (Icc (T.pl.tIn m) s) :=
      fun u hu ↦ (R''.prop.eqn _ htI u hu).continuousWithinAt
    have hwD : ContinuousOn (fun u ↦ R''.whatD u) (Icc (T.pl.tIn (m + 1)) s) := by
      have h1 : ContinuousOn (fun u ↦ R''.Rhat u (T.nbg m s).tIn (e 0)) (Icc (T.pl.tIn m) s) :=
        hR.clm_apply continuousOn_const
      exact ((PiLp.continuous_apply 2 _ 1).comp_continuousOn h1).mono (Icc_subset_Icc_left htin)
    have hw : Continuous (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) :=
      (Layer.ramp_hasDerivAt Pr (T.nbg m s).toBackground (T.pl.N (m - 1)) 0).1.continuous
    unfold Layer.NodeRecipeKin.Omega
    exact continuousOn_const.mul (((hw.continuousOn.mul continuousOn_const)).mul hwD)
  have hdiffv : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤
      T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ := by
    intro u hu δ hδ
    have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
    have hco := hsm u hu'
    have hnode : ‖(T.nbg m s).xc u‖ ≤ g.R₀ / 2 := hwf.node_ok u hu'
    have hsmall : ‖δ‖ ≤ g.r₀ / 2 := by
      have h1 : T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ2])
      rw [Real.rpow_neg_one] at h1
      exact hδ.trans (h1.trans hNsmall)
    have hmem : δ ∈ Layer.halfPlaneN g ((T.nbg m s).xc u) := by
      change 0 < g.r₀ + ((T.nbg m s).xc u + δ) 1
      have h1 : |((T.nbg m s).xc u + δ) 1| ≤ ‖(T.nbg m s).xc u + δ‖ := by
        have := PiLp.norm_apply_le ((T.nbg m s).xc u + δ) 1; simpa using this
      have h2 : ‖(T.nbg m s).xc u + δ‖ ≤ g.R₀ / 2 + g.r₀ / 2 :=
        (norm_add_le _ _).trans (add_le_add hnode hsmall)
      have h3 := (abs_le.mp (h1.trans h2)).1
      linarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
    have hopen : IsOpen (Layer.halfPlaneN g ((T.nbg m s).xc u)) := by
      have : Layer.halfPlaneN g ((T.nbg m s).xc u) =
          (fun x : R2 ↦ g.r₀ + ((T.nbg m s).xc u + x) 1) ⁻¹' Ioi 0 := by
        rfl
      rw [this]
      exact (continuous_const.add
          ((PiLp.continuous_apply 2 _ 1).comp (continuous_const.add continuous_id))).isOpen_preimage
        _ isOpen_Ioi
    exact (hco.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  exact ⟨hcδv', hcw, hcD, hΩc, hdiffv⟩

end Tower
end EulerBlowup.Ring
