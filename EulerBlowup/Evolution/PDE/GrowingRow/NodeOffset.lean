/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.CovectorRates
import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Evolution.PDE.Rows
import CAS.CEGA

/-!
# Growth of the offset of the child node

A Grönwall bound with zero start and a variable rate (`norm_le_mul_exp_of_norm_deriv_le_mul_add`),
and the growth of a path from `0` driven by a velocity gradient, a shear and a forcing
(`row13_growing_ring_s_lit3_4_aux_growthV`). For a gradient made of a rotation, a trace and shears
along the crests of the older layers the cross pairing is controlled
(`row13_growing_ring_s_lit3_4_aux_comm`), which bounds the offset of the child node from the
centre (`row13_growing_ring_s_lit3_4_aux_coreV`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Grönwall with variable rate and zero start: `‖y'‖ ≤ K‖y‖ + ε` and `y(a) = 0` give
`‖y(t)‖ ≤ ε (t - a) e^(P(t))` for a nonnegative primitive `P` of `K`. -/
private theorem norm_le_mul_exp_of_norm_deriv_le_mul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {y y' : ℝ → E} {P K : ℝ → ℝ} {a b ε : ℝ} (hε : 0 ≤ ε)
    (hcont : ContinuousOn y (Icc a b))
    (hder : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hPc : ContinuousOn P (Icc a b)) (hP : ∀ t ∈ Ico a b, HasDerivWithinAt P (K t) (Icc a b) t)
    (hPnn : ∀ t ∈ Icc a b, 0 ≤ P t)
    (hbound : ∀ t ∈ Ico a b, ‖y' t‖ ≤ K t * ‖y t‖ + ε) (h0 : y a = 0) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ ε * (t - a) * Real.exp (P t) := by
  have key : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Icc a b, ‖y t‖ ≤ (ε + δ) * (t - a) * Real.exp (P t) := by
    intro δ hδ
    have hB : ContinuousOn (fun t ↦ (ε + δ) * (t - a) * Real.exp (P t)) (Icc a b) :=
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul (hPc.rexp))
    have hB' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t ↦ (ε + δ) * (t - a) * Real.exp (P t))
        ((ε + δ) * Real.exp (P t) + K t * ((ε + δ) * (t - a) * Real.exp (P t))) (Ici t) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun t ↦ (ε + δ) * (t - a)) (ε + δ) (Icc a b) t := by cas
      have h2 : HasDerivWithinAt (fun t ↦ Real.exp (P t)) (Real.exp (P t) * K t) (Icc a b) t :=
        (hP t ht).exp
      have h := h1.mul h2
      have h' : HasDerivWithinAt (fun t ↦ (ε + δ) * (t - a) * Real.exp (P t))
          ((ε + δ) * Real.exp (P t) + K t * ((ε + δ) * (t - a) * Real.exp (P t))) (Icc a b) t := by
        refine h.congr_deriv ?_; ring
      exact h'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
    have hder' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t := fun t ht ↦
      (hder t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
    have ha : ‖y a‖ ≤ (ε + δ) * (a - a) * Real.exp (P a) := by rw [h0, norm_zero, sub_self]; simp
    refine fun t ht ↦ image_norm_le_of_norm_deriv_right_lt_deriv_boundary' hcont hder'
        ha hB hB' ?_ ht
    intro t ht hEq
    have hP1 : 1 ≤ Real.exp (P t) := Real.one_le_exp (hPnn t ⟨ht.1, ht.2.le⟩)
    calc ‖y' t‖ ≤ K t * ‖y t‖ + ε := hbound t ht
      _ = K t * ((ε + δ) * (t - a) * Real.exp (P t)) + ε := by rw [hEq]
      _ < K t * ((ε + δ) * (t - a) * Real.exp (P t)) + (ε + δ) * Real.exp (P t) := by nlinarith
      _ = (ε + δ) * Real.exp (P t) + K t * ((ε + δ) * (t - a) * Real.exp (P t)) := by ring
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta, h0, norm_zero, sub_self]; simp
  by_contra hc
  push Not at hc
  have hD : 0 < ‖y t‖ - ε * (t - a) * Real.exp (P t) := by linarith
  have hδ0 : 0 < (‖y t‖ - ε * (t - a) * Real.exp (P t)) / (2 * ((t - a) * Real.exp (P t))) :=
    div_pos hD (by positivity)
  have h := key _ hδ0 t ht
  have hmul : (‖y t‖ - ε * (t - a) * Real.exp (P t)) / (2 * ((t - a) * Real.exp (P t))) *
      ((t - a) * Real.exp (P t)) =
      (‖y t‖ - ε * (t - a) * Real.exp (P t)) / 2 := by grind
  have hexp : (ε + (‖y t‖ - ε * (t - a) * Real.exp (P t)) / (2 * ((t - a) * Real.exp (P t)))) *
      (t - a) * Real.exp (P t) =
      ε * (t - a) * Real.exp (P t) + (‖y t‖ - ε * (t - a) * Real.exp (P t)) /
        (2 * ((t - a) * Real.exp (P t))) * ((t - a) * Real.exp (P t)) := by
    linarith
  rw [hexp, hmul] at h
  linarith

/-- `⟪ξ, y⟫² + ⟪ξ^⊥, y⟫² = ‖ξ‖² ‖y‖²` in `R2`. -/
private theorem row13_growing_ring_s_lit3_4_aux_lagrange (ξ y : R2) :
    inner ℝ ξ y ^ 2 + inner ℝ (Layer.perp ξ) y ^ 2 = ‖ξ‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq ξ, EuclideanSpace.norm_eq y, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Layer.perp, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- Growth bound for the offset of the child node: a path `y` from 0 driven by `D y` plus the shear
plus forcing, with the cross coefficients bounded, stays below
`(2 + L₁ + L)(M/m) e^(4 + L₂) ε (t - a)`. -/
private theorem row13_growing_ring_s_lit3_4_aux_growthV {a b : ℝ} {ξ ξd y E f : ℝ → R2}
    {D : ℝ → (R2 →L[ℝ] R2)}
    {Om ρ₁ ρ₂ Λ : ℝ → ℝ} (η κ₁ κ₂ ε L L₁ L₂ m M : ℝ)
    (hη : 0 ≤ η) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁)
    (hL₂ : 0 ≤ L₂) (hm : 0 < m) (hmM : m ≤ M)
    (hξ : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (ξd t) (Icc a b) t)
    (hξd : ∀ t ∈ Icc a b, ∀ v : R2, inner ℝ (ξd t) v = -inner ℝ (ξ t) (D t v))
    (hξm : ∀ t ∈ Icc a b, m ≤ ‖ξ t‖ ∧ ‖ξ t‖ ≤ M)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (D t (y t) +
      (Om t * inner ℝ ((‖ξ t‖)⁻¹ • ξ t) (y t)) • Layer.perp ((‖ξ t‖)⁻¹ • ξ t) + E t +
        f t) (Icc a b) t)
    (hq : ∀ t ∈ Icc a b, |inner ℝ (ξ t) (D t (Layer.perp (y t))) +
      inner ℝ (Layer.perp (ξ t)) (D t (y t))| ≤
      ρ₁ t * |inner ℝ (ξ t) (y t)| + ρ₂ t * |inner ℝ (Layer.perp (ξ t)) (y t)|)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ₁ t ∧ 0 ≤ ρ₂ t ∧ ρ₁ t * (b - a) ≤ L₁ ∧ ρ₂ t * (b - a) ≤ L₂)
    (hΛ : ∀ t ∈ Ico a b, HasDerivWithinAt Λ (|Om t|) (Icc a b) t) (hΛ0 : Λ a = 0)
    (hΛc : ContinuousOn Λ (Icc a b))
    (hΛnn : ∀ t ∈ Icc a b, 0 ≤ Λ t) (hΛL : ∀ t ∈ Icc a b, Λ t ≤ L)
    (hEα : ∀ t ∈ Icc a b, |inner ℝ (ξ t) (E t)| ≤ κ₁ * |inner ℝ (ξ t) (y t)| +
      κ₂ * |inner ℝ (Layer.perp (ξ t)) (y t)| + M * η * ‖y t‖)
    (hEβ : ∀ t ∈ Icc a b, |inner ℝ (Layer.perp (ξ t)) (E t)| ≤ M * (κ₁ + η) * ‖y t‖)
    (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ ε)
    (hk1 : (κ₁ + 2 * (κ₁ + η) * (M / m)) * (b - a) ≤ 2) (hk2 : κ₂ * (2 + L₁ + L) * (b - a) ≤ 1 / 2)
    (hk3 : η * (M / m) * (2 + L₁ + L) * (b - a) ≤ 1 / 2) (h0 : y a = 0) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ (2 + L₁ + L) * (M / m) * Real.exp (4 + L₂) * ε * (t - a) := by
  intro t ht
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have hcomp : ∀ τ ∈ Icc a b, ‖y τ‖ ≤
      (|inner ℝ (ξ τ) (y τ)| + |inner ℝ (Layer.perp (ξ τ)) (y τ)|) / m ∧
      |inner ℝ (ξ τ) (y τ)| ≤ M * ‖y τ‖ ∧ |inner ℝ (Layer.perp (ξ τ)) (y τ)| ≤ M * ‖y τ‖ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hξm τ hτ
    set A := inner ℝ (ξ τ) (y τ); set B := inner ℝ (Layer.perp (ξ τ)) (y τ)
    have hlag := row13_growing_ring_s_lit3_4_aux_lagrange (ξ τ) (y τ)
    have hξ0 : 0 < ‖ξ τ‖ := lt_of_lt_of_le hm h1
    have hprod : ‖ξ τ‖ * ‖y τ‖ ≤ |A| + |B| := by
      have h0 : 0 ≤ |A| + |B| := by positivity
      have : (‖ξ τ‖ * ‖y τ‖) ^ 2 ≤ (|A| + |B|) ^ 2 := by
        rw [mul_pow, ← hlag]; nlinarith [abs_nonneg A, abs_nonneg B, sq_abs A, sq_abs B]
      exact (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).1 this
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hm]
      calc ‖y τ‖ * m ≤ ‖y τ‖ * ‖ξ τ‖ := by gcongr
        _ ≤ |A| + |B| := by rw [mul_comm]; exact hprod
    · calc |A| ≤ ‖ξ τ‖ * ‖y τ‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖y τ‖ := by gcongr
    · calc |B| ≤ ‖Layer.perp (ξ τ)‖ * ‖y τ‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ τ‖ * ‖y τ‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
        _ ≤ M * ‖y τ‖ := by gcongr
  have hpξ : ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ Layer.perp (ξ τ)) (Layer.perp (ξd τ)) (Icc a b) τ := by
    intro τ hτ
    have h2 := (Tower.Jop.hasFDerivAt.comp_hasDerivWithinAt τ (hξ τ hτ))
    have hfun : (fun τ ↦ Layer.perp (ξ τ)) = fun τ ↦ Tower.Jop (ξ τ) :=
      funext fun τ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
    rw [hfun]; refine h2.congr_deriv ?_; exact BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _
  have hlevα : ∀ τ ∈ Icc a b, inner ℝ (ξ τ) (Layer.perp ((‖ξ τ‖)⁻¹ • ξ τ)) = 0 := by
    intro τ _
    rw [Tower.frame2D_facts_aux_perp_smul, real_inner_smul_right,
        Tower.frame2D_facts_aux_inner_self_perp, mul_zero]
  have hlevβ : ∀ τ ∈ Icc a b,
      inner ℝ ((‖ξ τ‖)⁻¹ • ξ τ) (y τ) * inner ℝ (Layer.perp (ξ τ)) (Layer.perp ((‖ξ τ‖)⁻¹ • ξ τ)) =
      inner ℝ (ξ τ) (y τ) := by
    intro τ hτ
    have hξ0 : ‖ξ τ‖ ≠ 0 := (lt_of_lt_of_le hm (hξm τ hτ).1).ne'
    rw [Tower.frame2D_facts_aux_perp_smul, real_inner_smul_right,
        Tower.reduced_dressed_prefix_aux_eps23_pp,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hαd : ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ inner ℝ (ξ τ) (y τ)) (inner ℝ (ξ τ) (E τ + f τ)) (Icc a b) τ := by
    intro τ hτ
    have h := (hξ τ hτ).inner ℝ (hy τ hτ)
    refine h.congr_deriv ?_
    rw [hξd τ hτ (y τ)]
    simp only [inner_add_right, real_inner_smul_right, hlevα τ hτ, mul_zero]
    ring
  have hβd : ∀ τ ∈ Icc a b, HasDerivWithinAt (fun τ ↦ inner ℝ (Layer.perp (ξ τ)) (y τ))
      ((inner ℝ (ξ τ) (D τ (Layer.perp (y τ))) + inner ℝ (Layer.perp (ξ τ)) (D τ (y τ))) +
        Om τ * inner ℝ (ξ τ) (y τ) +
        inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)) (Icc a b) τ := by
    intro τ hτ
    have h := (hpξ τ hτ).inner ℝ (hy τ hτ)
    refine h.congr_deriv ?_
    rw [Layer.inner_perp_left (ξd τ) (y τ), hξd τ hτ (Layer.perp (y τ))]
    simp only [inner_add_right, real_inner_smul_right]
    rw [← hlevβ τ hτ]
    ring
  set W : ℝ := 1 + L₁ + L with hW
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hW0 : 0 < W := by linarith
  set z : ℝ → ℝ × ℝ := fun τ ↦ (inner ℝ (ξ τ) (y τ), inner ℝ (Layer.perp (ξ τ)) (y τ) / W) with hz
  have hzd : ∀ τ ∈ Icc a b, HasDerivWithinAt z (inner ℝ (ξ τ) (E τ + f τ),
      ((inner ℝ (ξ τ) (D τ (Layer.perp (y τ))) + inner ℝ (Layer.perp (ξ τ)) (D τ (y τ))) +
        Om τ * inner ℝ (ξ τ) (y τ) +
        inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)) / W) (Icc a b) τ :=
    fun τ hτ ↦ (hαd τ hτ).prodMk ((hβd τ hτ).div_const W)
  have hz1 : ∀ τ, |inner ℝ (ξ τ) (y τ)| ≤ ‖z τ‖ := fun τ ↦ by cas
  have hz2 : ∀ τ, |inner ℝ (Layer.perp (ξ τ)) (y τ)| ≤ W * ‖z τ‖ := fun τ ↦ by
    have h := norm_snd_le (z τ)
    simp only [hz, Real.norm_eq_abs, abs_div, abs_of_pos hW0] at h
    rwa [div_le_iff₀ hW0, mul_comm] at h
  have hyle : ∀ τ ∈ Icc a b, ‖y τ‖ ≤ (1 + W) / m * ‖z τ‖ := by
    intro τ hτ
    obtain ⟨h1, -, -⟩ := hcomp τ hτ
    calc ‖y τ‖ ≤ (|inner ℝ (ξ τ) (y τ)| + |inner ℝ (Layer.perp (ξ τ)) (y τ)|) / m := h1
      _ ≤ (‖z τ‖ + W * ‖z τ‖) / m := by gcongr; exacts [hz1 τ, hz2 τ]
      _ = (1 + W) / m * ‖z τ‖ := by ring
  set Kα : ℝ := κ₁ + κ₂ * W + M * (η * ((1 + W) / m)) with hKα
  set Kβ : ℝ := M * ((κ₁ + η) * ((1 + W) / m)) with hKβ
  have hEfα : ∀ τ ∈ Icc a b, |inner ℝ (ξ τ) (E τ + f τ)| ≤ Kα * ‖z τ‖ + M * ε := by
    intro τ hτ
    have hξM : ‖ξ τ‖ ≤ M := (hξm τ hτ).2
    have h1 := hEα τ hτ
    have h2 : |inner ℝ (ξ τ) (f τ)| ≤ M * ε :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hξM (hf τ hτ) (norm_nonneg _) hMpos.le)
    rw [inner_add_right]
    refine (abs_add_le _ _).trans ?_
    have h3 : κ₁ * |inner ℝ (ξ τ) (y τ)| ≤ κ₁ * ‖z τ‖ := mul_le_mul_of_nonneg_left (hz1 τ) hκ₁
    have h4 : κ₂ * |inner ℝ (Layer.perp (ξ τ)) (y τ)| ≤ κ₂ * (W * ‖z τ‖) :=
      mul_le_mul_of_nonneg_left (hz2 τ) hκ₂
    have h5 : M * η * ‖y τ‖ ≤ M * η * ((1 + W) / m * ‖z τ‖) :=
      mul_le_mul_of_nonneg_left (hyle τ hτ) (by positivity)
    have : κ₁ * |inner ℝ (ξ τ) (y τ)| + κ₂ * |inner ℝ (Layer.perp (ξ τ)) (y τ)| + M * η * ‖y τ‖ ≤
        Kα * ‖z τ‖ := by
      linarith
    linarith
  have hEfβ : ∀ τ ∈ Icc a b, |inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)| ≤ Kβ * ‖z τ‖ + M * ε := by
    intro τ hτ
    have hξM : ‖ξ τ‖ ≤ M := (hξm τ hτ).2
    have h1 := hEβ τ hτ
    have h2 : |inner ℝ (Layer.perp (ξ τ)) (f τ)| ≤ M * ε := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Tower.frame2D_facts_aux_norm_perp]
      exact mul_le_mul hξM (hf τ hτ) (norm_nonneg _) hMpos.le
    rw [inner_add_right]
    refine (abs_add_le _ _).trans ?_
    have h5 : M * (κ₁ + η) * ‖y τ‖ ≤ M * (κ₁ + η) * ((1 + W) / m * ‖z τ‖) :=
      mul_le_mul_of_nonneg_left (hyle τ hτ) (by positivity)
    have : M * (κ₁ + η) * ((1 + W) / m * ‖z τ‖) = Kβ * ‖z τ‖ := by rw [hKβ]; ring
    linarith
  have hbound : ∀ τ ∈ Ico a b, ‖(inner ℝ (ξ τ) (E τ + f τ),
      ((inner ℝ (ξ τ) (D τ (Layer.perp (y τ))) + inner ℝ (Layer.perp (ξ τ)) (D τ (y τ))) +
        Om τ * inner ℝ (ξ τ) (y τ) +
        inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)) / W)‖ ≤
      (Kα + Kβ / W + (ρ₁ τ + |Om τ|) / W + ρ₂ τ) * ‖z τ‖ + M * ε := by
    intro τ hτ
    have hτ' : τ ∈ Icc a b := ⟨hτ.1, hτ.2.le⟩
    obtain ⟨hρ1, hρ2, -, -⟩ := hρ τ hτ'
    have hz0 := norm_nonneg (z τ)
    have hin1 := hEfα τ hτ'
    have hin2 := hEfβ τ hτ'
    have hnn : 0 ≤ (Kβ / W + (ρ₁ τ + |Om τ|) / W + ρ₂ τ) * ‖z τ‖ := by positivity
    have e1 : |inner ℝ (ξ τ) (E τ + f τ)| ≤ (Kα + Kβ / W + (ρ₁ τ + |Om τ|) / W + ρ₂ τ) *
        ‖z τ‖ + M * ε := by
      linarith
    have e2 : |((inner ℝ (ξ τ) (D τ (Layer.perp (y τ))) + inner ℝ (Layer.perp (ξ τ)) (D τ (y τ))) +
        Om τ * inner ℝ (ξ τ) (y τ) +
        inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)) / W| ≤ (Kα + Kβ / W + (ρ₁ τ + |Om τ|) / W +
          ρ₂ τ) * ‖z τ‖ + M * ε := by
      rw [abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
      have hq' := hq τ hτ'
      have h3 : |(inner ℝ (ξ τ) (D τ (Layer.perp (y τ))) + inner ℝ (Layer.perp (ξ τ)) (D τ (y τ))) +
          Om τ * inner ℝ (ξ τ) (y τ) +
          inner ℝ (Layer.perp (ξ τ)) (E τ + f τ)| ≤
          (ρ₁ τ * |inner ℝ (ξ τ) (y τ)| + ρ₂ τ * |inner ℝ (Layer.perp (ξ τ)) (y τ)|) +
            |Om τ| * |inner ℝ (ξ τ) (y τ)| +
            (Kβ * ‖z τ‖ + M * ε) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq' ?_)) hin2)
        rw [abs_mul]
      refine h3.trans ?_
      have h4 : ρ₁ τ * |inner ℝ (ξ τ) (y τ)| ≤ ρ₁ τ * ‖z τ‖ := mul_le_mul_of_nonneg_left (hz1 τ) hρ1
      have h5 : ρ₂ τ * |inner ℝ (Layer.perp (ξ τ)) (y τ)| ≤ ρ₂ τ * (W * ‖z τ‖) :=
        mul_le_mul_of_nonneg_left (hz2 τ) hρ2
      have h6 : |Om τ| * |inner ℝ (ξ τ) (y τ)| ≤ |Om τ| * ‖z τ‖ :=
        mul_le_mul_of_nonneg_left (hz1 τ) (abs_nonneg _)
      have h5' : ρ₂ τ * |inner ℝ (Layer.perp (ξ τ)) (y τ)| ≤ ρ₂ τ * W * ‖z τ‖ := by
        rw [mul_assoc]; exact h5
      have hR : ((Kα + Kβ / W + (ρ₁ τ + |Om τ|) / W + ρ₂ τ) * ‖z τ‖ + M * ε) * W =
          Kα * W * ‖z τ‖ + Kβ * ‖z τ‖ + (ρ₁ τ * ‖z τ‖ + |Om τ| * ‖z τ‖) + ρ₂ τ * W * ‖z τ‖ +
            M * ε * W := by
        field_simp
      rw [hR]
      have h8 : M * ε ≤ M * ε * W := le_mul_of_one_le_right (by positivity) hW1
      have h9 : 0 ≤ Kα * W * ‖z τ‖ := by positivity
      linarith [h4, h5', h6]
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; exact e1) (by rw [Real.norm_eq_abs]; exact e2)
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta, h0, norm_zero, sub_self, mul_zero]
  have hba : 0 < b - a := by linarith [ht.2]
  set Kc : ℝ := Kα + Kβ / W + (L₁ / (b - a)) / W + L₂ / (b - a) with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hKτ : ∀ τ ∈ Ico a b, Kα + Kβ / W + (ρ₁ τ + |Om τ|) / W + ρ₂ τ ≤ Kc + |Om τ| / W := by
    intro τ hτ
    obtain ⟨-, -, hρ1L, hρ2L⟩ := hρ τ ⟨hτ.1, hτ.2.le⟩
    have h0 : ρ₁ τ ≤ L₁ / (b - a) := by rw [le_div_iff₀ hba]; exact hρ1L
    have h1 : (ρ₁ τ + |Om τ|) / W = ρ₁ τ / W + |Om τ| / W := by ring
    have h1' : ρ₁ τ / W ≤ (L₁ / (b - a)) / W := div_le_div_of_nonneg_right h0 hW0.le
    have h2 : ρ₂ τ ≤ L₂ / (b - a) := by rw [le_div_iff₀ hba]; exact hρ2L
    rw [hKc, h1]; linarith
  set P : ℝ → ℝ := fun τ ↦ Kc * (τ - a) + Λ τ / W with hPdef
  have hPc : ContinuousOn P (Icc a b) := by
    rw [hPdef]; exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
        (hΛc.div_const W)
  have hPd : ∀ τ ∈ Ico a b, HasDerivWithinAt P (Kc + |Om τ| / W) (Icc a b) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun τ ↦ Kc * (τ - a)) Kc (Icc a b) τ := by cas
    have h2 := (hΛ τ hτ).div_const W
    exact h1.add h2
  have hP0 : P a = 0 := by simp only [hPdef, sub_self, mul_zero, hΛ0, zero_div, add_zero]
  have hPnn : ∀ τ ∈ Icc a b, 0 ≤ P τ := fun τ hτ ↦ by
    simp only [hPdef]; exact add_nonneg (mul_nonneg hKc0 (by linarith [hτ.1]))
        (div_nonneg (hΛnn τ hτ) hW0.le)
  have hcont : ContinuousOn z (Icc a b) := fun τ hτ ↦ (hzd τ hτ).continuousWithinAt
  have hz0 : z a = 0 := by cas
  have hMε : 0 ≤ M * ε := by positivity
  have hG := norm_le_mul_exp_of_norm_deriv_le_mul_add hMε hcont (fun τ hτ ↦
      hzd τ ⟨hτ.1, hτ.2.le⟩) hPc hPd hPnn
    (fun τ hτ ↦ (hbound τ hτ).trans (by have := hKτ τ hτ; nlinarith [norm_nonneg (z τ)])) hz0 t ht
  have hPt : P t ≤ 4 + L₂ := by
    have h1 : Kc * (t - a) ≤ Kc * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hKc0
    have h2 : Kc * (b - a) = (Kα + Kβ / W) * (b - a) + (L₁ / W + L₂) := by
      rw [hKc]; field_simp; ring
    have h3 : Λ t / W ≤ L / W := div_le_div_of_nonneg_right (hΛL t ht) hW0.le
    have h4 : L₁ / W + L / W ≤ 1 := by rw [← add_div, div_le_one hW0]; linarith
    have h5 : Kα * (b - a) ≤ κ₁ * (b - a) + 1 / 2 + 1 / 2 := by
      have e1 : M * (η * ((1 + W) / m)) * (b - a) = η * (M / m) * (2 + L₁ + L) * (b - a) := by
        rw [hW]; field_simp; ring
      have e2 : κ₂ * W * (b - a) = κ₂ * (1 + L₁ + L) * (b - a) := by rw [hW]
      have e3 : κ₂ * (1 + L₁ + L) * (b - a) ≤ κ₂ * (2 + L₁ + L) * (b - a) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hκ₂) hba.le
      have e0 : Kα * (b - a) = κ₁ * (b - a) + κ₂ * W * (b - a) + M * (η * ((1 + W) / m)) *
          (b - a) := by rw [hKα]; ring
      rw [e0, e1, e2]; linarith [hk2, hk3, e3]
    have h6 : Kβ / W * (b - a) ≤ 2 * (κ₁ + η) * (M / m) * (b - a) := by
      have e1 : Kβ / W = (κ₁ + η) * (M / m) * ((1 + W) / W) := by rw [hKβ]; field_simp
      have e2 : (1 + W) / W ≤ 2 := by rw [div_le_iff₀ hW0]; linarith
      rw [e1]
      have h :=
        mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ (κ₁ + η) * (M / m))) hba.le
      linarith [h]
    calc P t = Kc * (t - a) + Λ t / W := rfl
      _ ≤ Kc * (b - a) + L / W := add_le_add h1 h3
      _ = (Kα + Kβ / W) * (b - a) + (L₁ / W + L₂) + L / W := by rw [h2]
      _ ≤ 4 + L₂ := by linarith
  have hexp : Real.exp (P t) ≤ Real.exp (4 + L₂) := Real.exp_le_exp.mpr hPt
  calc ‖y t‖ ≤ (1 + W) / m * ‖z t‖ := hyle t ht
    _ ≤ (1 + W) / m * (M * ε * (t - a) * Real.exp (P t)) := by gcongr
    _ ≤ (1 + W) / m * (M * ε * (t - a) * Real.exp (4 + L₂)) := by gcongr
    _ = (2 + L₁ + L) * (M / m) * Real.exp (4 + L₂) * ε * (t - a) := by rw [hW]; field_simp; ring

/-- Decomposition `d = (⟪ξ, d⟫ ξ + ⟪ξ^⊥, d⟫ ξ^⊥)/‖ξ‖²`. -/
private theorem row13_growing_ring_s_lit3_4_aux_decomp (ξ d : R2) (hξ : ξ ≠ 0) :
    d = (‖ξ‖ ^ 2)⁻¹ • (inner ℝ ξ d • ξ + inner ℝ (Layer.perp ξ) d • Layer.perp ξ) := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hn2 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
  ext i
  fin_cases i <;>
  · simp only [Layer.perp, EuclideanSpace.inner_eq_star_dotProduct, e]
    simp only [Fin.zero_eta, Fin.isValue, dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_two,
        neg_smul, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, PiLp.ofLp_single,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, ne_eq,
        zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, mul_neg,
        one_ne_zero, neg_zero, zero_add, smul_add, smul_neg, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, PiLp.single_eq_same, PiLp.single_eq_of_ne, Fin.mk_one]
    rw [hn2] at hn ⊢
    field_simp
    ring

/-- For a gradient made of a rotation, a trace, shears along the crests of the older layers and an
error, the cross pairing `⟪ξ, D d^⊥⟫ + ⟪ξ^⊥, D d⟫` is bounded by the shears and twice the error,
split along `ξ` and `ξ^⊥`. -/
private theorem row13_growing_ring_s_lit3_4_aux_comm (ξ d : R2) (hξ : ξ ≠ 0) (ψd tr : ℝ) (k : ℕ)
    (Om : ℕ → ℝ) (eh : ℕ → R2)
    (heh : ∀ j ∈ Finset.range k, ‖eh j‖ ≤ 1) (Ek D : R2 →L[ℝ] R2)
    (hD : D = ψd • Tower.Jop + tr • ContinuousLinearMap.id ℝ R2 +
      (∑ j ∈ Finset.range k, Om j • ContinuousLinearMap.smulRight
        (innerSL ℝ (eh j)) (Layer.perp (eh j))) + Ek) :
    |inner ℝ ξ (D (Layer.perp d)) + inner ℝ (Layer.perp ξ) (D d)| ≤
      ((∑ j ∈ Finset.range k, |Om j|) + 2 * ‖Ek‖) * |inner ℝ ξ d| +
        (2 * (∑ j ∈ Finset.range k,
          |Om j| * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))|) + 2 * ‖Ek‖) *
          |inner ℝ (Layer.perp ξ) d| := by
  set α := inner ℝ ξ d
  set β := inner ℝ (Layer.perp ξ) d
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hlag : ‖ξ‖ * ‖d‖ ≤ |α| + |β| := by
    have h := row13_growing_ring_s_lit3_4_aux_lagrange ξ d
    have h0 : 0 ≤ |α| + |β| := by positivity
    have : (‖ξ‖ * ‖d‖) ^ 2 ≤ (|α| + |β|) ^ 2 := by
      rw [mul_pow, ← h]; nlinarith [abs_nonneg α, abs_nonneg β, sq_abs α, sq_abs β]
    exact (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).1 this
  have hDv : ∀ v : R2, D v = ψd • Layer.perp v + tr • v +
      (∑ j ∈ Finset.range k, (Om j * inner ℝ (eh j) v) • Layer.perp (eh j)) + Ek v := by
    intro v
    rw [hD]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_id', id,
      sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, smul_smul]
  have hperp2 : Layer.perp (Layer.perp d) = -d := by
    ext i; fin_cases i <;> simp [Layer.perp, e]
  have hq : inner ℝ ξ (D (Layer.perp d)) + inner ℝ (Layer.perp ξ) (D d) =
      ((∑ j ∈ Finset.range k, Om j * inner ℝ (eh j) (Layer.perp d) *
        inner ℝ ξ (Layer.perp (eh j))) +
        (∑ j ∈ Finset.range k, Om j * inner ℝ (eh j) d *
          inner ℝ (Layer.perp ξ) (Layer.perp (eh j)))) +
        (inner ℝ ξ (Ek (Layer.perp d)) + inner ℝ (Layer.perp ξ) (Ek d)) := by
    rw [hDv, hDv, hperp2]
    simp only [inner_add_right, inner_smul_right, inner_neg_right, inner_sum, smul_neg]
    rw [Tower.reduced_dressed_prefix_aux_eps23_pp ξ d,
        Layer.inner_perp_left ξ d]
    ring
  have hq' : inner ℝ ξ (D (Layer.perp d)) + inner ℝ (Layer.perp ξ) (D d) =
      (∑ j ∈ Finset.range k, Om j * (inner ℝ (eh j) (Layer.perp d) * inner ℝ ξ (Layer.perp (eh j)) +
        inner ℝ (eh j) d * inner ℝ (Layer.perp ξ) (Layer.perp (eh j)))) +
        (inner ℝ ξ (Ek (Layer.perp d)) + inner ℝ (Layer.perp ξ) (Ek d)) := by
    rw [hq, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  have hterm : ∀ j ∈ Finset.range k,
      |Om j * (inner ℝ (eh j) (Layer.perp d) * inner ℝ ξ (Layer.perp (eh j)) +
          inner ℝ (eh j) d * inner ℝ (Layer.perp ξ) (Layer.perp (eh j)))| ≤
        |Om j| * |α| + 2 * (|Om j| * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))|) * |β| := by
    intro j hj
    set a := inner ℝ (eh j) ξ with ha
    set b := inner ℝ (eh j) (Layer.perp ξ) with hb
    have hdec := row13_growing_ring_s_lit3_4_aux_decomp ξ d hξ
    have h1 : inner ℝ (eh j) d = (‖ξ‖ ^ 2)⁻¹ * (α * a + β * b) := by
      conv_lhs => rw [hdec]
      simp only [inner_smul_right, inner_add_right]
      all_goals ring
    have h2 : inner ℝ (eh j) (Layer.perp d) = (‖ξ‖ ^ 2)⁻¹ * (α * b - β * a) := by
      conv_lhs => rw [hdec]
      rw [Tower.frame2D_facts_aux_perp_smul, inner_smul_right]
      have : Layer.perp (α • ξ + β • Layer.perp ξ) =
          α • Layer.perp ξ + β • Layer.perp (Layer.perp ξ) := by
        rw [← BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, map_add, map_smul, map_smul,
            BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
          BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
      have hpp : Layer.perp (Layer.perp ξ) = -ξ := by ext i; fin_cases i <;> simp [Layer.perp, e]
      rw [this, hpp, inner_add_right, inner_smul_right, inner_smul_right,
          inner_neg_right, ← ha, ← hb]
      ring
    have h3 : inner ℝ ξ (Layer.perp (eh j)) = -b := by
      rw [real_inner_comm (Layer.perp (eh j)) ξ, Layer.inner_perp_left]
    have h4 : inner ℝ (Layer.perp ξ) (Layer.perp (eh j)) = a := by
      rw [Tower.reduced_dressed_prefix_aux_eps23_pp, real_inner_comm (eh j) ξ]
    rw [h1, h2, h3, h4]
    have hexp : Om j * ((‖ξ‖ ^ 2)⁻¹ * (α * b - β * a) * -b + (‖ξ‖ ^ 2)⁻¹ * (α * a + β * b) * a) =
        Om j * (‖ξ‖ ^ 2)⁻¹ * ((α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2) + 2 * β * a * b) := by ring
    have hab2 : a ^ 2 + b ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have := row13_growing_ring_s_lit3_4_aux_lagrange ξ (eh j)
      rw [real_inner_comm (eh j) ξ, real_inner_comm (eh j) (Layer.perp ξ)] at this
      rw [this]
      have h1' : ‖eh j‖ ^ 2 ≤ 1 := by cas
      nlinarith [sq_nonneg ‖ξ‖]
    have hbk : |b| = ‖ξ‖ * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))| := by
      have hh : inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ)) = (‖ξ‖)⁻¹ * b := by
        rw [Tower.frame2D_facts_aux_perp_smul, inner_smul_right]
      rw [hh, abs_mul, abs_inv, abs_of_pos hξn, ← mul_assoc, mul_inv_cancel₀ hξn.ne', one_mul]
    rw [hexp]
    have hA : |α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2| ≤ |α| * ‖ξ‖ ^ 2 := by
      have : α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2 = α * (a ^ 2 - b ^ 2) := by ring
      rw [this, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [sq_nonneg a, sq_nonneg b, hab2]
    have hB : |2 * β * a * b| ≤ 2 * |β| * ‖ξ‖ * |b| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have : |a| ≤ ‖ξ‖ := by
        calc |a| = |inner ℝ (eh j) ξ| := by rw [ha]
          _ ≤ ‖eh j‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖ξ‖ := by gcongr; exact heh j hj
          _ = ‖ξ‖ := one_mul _
      gcongr
    have hc0 : 0 ≤ |Om j| * (‖ξ‖ ^ 2)⁻¹ := by positivity
    have hXY : |(α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2) + 2 * β * a * b| ≤
        |α| * ‖ξ‖ ^ 2 + 2 * |β| * ‖ξ‖ * |b| :=
      (abs_add_le _ _).trans (add_le_add hA hB)
    have hK : 2 * |β| * ‖ξ‖ * |b| =
        2 * |β| * ‖ξ‖ ^ 2 * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))| := by rw [hbk]; ring
    calc |Om j * (‖ξ‖ ^ 2)⁻¹ * ((α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2) + 2 * β * a * b)|
        = |Om j| * (‖ξ‖ ^ 2)⁻¹ * |(α * (a ^ 2 + b ^ 2) - 2 * α * b ^ 2) + 2 * β * a * b| := by
          norm_num
      _ ≤ |Om j| * (‖ξ‖ ^ 2)⁻¹ * (|α| * ‖ξ‖ ^ 2 + 2 * |β| * ‖ξ‖ * |b|) :=
        mul_le_mul_of_nonneg_left hXY hc0
      _ = |Om j| * |α| + 2 * (|Om j| * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))|) * |β| := by
          rw [hK]; field_simp
  have hEk : |inner ℝ ξ (Ek (Layer.perp d)) + inner ℝ (Layer.perp ξ) (Ek d)| ≤
      2 * ‖Ek‖ * |α| + 2 * ‖Ek‖ * |β| := by
    have e1 : |inner ℝ ξ (Ek (Layer.perp d))| ≤ ‖Ek‖ * (‖ξ‖ * ‖d‖) := by
      calc |inner ℝ ξ (Ek (Layer.perp d))| ≤ ‖ξ‖ * ‖Ek (Layer.perp d)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖Ek‖ * ‖Layer.perp d‖) := by gcongr; exact Ek.le_opNorm _
        _ = ‖Ek‖ * (‖ξ‖ * ‖d‖) := by rw [Tower.frame2D_facts_aux_norm_perp]; ring
    have e2 : |inner ℝ (Layer.perp ξ) (Ek d)| ≤ ‖Ek‖ * (‖ξ‖ * ‖d‖) := by
      calc |inner ℝ (Layer.perp ξ) (Ek d)| ≤ ‖Layer.perp ξ‖ * ‖Ek d‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Layer.perp ξ‖ * (‖Ek‖ * ‖d‖) := by gcongr; exact Ek.le_opNorm _
        _ = ‖Ek‖ * (‖ξ‖ * ‖d‖) := by rw [Tower.frame2D_facts_aux_norm_perp]; ring
    calc |inner ℝ ξ (Ek (Layer.perp d)) + inner ℝ (Layer.perp ξ) (Ek d)| ≤ ‖Ek‖ * (‖ξ‖ * ‖d‖) +
          ‖Ek‖ * (‖ξ‖ * ‖d‖) :=
          (abs_add_le _ _).trans (add_le_add e1 e2)
      _ ≤ ‖Ek‖ * (|α| + |β|) + ‖Ek‖ * (|α| + |β|) := by gcongr
      _ = 2 * ‖Ek‖ * |α| + 2 * ‖Ek‖ * |β| := by ring
  rw [hq']
  calc |(∑ j ∈ Finset.range k,
      Om j * (inner ℝ (eh j) (Layer.perp d) * inner ℝ ξ (Layer.perp (eh j)) +
          inner ℝ (eh j) d * inner ℝ (Layer.perp ξ) (Layer.perp (eh j)))) +
            (inner ℝ ξ (Ek (Layer.perp d)) +
            inner ℝ (Layer.perp ξ) (Ek d))|
      ≤ (∑ j ∈ Finset.range k, |Om j *
        (inner ℝ (eh j) (Layer.perp d) * inner ℝ ξ (Layer.perp (eh j)) +
          inner ℝ (eh j) d * inner ℝ (Layer.perp ξ) (Layer.perp (eh j)))|) +
            |inner ℝ ξ (Ek (Layer.perp d)) +
            inner ℝ (Layer.perp ξ) (Ek d)| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ j ∈ Finset.range k,
        (|Om j| * |α| + 2 * (|Om j| * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))|) * |β|)) +
          (2 * ‖Ek‖ * |α| + 2 * ‖Ek‖ * |β|) := add_le_add (Finset.sum_le_sum hterm) hEk
    _ = ((∑ j ∈ Finset.range k, |Om j|) + 2 * ‖Ek‖) * |α| +
        (2 * (∑ j ∈ Finset.range k,
          |Om j| * |inner ℝ (eh j) (Layer.perp ((‖ξ‖)⁻¹ • ξ))|) + 2 * ‖Ek‖) *
          |β| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.mul_sum]; ring

/-- A normalised vector has norm at most 1. -/
theorem row13_growing_ring_s_lit3_4_aux_unit_le (v : R2) : ‖Tower.unitVec v‖ ≤ 1 := by
  unfold Tower.unitVec
  rcases eq_or_ne v 0 with h | h
  · simp [h]
  · rw [norm_smul, one_div, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- `unitVec v = v/‖v‖`. -/
theorem row13_growing_ring_s_lit3_4_aux_unit_eq (v : R2) :
    Tower.unitVec v = (‖v‖)⁻¹ • v := by
  unfold Tower.unitVec; rw [one_div]

/-- Core bound for the offset of the child node from the centre: it stays below
`(3 + L_O + L_I)(M/m) e^(4 + 3/2) (ε + ε₂)(u - a)`. -/
theorem row13_growing_ring_s_lit3_4_aux_coreV {a b : ℝ} {d : ℝ → R2} {Vf : ℝ → R2 → R2}
    {w f0 sk r : ℝ → R2} {ξ ξd : ℝ → R2}
    {Dk Ek : ℝ → (R2 →L[ℝ] R2)} {ψ trk Om Λ : ℝ → ℝ} {k : ℕ} {om : ℕ → ℝ → ℝ} {eh : ℕ → ℝ → R2}
    (R G₂ Lip ε ε₂ εT εN LO LI m M : ℝ) (hab : a ≤ b) (hR : 0 < R) (hG₂ : 0 ≤ G₂) (hLip : 0 ≤ Lip)
    (hε : 0 ≤ ε) (hε₂ : 0 ≤ ε₂)
    (hεT : 0 ≤ εT) (hεN : 0 ≤ εN) (hLO : 0 ≤ LO) (hLI : 0 ≤ LI) (hm : 0 < m) (hmM : m ≤ M)
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt d (Vf u (d u) - Vf u 0 - w u) (Icc a b) u) (hd0 : d a = 0)
    (hw : ∀ u ∈ Icc a b, w u = f0 u + sk u + r u)
    (hV : ∀ u ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : R2) (2 * R),
      DifferentiableAt ℝ (Vf u) x ∧ DifferentiableAt ℝ (fderiv ℝ (Vf u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (Vf u)) x‖ ≤ G₂)
    (hr : ∀ u ∈ Icc a b, ‖d u‖ ≤ R → ‖r u‖ ≤ Lip * ‖d u‖)
    (hsite : ∀ u ∈ Icc a b, ‖f0 u‖ ≤ ε)
    (hsk : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ‖d u‖ ≤ R) → ∀ u ∈ Icc a t, ‖sk u‖ ≤ ε₂)
    (hξ : ∀ u ∈ Icc a b, HasDerivWithinAt ξ (ξd u) (Icc a b) u)
    (hξd : ∀ u ∈ Icc a b, ∀ v : R2, inner ℝ (ξd u) v = -inner ℝ (ξ u) (Dk u v))
    (hξm : ∀ u ∈ Icc a b, m ≤ ‖ξ u‖ ∧ ‖ξ u‖ ≤ M)
    (hDk : ∀ u ∈ Icc a b, Dk u = ψ u • Tower.Jop + trk u • ContinuousLinearMap.id ℝ R2 +
      (∑ j ∈ Finset.range k, om j u • ContinuousLinearMap.smulRight
        (innerSL ℝ (eh j u)) (Layer.perp (eh j u))) + Ek u)
    (heh : ∀ u ∈ Icc a b, ∀ j ∈ Finset.range k, ‖eh j u‖ ≤ 1)
    (hEk : ∀ u ∈ Icc a b, ‖Ek u‖ * (b - a) ≤ 1 / 2)
    (hT2t : ∀ u ∈ Icc a b, ‖fderiv ℝ (Vf u) 0 - Dk u -
      Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
        (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))‖ ≤ εT)
    (hT2n : ∀ u ∈ Icc a b, |inner ℝ ((‖ξ u‖)⁻¹ • ξ u) ((fderiv ℝ (Vf u) 0 - Dk u -
      Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
        (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u)))| ≤ εN)
    (hbudO : ∀ u ∈ Icc a b, (∑ j ∈ Finset.range k, |om j u|) * (b - a) ≤ LO)
    (hΛ : ∀ u ∈ Ico a b, HasDerivWithinAt Λ (|Om u|) (Icc a b) u) (hΛ0 : Λ a = 0)
    (hΛc : ContinuousOn Λ (Icc a b))
    (hΛnn : ∀ u ∈ Icc a b, 0 ≤ Λ u) (hΛm : MonotoneOn Λ (Icc a b)) (hΛL : Λ b ≤ LI)
    (hT3 : ∀ u ∈ Icc a b, (∑ j ∈ Finset.range k,
      |om j u| * |inner ℝ (eh j u) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))|) * (b - a) ≤ 1 / 4)
    (hk1 : (εT + 2 * (εT + (G₂ * R + Lip)) * (M / m)) * (b - a) ≤ 2)
    (hk2 : εN * (3 + LO + LI) * (b - a) ≤ 1 / 2)
    (hk3 : (G₂ * R + Lip) * (M / m) * (3 + LO + LI) * (b - a) ≤ 1 / 2)
    (hsmall : (3 + LO + LI) * (M / m) * Real.exp (4 + 3 / 2) * (ε + ε₂) * (b - a) ≤ R / 2) :
    ∀ u ∈ Icc a b, ‖d u‖ ≤ (3 + LO + LI) * (M / m) * Real.exp (4 + 3 / 2) * (ε + ε₂) * (u - a) := by
  set C := (3 + LO + LI) * (M / m) * Real.exp (4 + 3 / 2) with hC
  have hMm : 1 ≤ M / m := by rw [le_div_iff₀ hm]; linarith
  have hεε : 0 ≤ ε + ε₂ := by positivity
  have key : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ‖d u‖ ≤ R) → ∀ u ∈ Icc a t, ‖d u‖ ≤
      C * (ε + ε₂) * (u - a) := by
    intro t ht hbar
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hta : t - a ≤ b - a := by linarith [ht.2]
    set E : ℝ → R2 := fun u ↦ (fderiv ℝ (Vf u) 0 - Dk u -
        Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
          (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) (d u) +
      (Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u with hEdef
    set f : ℝ → R2 := fun u ↦ -(f0 u + sk u) with hfdef
    have hy : ∀ u ∈ Icc a t, HasDerivWithinAt d (Dk u (d u) +
        (Om u * inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (d u)) • Layer.perp ((‖ξ u‖)⁻¹ • ξ u) + E u +
          f u) (Icc a t) u := by
      intro u hu
      refine ((hd u (hsub hu)).mono hsub).congr_deriv ?_
      rw [hw u (hsub hu)]
      simp only [hEdef, hfdef, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul]
      abel
    have hRest : ∀ u ∈ Icc a t, ‖(Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u‖ ≤
        (G₂ * R + Lip) * ‖d u‖ := by
      intro u hu
      have hdu := hbar u hu
      have h2 : ‖Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)‖ ≤ G₂ * R * ‖d u‖ := by
        have hseg : ∀ z ∈ segment ℝ (0 : R2) (d u), z ∈ Metric.closedBall (0 : R2) (2 * R) := by
          intro z hz
          refine (convex_closedBall (0 : R2) (2 * R)).segment_subset ?_ ?_ hz
          · rw [Metric.mem_closedBall, dist_self]; linarith
          · rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have h := row11_Lnode_ring_s_cyl_0_aux_taylor2 (Vf u) 0 (d u) G₂ (fun z hz ↦
            hV u (hsub hu) z (hseg z hz))
        rw [sub_zero] at h
        calc ‖Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)‖ ≤ G₂ * ‖d u‖ ^ 2 := h
          _ = G₂ * ‖d u‖ * ‖d u‖ := by ring
          _ ≤ G₂ * R * ‖d u‖ := by gcongr
      have h3 : ‖r u‖ ≤ Lip * ‖d u‖ := hr u (hsub hu) hdu
      calc _ ≤ ‖Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)‖ + ‖r u‖ := norm_sub_le _ _
        _ ≤ G₂ * R * ‖d u‖ + Lip * ‖d u‖ := add_le_add h2 h3
        _ = (G₂ * R + Lip) * ‖d u‖ := by ring
    have hEα : ∀ u ∈ Icc a t, |inner ℝ (ξ u) (E u)| ≤ εT * |inner ℝ (ξ u) (d u)| +
        εN * |inner ℝ (Layer.perp (ξ u)) (d u)| + M * (G₂ * R + Lip) * ‖d u‖ := by
      intro u hu
      have hu' := hsub hu
      obtain ⟨hm1, hM1⟩ := hξm u hu'
      have hξ0 : 0 < ‖ξ u‖ := lt_of_lt_of_le hm hm1
      set Rop := fderiv ℝ (Vf u) 0 - Dk u -
          Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
          (Layer.perp ((‖ξ u‖)⁻¹ • ξ u)) with hRop
      have hdec := row13_growing_ring_s_lit3_4_aux_decomp (ξ u) (d u) (norm_pos_iff.mp hξ0)
      have hRd : Rop (d u) = (‖ξ u‖ ^ 2)⁻¹ •
          (inner ℝ (ξ u) (d u) • Rop (ξ u) +
            inner ℝ (Layer.perp (ξ u)) (d u) • Rop (Layer.perp (ξ u))) := by
        conv_lhs => rw [hdec]
        rw [map_smul, map_add, map_smul, map_smul]
      have hee : inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop ((‖ξ u‖)⁻¹ • ξ u)) =
          (‖ξ u‖ ^ 2)⁻¹ * inner ℝ (ξ u) (Rop (ξ u)) := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp
      have hep : inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) =
          (‖ξ u‖ ^ 2)⁻¹ * inner ℝ (ξ u) (Rop (Layer.perp (ξ u))) := by
        rw [Tower.frame2D_facts_aux_perp_smul, map_smul, real_inner_smul_left,
            real_inner_smul_right]; field_simp
      have hid : inner ℝ (ξ u) (Rop (d u)) =
          inner ℝ (ξ u) (d u) * inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop ((‖ξ u‖)⁻¹ • ξ u)) +
          inner ℝ (Layer.perp (ξ u)) (d u) * inner ℝ ((‖ξ u‖)⁻¹ • ξ u)
            (Rop (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) := by
        rw [hRd, hee, hep, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hnn : |inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop ((‖ξ u‖)⁻¹ • ξ u))| ≤ εT := by
        have he1 : ‖(‖ξ u‖)⁻¹ • ξ u‖ ≤ 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0.ne']
        calc |inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop ((‖ξ u‖)⁻¹ • ξ u))| ≤
              ‖(‖ξ u‖)⁻¹ • ξ u‖ * ‖Rop ((‖ξ u‖)⁻¹ • ξ u)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖Rop‖ * ‖(‖ξ u‖)⁻¹ • ξ u‖) :=
            mul_le_mul he1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (εT * 1) := by gcongr; exact hT2t u hu'
          _ = εT := by ring
      have hnt : |inner ℝ ((‖ξ u‖)⁻¹ • ξ u) (Rop (Layer.perp ((‖ξ u‖)⁻¹ • ξ u)))| ≤ εN := hT2n u hu'
      have h1 : |inner ℝ (ξ u) (Rop (d u))| ≤ εT * |inner ℝ (ξ u) (d u)| +
          εN * |inner ℝ (Layer.perp (ξ u)) (d u)| := by
        rw [hid]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have f1 := mul_le_mul_of_nonneg_left hnn (abs_nonneg (inner ℝ (ξ u) (d u)))
        have f2 := mul_le_mul_of_nonneg_left hnt (abs_nonneg (inner ℝ (Layer.perp (ξ u)) (d u)))
        linarith
      have h2 : |inner ℝ (ξ u) ((Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u)| ≤
          M * (G₂ * R + Lip) * ‖d u‖ := by
        calc _ ≤ ‖ξ u‖ * ‖(Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) -
              r u‖ := abs_real_inner_le_norm _ _
          _ ≤ M * ((G₂ * R + Lip) * ‖d u‖) :=
            mul_le_mul hM1 (hRest u hu) (norm_nonneg _) (by linarith)
          _ = M * (G₂ * R + Lip) * ‖d u‖ := by ring
      have hEsplit : E u = Rop (d u) + ((Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u) := by
        rw [hRop]; simp only [hEdef]; abel
      rw [hEsplit, inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hEβ : ∀ u ∈ Icc a t, |inner ℝ (Layer.perp (ξ u)) (E u)| ≤
        M * (εT + (G₂ * R + Lip)) * ‖d u‖ := by
      intro u hu
      have hu' := hsub hu
      obtain ⟨_, hM1⟩ := hξm u hu'
      have h1 : ‖(fderiv ℝ (Vf u) 0 - Dk u -
          Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
            (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) (d u)‖ ≤ εT * ‖d u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hT2t u hu') (norm_nonneg _))
      have hE : ‖E u‖ ≤ (εT + (G₂ * R + Lip)) * ‖d u‖ := by
        calc ‖E u‖ ≤ ‖(fderiv ℝ (Vf u) 0 - Dk u -
              Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
                (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) (d u)‖ +
              ‖(Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u‖ := by
                have : E u = (fderiv ℝ (Vf u) 0 - Dk u -
                  Om u • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ u‖)⁻¹ • ξ u))
                    (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))) (d u) +
                  ((Vf u (d u) - Vf u 0 - fderiv ℝ (Vf u) 0 (d u)) - r u) := by
                    simp only [hEdef]; abel
                rw [this]; exact norm_add_le _ _
          _ ≤ εT * ‖d u‖ + (G₂ * R + Lip) * ‖d u‖ := add_le_add h1 (hRest u hu)
          _ = (εT + (G₂ * R + Lip)) * ‖d u‖ := by ring
      calc |inner ℝ (Layer.perp (ξ u)) (E u)| ≤
            ‖Layer.perp (ξ u)‖ * ‖E u‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ u‖ * ‖E u‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
        _ ≤ M * ((εT + (G₂ * R + Lip)) * ‖d u‖) := mul_le_mul hM1 hE (norm_nonneg _) (by linarith)
        _ = M * (εT + (G₂ * R + Lip)) * ‖d u‖ := by ring
    have hfb : ∀ u ∈ Icc a t, ‖f u‖ ≤ ε + ε₂ := fun u hu ↦ by
      rw [hfdef]; simp only [norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (hsite u (hsub hu)) (hsk t ht hbar u hu))
    have hq : ∀ u ∈ Icc a t, |inner ℝ (ξ u) (Dk u (Layer.perp (d u))) +
        inner ℝ (Layer.perp (ξ u)) (Dk u (d u))| ≤
        ((∑ j ∈ Finset.range k, |om j u|) + 2 * ‖Ek u‖) * |inner ℝ (ξ u) (d u)| +
          (2 * (∑ j ∈ Finset.range k,
            |om j u| * |inner ℝ (eh j u) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))|) + 2 * ‖Ek u‖) *
            |inner ℝ (Layer.perp (ξ u)) (d u)| := by
      intro u hu
      have hξ0 : ξ u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm (hξm u (hsub hu)).1)
      exact row13_growing_ring_s_lit3_4_aux_comm (ξ u) (d u) hξ0 (ψ u) (trk u) k (fun j ↦ om j u)
          (fun j ↦ eh j u)
        (heh u (hsub hu)) (Ek u) (Dk u) (hDk u (hsub hu))
    have hρ : ∀ u ∈ Icc a t, 0 ≤ ((∑ j ∈ Finset.range k, |om j u|) + 2 * ‖Ek u‖) ∧
        0 ≤
          (2 * (∑ j ∈ Finset.range k,
            |om j u| * |inner ℝ (eh j u) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))|) + 2 * ‖Ek u‖) ∧
        ((∑ j ∈ Finset.range k, |om j u|) + 2 * ‖Ek u‖) * (t - a) ≤ LO + 1 ∧
        (2 * (∑ j ∈ Finset.range k, |om j u| * |inner ℝ (eh j u) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))|) +
          2 * ‖Ek u‖) * (t - a) ≤ 3 / 2 := by
      intro u hu
      have hu' := hsub hu
      have hs0 : 0 ≤ ∑ j ∈ Finset.range k, |om j u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hs1 : 0 ≤ ∑ j ∈ Finset.range k,
          |om j u| * |inner ℝ (eh j u) (Layer.perp ((‖ξ u‖)⁻¹ • ξ u))| :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hE0 := norm_nonneg (Ek u)
      refine ⟨by positivity, by positivity, ?_, ?_⟩
      · have h1 : (∑ j ∈ Finset.range k, |om j u|) * (t - a) ≤
            LO := (mul_le_mul_of_nonneg_left hta hs0).trans (hbudO u hu')
        have h2 : ‖Ek u‖ * (t - a) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hta hE0).trans (hEk u hu')
        nlinarith
      · have h1 := (mul_le_mul_of_nonneg_left hta hs1).trans (hT3 u hu')
        have h2 : ‖Ek u‖ * (t - a) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hta hE0).trans (hEk u hu')
        nlinarith
    have hΛ' : ∀ u ∈ Ico a t, HasDerivWithinAt Λ (|Om u|) (Icc a t) u := fun u hu ↦
      (hΛ u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩).mono hsub
    have hΛL' : ∀ u ∈ Icc a t, Λ u ≤ LI :=
      fun u hu ↦ (hΛm (hsub hu) ⟨hab, le_rfl⟩ (hu.2.trans ht.2)).trans hΛL
    have hW3 : (2 : ℝ) + (LO + 1) + LI = 3 + LO + LI := by ring
    have hk1' : (εT + 2 * (εT + (G₂ * R + Lip)) * (M / m)) * (t - a) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hta (by positivity)).trans hk1
    have hk2' : εN * (2 + (LO + 1) + LI) * (t - a) ≤ 1 / 2 := by
      rw [hW3]; exact (mul_le_mul_of_nonneg_left hta (by positivity)).trans hk2
    have hk3' : (G₂ * R + Lip) * (M / m) * (2 + (LO + 1) + LI) * (t - a) ≤ 1 / 2 := by
      rw [hW3]; exact (mul_le_mul_of_nonneg_left hta (by positivity)).trans hk3
    have hG := row13_growing_ring_s_lit3_4_aux_growthV (G₂ * R + Lip) εT εN (ε + ε₂) LI (LO + 1)
        (3 / 2) m M (by positivity)
      hεT hεN hεε hLI (by linarith) (by norm_num) hm hmM
      (fun u hu ↦ (hξ u (hsub hu)).mono hsub) (fun u hu ↦ hξd u (hsub hu))
        (fun u hu ↦ hξm u (hsub hu))
      hy hq hρ hΛ' hΛ0 (hΛc.mono hsub) (fun u hu ↦ hΛnn u (hsub hu)) hΛL' hEα hEβ hfb
        hk1' hk2' hk3' hd0
    intro u hu
    calc ‖d u‖ ≤ (2 + (LO + 1) + LI) * (M / m) * Real.exp (4 + 3 / 2) * (ε + ε₂) *
          (u - a) := hG u hu
      _ = C * (ε + ε₂) * (u - a) := by rw [hC]; ring
  have hcont : ContinuousOn d (Icc a b) := fun u hu ↦ (hd u hu).continuousWithinAt
  have hbar := row11_Lnode_ring_s_cyl_0_aux_barrier d a b R hab hR hcont
      (by rw [hd0, norm_zero]; positivity)
    (fun t ht hyp u hu ↦ by
      have h := key t ht hyp u hu
      have : C * (ε + ε₂) * (u - a) ≤ C * (ε + ε₂) * (b - a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hu.2, ht.2]
      linarith)
  intro u hu
  exact key b ⟨hab, le_rfl⟩ (fun v hv ↦ (hbar v hv).trans (by linarith)) u hu

end Tower
end EulerBlowup.Ring
