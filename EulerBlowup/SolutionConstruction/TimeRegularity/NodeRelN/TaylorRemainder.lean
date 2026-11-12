/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.IteratedPartials
import BoussinesqBlowup.Basic
import EulerBlowup.Layer.TimeRates.BraceParts
import EulerBlowup.SolutionConstruction.LayerRows.AmpRows
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelNA
import CAS.CEGA

/-!
# Time rows of the Taylor remainder at the node

Helpers for `nodeRelN_deriv_bound`. The rescaled Taylor remainder of a smooth function is smooth on
a ball with bounded partials (`nodeRelN_deriv_bound_s_cyl_7_aux_scaledRem`), so the Taylor
remainder of a field along a small path has time rows quadratic in the size of the path
(`nodeRelN_deriv_bound_s_cyl_7_aux_quadRem`, `nodeRelN_deriv_bound_s_cyl_7_aux_remPair`). The node
background velocity and its quadratic Taylor term paired with `ξ` have time rows
(`nodeRelN_deriv_bound_s_cyl_7_aux_bgField`, `nodeRelN_deriv_bound_s_cyl_7_aux_taylorT`).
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
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- Chain rule for a dilation: `∂^w (g(δ ·)) = δ^|w| (∂^w g)(δ ·)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_smul {S : Set R2}
    (hS : IsOpen S) {g : R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) (δ : ℝ) :
    ∀ (w : List (Fin 2)) (x : R2), δ • x ∈ S →
      iteratedPartialDeriv w (fun y ↦ g (δ • y)) x =
        δ ^ w.length * iteratedPartialDeriv w g (δ • x) := by
  intro w
  induction w with
  | nil => intro x _; simp [iteratedPartialDeriv_word]
  | cons i w ih =>
    intro x hx
    have hT : IsOpen ((fun y : R2 ↦ δ • y) ⁻¹' S) := hS.preimage (continuous_const_smul δ)
    have hxT : x ∈ (fun y : R2 ↦ δ • y) ⁻¹' S := hx
    have hev : (iteratedPartialDeriv w (fun y ↦ g (δ • y))) =ᶠ[𝓝 x]
        fun y ↦ δ ^ w.length * iteratedPartialDeriv w g (δ • y) :=
      Filter.mem_of_superset (hT.mem_nhds hxT) fun y hy ↦ ih y hy
    change ∂[i] (iteratedPartialDeriv w (fun y ↦ g (δ • y))) x = _
    unfold PDE.partialDeriv
    rw [hev.fderiv_eq]
    have hgw : ContDiffOn ℝ 1 (iteratedPartialDeriv w g) S :=
      Analysis.iterPartial_contDiffOn hS (n := w.length + 1)
        (hg.of_le (by exact_mod_cast le_top)) w 1 le_rfl
    have hd : DifferentiableAt ℝ (iteratedPartialDeriv w g) (δ • x) :=
      (hgw.differentiableOn (by simp) _ hx).differentiableAt (hS.mem_nhds hx)
    have hlin : HasFDerivAt (fun y : R2 ↦ δ • y) (δ • ContinuousLinearMap.id ℝ R2) x :=
      (δ • ContinuousLinearMap.id ℝ R2).hasFDerivAt
    have hcomp : HasFDerivAt (fun y ↦ iteratedPartialDeriv w g (δ • y))
        ((fderiv ℝ (iteratedPartialDeriv w g) (δ • x)).comp (δ • ContinuousLinearMap.id ℝ R2)) x :=
      hd.hasFDerivAt.comp x hlin
    have hfull : HasFDerivAt (fun y ↦ δ ^ w.length * iteratedPartialDeriv w g (δ • y))
        (δ ^ w.length • (fderiv ℝ (iteratedPartialDeriv w g) (δ • x)).comp
          (δ • ContinuousLinearMap.id ℝ R2)) x :=
      hcomp.const_mul (δ ^ w.length)
    rw [hfull.fderiv]
    change (δ ^ w.length • (fderiv ℝ (iteratedPartialDeriv w g) (δ • x)).comp
        (δ • ContinuousLinearMap.id ℝ R2)) (EuclideanSpace.single i (1 : ℝ)) =
      δ ^ (w.length + 1) * ∂[i] (iteratedPartialDeriv w g) (δ • x)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul, PDE.partialDeriv]
    ring

/-- `|Dg| ≤ |∂₀ g| + |∂₁ g|`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_opNorm_le_pd (g : R2 → ℝ) (x : R2) :
    ‖fderiv ℝ g x‖ ≤ |∂[0] g x| + |∂[1] g x| :=
  (fderiv ℝ g x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- Mean value bound `|h y| ≤ 2 M |y|` on a ball for `h(0) = 0` with partials at most `M`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_mvt0 {ρ M : ℝ} (hρ : 0 < ρ) (h : R2 → ℝ)
    (hd : DifferentiableOn ℝ h (Metric.ball (0 : R2) ρ)) (h0 : h 0 = 0)
    (hpd : ∀ y ∈ Metric.ball (0 : R2) ρ, ∀ i : Fin 2, |∂[i] h y| ≤ M) :
    ∀ y ∈ Metric.ball (0 : R2) ρ, |h y| ≤ 2 * M * ‖y‖ := by
  intro y hy
  have hconv : Convex ℝ (Metric.ball (0 : R2) ρ) := convex_ball 0 ρ
  have hopen : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hbd : ∀ z ∈ Metric.ball (0 : R2) ρ,
      ‖fderivWithin ℝ h (Metric.ball (0 : R2) ρ) z‖ ≤ 2 * M := by
    intro z hz
    rw [fderivWithin_of_isOpen hopen hz]
    refine (nodeRelN_deriv_bound_s_cyl_7_aux_opNorm_le_pd h z).trans ?_
    have := hpd z hz 0; have := hpd z hz 1; linarith
  have := hconv.norm_image_sub_le_of_norm_fderivWithin_le hd hbd (Metric.mem_ball_self hρ) hy
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- Iterated partial derivatives of `a f + b h + c`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_lin {S : Set R2}
    (hS : IsOpen S) {f h : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hh : ContDiffOn ℝ ∞ h S) (a b c : ℝ) :
    ∀ (w : List (Fin 2)), ∀ x ∈ S,
      iteratedPartialDeriv w (fun y ↦ a * f y + b * h y + c) x =
        a * iteratedPartialDeriv w f x + b * iteratedPartialDeriv w h x +
          (if w = [] then c else 0) := by
  intro w
  induction w with
  | nil => intro x _; simp [iteratedPartialDeriv_word]
  | cons i w ih =>
    intro x hx
    have hev : (iteratedPartialDeriv w (fun y ↦ a * f y + b * h y + c)) =ᶠ[𝓝 x]
        fun y ↦ a * iteratedPartialDeriv w f y + b * iteratedPartialDeriv w h y +
          (if w = [] then c else 0) :=
      Filter.mem_of_superset (hS.mem_nhds hx) fun y hy ↦ ih y hy
    change PDE.partialDeriv i (iteratedPartialDeriv w _) x = _
    unfold PDE.partialDeriv
    rw [hev.fderiv_eq]
    have hdf : DifferentiableAt ℝ (iteratedPartialDeriv w f) x :=
      ((Analysis.iterPartial_contDiffOn hS (n := w.length + 1)
        (hf.of_le (by exact_mod_cast le_top)) w 1 le_rfl).differentiableOn
        (by simp) x hx).differentiableAt (hS.mem_nhds hx)
    have hdh : DifferentiableAt ℝ (iteratedPartialDeriv w h) x :=
      ((Analysis.iterPartial_contDiffOn hS (n := w.length + 1)
        (hh.of_le (by exact_mod_cast le_top)) w 1 le_rfl).differentiableOn
        (by simp) x hx).differentiableAt (hS.mem_nhds hx)
    rw [fderiv_add_const, fderiv_fun_add (hdf.const_mul a) (hdh.const_mul b), fderiv_const_mul hdf,
        fderiv_const_mul hdh]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        List.cons_ne_nil, ite_false, add_zero]
    rfl

/-- The partials of the linear function `y ↦ ∑ y_c a_c` are the constants `a_i`, and its higher
partials vanish. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_linear (a : Fin 2 → ℝ) :
    (∀ i : Fin 2, ∂[i] (fun y : R2 ↦ ∑ c, y c * a c) = fun _ ↦ a i) ∧
    (∀ (u : List (Fin 2)) (l : Fin 2), u ≠ [] → iteratedPartialDeriv (u ++ [l])
      (fun y : R2 ↦ ∑ c, y c * a c) = fun _ ↦ 0) := by
  have hlin : ∀ i : Fin 2, ∂[i] (fun y : R2 ↦ ∑ c, y c * a c) = fun _ ↦ a i := by
    intro i; funext x
    unfold PDE.partialDeriv
    have hd : HasFDerivAt (fun y : R2 ↦ ∑ c, y c * a c)
        (∑ c : Fin 2, a c • (EuclideanSpace.proj c : R2 →L[ℝ] ℝ)) x := by
      have : (fun y : R2 ↦ ∑ c, y c * a c) = fun y ↦
          ∑ c : Fin 2, a c • (EuclideanSpace.proj c : R2 →L[ℝ] ℝ) y := by
        cas
      rw [this]
      exact HasFDerivAt.fun_sum fun c _ ↦
          ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).hasFDerivAt).const_smul (a c)
    rw [hd.fderiv]
    simp only [Finset.sum_fin_eq_sum_range, Order.lt_two_iff, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, zero_le, ↓reduceDIte, Fin.zero_eta, Fin.isValue,
        Std.le_refl, Fin.mk_one, add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
    fin_cases i <;> simp
  refine ⟨hlin, fun u l hu ↦ ?_⟩
  rw [Analysis.iterPartial_append]
  change iteratedPartialDeriv u (∂[l] (fun y : R2 ↦ ∑ c, y c * a c)) = _
  rw [hlin l]
  exact Analysis.iterPartial_const (a l) u hu

/-- The rescaled Taylor remainder `δ⁻² (g(δy) - g(0) - δ ∑ y_c ∂_c g(0))` is smooth on the ball of
radius `3` with partials up to order `K` at most `40 M`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_scaledRem (K : ℕ) {r δ M : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h3 : 3 * δ ≤ r) (hM : 0 ≤ M) (g : R2 → ℝ) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r))
    (hb : ∀ w : List (Fin 2), w.length ≤ K + 2 → ∀ x ∈ Metric.ball (0 : R2) r,
      |iteratedPartialDeriv w g x| ≤ M) :
    ContDiffOn ℝ ∞ (fun y : R2 ↦ δ⁻¹ ^ 2 * (g (δ • y) - g 0 - δ * ∑ c, y c * ∂[c] g 0))
      (Metric.ball 0 3) ∧
    ∀ w : List (Fin 2), w.length ≤ K → ∀ y ∈ Metric.ball (0 : R2) 3,
      |iteratedPartialDeriv w (fun y : R2 ↦ δ⁻¹ ^ 2 * (g (δ • y) - g 0 - δ * ∑ c, y c * ∂[c] g 0))
          y| ≤ 40 * M := by
  have hS : IsOpen (Metric.ball (0 : R2) 3) := Metric.isOpen_ball
  have hSr : IsOpen (Metric.ball (0 : R2) r) := Metric.isOpen_ball
  set a : Fin 2 → ℝ := fun c ↦ ∂[c] g 0 with ha
  set gδ : R2 → ℝ := fun y ↦ g (δ • y) with hgδ
  set ℓ : R2 → ℝ := fun y ↦ ∑ c, y c * a c with hℓ
  have hin : ∀ y ∈ Metric.ball (0 : R2) 3, δ • y ∈ Metric.ball (0 : R2) r := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; nlinarith
  have hgδs : ContDiffOn ℝ ∞ gδ (Metric.ball 0 3) :=
    hg.comp (contDiff_const_smul δ).contDiffOn fun y hy ↦ hin y hy
  have hℓs : ContDiffOn ℝ ∞ ℓ (Metric.ball 0 3) := by
    rw [hℓ]
    exact ContDiffOn.sum fun c _ ↦
      (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.contDiffOn.mul contDiffOn_const
  have hGeq : (fun y : R2 ↦ δ⁻¹ ^ 2 * (g (δ • y) - g 0 - δ * ∑ c, y c * ∂[c] g 0)) =
      fun y ↦ δ⁻¹ ^ 2 * gδ y + (-δ⁻¹) * ℓ y + (-(δ⁻¹ ^ 2 * g 0)) := by grind
  rw [hGeq]
  have hGs : ContDiffOn ℝ ∞ (fun y ↦ δ⁻¹ ^ 2 * gδ y + (-δ⁻¹) * ℓ y + (-(δ⁻¹ ^ 2 * g 0)))
      (Metric.ball 0 3) :=
    ((contDiffOn_const.mul hgδs).add (contDiffOn_const.mul hℓs)).add contDiffOn_const
  refine ⟨hGs, ?_⟩
  have hlinI := nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_lin hS hgδs hℓs (δ⁻¹ ^ 2) (-δ⁻¹)
      (-(δ⁻¹ ^ 2 * g 0))
  obtain ⟨hℓ1, hℓ2⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_linear a
  have hsm := nodeRelN_deriv_bound_s_cyl_7_aux_iterPartial_smul hSr hg δ
  have hord1 : ∀ (l : Fin 2), ∀ y ∈ Metric.ball (0 : R2) 3,
      iteratedPartialDeriv [l] (fun y ↦ δ⁻¹ ^ 2 * gδ y + (-δ⁻¹) * ℓ y + (-(δ⁻¹ ^ 2 * g 0))) y =
        δ⁻¹ * (∂[l] g (δ • y) - ∂[l] g 0) ∧
      |δ⁻¹ * (∂[l] g (δ • y) - ∂[l] g 0)| ≤ 6 * M := by
    intro l y hy
    have e1 : iteratedPartialDeriv [l] (fun y ↦
        δ⁻¹ ^ 2 * gδ y + (-δ⁻¹) * ℓ y + (-(δ⁻¹ ^ 2 * g 0))) y =
        δ⁻¹ * (∂[l] g (δ • y) - ∂[l] g 0) := by
      rw [hlinI [l] y hy, hsm [l] y (hin y hy)]
      have : iteratedPartialDeriv [l] ℓ y = a l := by
        rw [show iteratedPartialDeriv [l] ℓ y = ∂[l] ℓ y from rfl, hℓ1 l]
      rw [this]
      simp only [List.length_singleton, pow_one, List.cons_ne_nil, ite_false, add_zero, ha]
      change δ⁻¹ ^ 2 * (δ * ∂[l] g (δ • y)) + -δ⁻¹ * ∂[l] g 0 = _
      field_simp; ring
    refine ⟨e1, ?_⟩
    have hglC : ∀ k : ℕ, ContDiffOn ℝ k (∂[l] g) (Metric.ball 0 r) := fun k ↦
      Analysis.iterPartial_contDiffOn hSr (n := 1 + k) (hg.of_le (by exact_mod_cast le_top))
        [l] k (by simp)
    set h : R2 → ℝ := fun z ↦ ∂[l] g z - ∂[l] g 0 with hh
    have hhd : DifferentiableOn ℝ h (Metric.ball 0 r) :=
      ((hglC 1).differentiableOn (by simp)).sub_const _
    have hh0 : h 0 = 0 := sub_self _
    have hhpd : ∀ z ∈ Metric.ball (0 : R2) r, ∀ i : Fin 2, |∂[i] h z| ≤ M := by
      intro z hz i
      have e : ∂[i] h z = iteratedPartialDeriv [i, l] g z := by
        change fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ)) = _
        rw [hh, fderiv_sub_const]; rfl
      rw [e]; exact hb [i, l] (by simp) z hz
    have hmv := nodeRelN_deriv_bound_s_cyl_7_aux_mvt0 hr h hhd hh0 hhpd (δ • y) (hin y hy)
    have hny : ‖δ • y‖ ≤ δ * 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have : ‖y‖ < 3 := by rwa [Metric.mem_ball, dist_zero_right] at hy
      nlinarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    calc δ⁻¹ * |∂[l] g (δ • y) - ∂[l] g 0| ≤ δ⁻¹ * (2 * M * (δ * 3)) := by
          refine mul_le_mul_of_nonneg_left (hmv.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hny (by positivity)
      _ = 6 * M := by field_simp; ring
  intro w hw y hy
  rcases List.eq_nil_or_concat w with rfl | ⟨u, l, rfl⟩
  · set G : R2 → ℝ := fun y ↦ δ⁻¹ ^ 2 * gδ y + (-δ⁻¹) * ℓ y + (-(δ⁻¹ ^ 2 * g 0)) with hG
    have hG0 : G 0 = 0 := by simp [hG, hgδ, hℓ]
    have hGd : DifferentiableOn ℝ G (Metric.ball 0 3) := hGs.differentiableOn (by simp)
    have hGpd : ∀ z ∈ Metric.ball (0 : R2) 3, ∀ i : Fin 2, |∂[i] G z| ≤ 6 * M := by
      intro z hz i
      have := hord1 i z hz
      rw [show ∂[i] G z = iteratedPartialDeriv [i] G z from rfl, this.1]; exact this.2
    have hmv := nodeRelN_deriv_bound_s_cyl_7_aux_mvt0 (by norm_num : (0 : ℝ) < 3) G
        hGd hG0 hGpd y hy
    have : ‖y‖ < 3 := by rwa [Metric.mem_ball, dist_zero_right] at hy
    change |G y| ≤ 40 * M
    nlinarith
  · rcases u.eq_nil_or_concat with rfl | ⟨u', l', rfl⟩
    · exact ((hord1 l y hy).1 ▸ (hord1 l y hy).2).trans (by nlinarith)
    · have hne : u' ++ [l'] ≠ [] := by simp
      simp only [List.concat_eq_append] at hw ⊢
      rw [hlinI _ y hy, hsm _ y (hin y hy), hℓ2 (u' ++ [l']) l hne]
      have hlen : 2 ≤ (u' ++ [l'] ++ [l]).length := by simp
      have hne2 : (u' ++ [l'] ++ [l]) ≠ [] := by simp
      simp only [hne2, ite_false, add_zero, mul_zero]
      rw [abs_mul, abs_mul, ← mul_assoc]
      have hK2 : (u' ++ [l'] ++ [l]).length ≤ K + 2 := by omega
      have hbw := hb _ hK2 (δ • y) (hin y hy)
      have hpow : |δ⁻¹ ^ 2| * |δ ^ (u' ++ [l'] ++ [l]).length| ≤ 1 := by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        obtain ⟨n, hn⟩ : ∃ n, (u' ++ [l'] ++ [l]).length = n + 2 :=
          ⟨(u' ++ [l'] ++ [l]).length - 2, by omega⟩
        rw [hn, pow_add, ← mul_assoc, show δ⁻¹ ^ 2 * δ ^ n * δ ^ 2 = δ ^ n by field_simp]
        exact pow_le_one₀ hδ.le hδ1
      calc |δ⁻¹ ^ 2| * |δ ^ (u' ++ [l'] ++ [l]).length| * |iteratedPartialDeriv (u' ++ [l'] ++ [l])
            g (δ • y)| ≤ 1 * M :=
            mul_le_mul hpow hbw (abs_nonneg _) zero_le_one
        _ ≤ 40 * M := by linarith

/-- Iterated partial derivatives in space commute with iterated time derivatives. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_commIter (a b : ℝ) (hab : a < b) (U : Set R2)
    (hUo : IsOpen U) (H : ℝ × R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ U)) (w : List (Fin 2)) :
    ∀ (p : ℕ), ∀ t ∈ Icc a b, ∀ x ∈ U,
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin p (fun s ↦ H (s, y)) (Icc a b) t) x =
        iteratedDerivWithin p (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x)
          (Icc a b) t := by
  intro p
  induction p with
  | zero => intro t _ x _; simp
  | succ p ih =>
    intro t ht x hx
    have hK := Layer.time_rates_force_good_brace_ring_s_for_3_aux_dtsjU a b hab hUo H hH p
    have h1 : (fun y ↦ iteratedDerivWithin (p + 1) (fun s ↦ H (s, y)) (Icc a b) t) =
        fun y ↦ derivWithin (fun s ↦ iteratedDerivWithin p (fun s' ↦ H (s', y)) (Icc a b) s)
          (Icc a b) t := by
      funext y; rw [iteratedDerivWithin_succ]
    rw [h1, Layer.layer_cut_jointSmooth_ring_s_unq_4_aux_comm a b hab U hUo w
      (fun z : ℝ × R2 ↦ iteratedDerivWithin p (fun s ↦ H (s, z.2)) (Icc a b) z.1) hK t ht x hx,
        iteratedDerivWithin_succ]
    refine derivWithin_congr (fun s hs ↦ ?_) ?_
    · exact ih s hs x hx
    · exact ih t ht x hx

/-- Time rows of the Taylor remainder `f(s, e(s)) - f(s, 0) - ∑ e_c ∂_c f(s, 0)` along a small path
`e` with weighted bound `δ₁`: they are of size `δ₁² Lg^i`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_quadRem (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (r : ℝ), 0 < r →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ Metric.ball 0 r) →
    ∀ (P L Lg : ℝ), 1 ≤ P → 0 ≤ L → 1 ≤ Lg → L ≤ Lg →
    (∀ p ≤ j, ∀ k ≤ j + 2, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball 0 r) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (P ^ (k + 1) * L ^ p)) →
    ∀ (e : ℝ → R2), ContDiffOn ℝ ∞ e (Icc a b) → ∀ (δ₁ : ℝ), 0 < δ₁ → δ₁ ≤ 1 → 3 * δ₁ ≤ r →
    (∀ c' : Fin 2, Kit.Weight.Bdd δ₁ (fun l ↦ Lg ^ l) j (fun s ↦ e s c') (Icc a b)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ f s (e s) - f s 0 - ∑ c, e s c * ∂[c] (f s) 0) (Icc a b) t| ≤
        C * (∑ q ∈ Finset.range (j + 1), (40 * P ^ 3) ^ (q + 1)) * δ₁ ^ 2 * Lg ^ i := by
  obtain ⟨C, hC0, hT⟩ := transportH_val_ring j
  refine ⟨C, hC0, ?_⟩
  intro a b hab f r hr hf P L Lg hP hL hLg hLLg hrows e he δ₁ hδ hδ1 h3 hebd i hi t ht
  have hU := uniqueDiffOn_Icc hab
  have hSr : IsOpen (Metric.ball (0 : R2) r) := Metric.isOpen_ball
  have hS3 : IsOpen (Metric.ball (0 : R2) 3) := Metric.isOpen_ball
  set F : ℝ → R2 → ℝ := fun s y ↦
      δ₁⁻¹ ^ 2 * (f s (δ₁ • y) - f s 0 - δ₁ * ∑ c, y c * ∂[c] (f s) 0) with hF
  set et : ℝ → R2 := fun s ↦ δ₁⁻¹ • e s with het
  have hin : ∀ y ∈ Metric.ball (0 : R2) 3, δ₁ • y ∈ Metric.ball (0 : R2) r := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; nlinarith
  have h0r : (0 : R2) ∈ Metric.ball (0 : R2) r := Metric.mem_ball_self hr
  have hpdz : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ∂[c] (f s) 0) (Icc a b) := by
    intro c
    have h2 := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open f a b hab _ hSr hf).2
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        fderiv ℝ (f z.1) z.2 (EuclideanSpace.single c (1 : ℝ))) (Icc a b ×ˢ Metric.ball 0 r) :=
      h2.clm_apply contDiffOn_const
    exact h3.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, h0r⟩
  have hFs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ Metric.ball 0 3) := by
    have hA : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 (δ₁ • z.2)) (Icc a b ×ˢ Metric.ball 0 3) :=
      hf.comp (contDiffOn_fst.prodMk (contDiffOn_snd.const_smul δ₁)) fun z hz ↦ ⟨hz.1, hin z.2 hz.2⟩
    have hB : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 0) (Icc a b ×ˢ Metric.ball 0 3) :=
      hf.comp (contDiffOn_fst.prodMk contDiffOn_const) fun z hz ↦ ⟨hz.1, h0r⟩
    have hCc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ z.2 c * ∂[c] (f z.1) 0)
        (Icc a b ×ˢ Metric.ball 0 3) :=
      fun c ↦ ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn contDiffOn_snd).mul
        ((hpdz c).comp contDiffOn_fst fun z hz ↦ hz.1)
    have hCsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ c, z.2 c * ∂[c] (f z.1) 0)
        (Icc a b ×ˢ Metric.ball 0 3) :=
      ContDiffOn.sum fun c _ ↦ hCc c
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        δ₁⁻¹ ^ 2 * (f z.1 (δ₁ • z.2) - f z.1 0 - δ₁ * ∑ c, z.2 c * ∂[c] (f z.1) 0)) _
    exact contDiffOn_const.mul ((hA.sub hB).sub (contDiffOn_const.mul hCsum))
  set Pt : ℝ := 40 * P ^ 3 with hPt
  have hsliceRows : ∀ p ≤ j, ∀ k ≤ j, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball 0 3) k (fun y ↦
        iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t) ≤
        ENNReal.ofReal (Pt ^ (k + 1) * L ^ p) := by
    intro p hp k hk t ht
    set g : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t with hg
    have hgs : ContDiffOn ℝ ∞ g (Metric.ball 0 r) := by
      have := Layer.time_rates_force_good_brace_ring_s_for_3_aux_dtsjU a b hab hSr
          (fun z : ℝ × R2 ↦ f z.1 z.2) hf p
      exact this.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx ↦ ⟨ht, hx⟩
    set M : ℝ := P ^ (k + 3) * L ^ p with hM
    have hM0 : 0 ≤ M := by positivity
    have hgb : ∀ w : List (Fin 2), w.length ≤ k + 2 → ∀ x ∈ Metric.ball (0 : R2) r,
        |iteratedPartialDeriv w g x| ≤ M := by
      intro w hw x hx
      have := hrows p hp (k + 2) (by omega) t ht
      exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) this w hw x hx
    obtain ⟨-, hG⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_scaledRem k hr hδ hδ1 h3 hM0 g hgs hgb
    have hEq : EqOn (fun y ↦ iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t)
        (fun y : R2 ↦ δ₁⁻¹ ^ 2 * (g (δ₁ • y) - g 0 - δ₁ * ∑ c, y c * ∂[c] g 0))
          (Metric.ball 0 3) := by
      intro y hy
      have hc1 : ContDiffOn ℝ ∞ (fun s ↦ f s (δ₁ • y)) (Icc a b) :=
        hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, hin y hy⟩
      have hc2 : ContDiffOn ℝ ∞ (fun s ↦ f s 0) (Icc a b) :=
        hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, h0r⟩
      have hpd_comm : ∀ c : Fin 2,
          iteratedDerivWithin p (fun s ↦ ∂[c] (f s) 0) (Icc a b) t = ∂[c] g 0 := by
        intro c
        have := nodeRelN_deriv_bound_s_cyl_7_aux_commIter a b hab _ hSr (fun z : ℝ × R2 ↦ f z.1 z.2)
            hf [c] p t ht 0 h0r
        simpa [iteratedPartialDeriv_word, hg] using this.symm
      have hq0 : ContDiffOn ℝ ∞ (fun s ↦ ∂[0] (f s) 0) (Icc a b) := hpdz 0
      have hq1 : ContDiffOn ℝ ∞ (fun s ↦ ∂[1] (f s) 0) (Icc a b) := hpdz 1
      have hfun : (fun s ↦ F s y) = fun s ↦ δ₁⁻¹ ^ 2 * (f s (δ₁ • y) + ((-1) * f s 0 +
          ((-(δ₁ * y 0)) * ∂[0] (f s) 0 + (-(δ₁ * y 1)) * ∂[1] (f s) 0))) := by
        funext s; simp only [hF, Fin.sum_univ_two]; ring
      change iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t =
          δ₁⁻¹ ^ 2 * (g (δ₁ • y) - g 0 - δ₁ * ∑ c, y c * ∂[c] g 0)
      rw [hfun]
      have cw : ∀ (u : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc a b) →
          ContDiffWithinAt ℝ p u (Icc a b) t := fun u hu ↦
        (hu.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
      have hB3 : ContDiffOn ℝ ∞ (fun s ↦
          (-(δ₁ * y 0)) * ∂[0] (f s) 0 + (-(δ₁ * y 1)) * ∂[1] (f s) 0) (Icc a b) :=
        (contDiffOn_const.mul hq0).add (contDiffOn_const.mul hq1)
      have hB2 : ContDiffOn ℝ ∞ (fun s ↦
          (-1) * f s 0 + ((-(δ₁ * y 0)) * ∂[0] (f s) 0 + (-(δ₁ * y 1)) * ∂[1] (f s) 0)) (Icc a b) :=
        (contDiffOn_const.mul hc2).add hB3
      rw [iteratedDerivWithin_const_mul ht hU _ (cw _ (hc1.add hB2)),
          iteratedDerivWithin_fun_add ht hU (cw _ hc1) (cw _ hB2),
        iteratedDerivWithin_fun_add ht hU (cw _ (contDiffOn_const.mul hc2)) (cw _ hB3),
        iteratedDerivWithin_fun_add ht hU (cw _ (contDiffOn_const.mul hq0))
          (cw _ (contDiffOn_const.mul hq1)),
        iteratedDerivWithin_const_mul ht hU _ (cw _ hc2),
          iteratedDerivWithin_const_mul ht hU _ (cw _ hq0),
        iteratedDerivWithin_const_mul ht hU _ (cw _ hq1), hpd_comm 0, hpd_comm 1]
      simp only [hg, Fin.sum_univ_two]
      ring
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hS3 hEq]
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    refine (hG w hw y hy).trans ?_
    rw [hM, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc 40 * P ^ (k + 3) ≤ 40 ^ (k + 1) * P ^ (3 * (k + 1)) := by
          have h1 : (40 : ℝ) ≤ 40 ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
          have h2 : P ^ (k + 3) ≤ P ^ (3 * (k + 1)) := pow_le_pow_right₀ hP (by omega)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Pt ^ (k + 1) := by rw [hPt, mul_pow, pow_mul]
  have het_s : ContDiffOn ℝ ∞ et (Icc a b) := he.const_smul _
  have het_probe : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) 1, x + et s ∈
      Metric.ball (0 : R2) 3 := by
    intro s hs x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hc : ∀ c : Fin 2, |et s c| ≤ 1 := by
      intro c
      have h0 := hebd c 0 (Nat.zero_le _) s hs
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
      change |δ₁⁻¹ * e s c| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      calc δ₁⁻¹ * |e s c| ≤ δ₁⁻¹ * δ₁ := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 1 := inv_mul_cancel₀ hδ.ne'
    have hn : ‖et s‖ ≤ 2 := (norm_le_abs_add_abs (et s)).trans (by linarith [hc 0, hc 1])
    calc ‖x + et s‖ ≤ ‖x‖ + ‖et s‖ := norm_add_le _ _
      _ < 1 + 2 := by linarith
      _ = 3 := by norm_num
  have het_bd : ∀ c' : Fin 2, Kit.Weight.Bdd 1 (fun l ↦ Lg ^ l) j (fun s ↦ et s c') (Icc a b) := by
    intro c' l hl s hs
    change |iteratedDerivWithin l (fun s ↦ δ₁⁻¹ * e s c') (Icc a b) s| ≤ 1 * Lg ^ l
    have hec : ContDiffOn ℝ ∞ (fun s ↦ e s c') (Icc a b) :=
      (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn he
    rw [iteratedDerivWithin_const_mul hs hU _
        (hec.contDiffWithinAt hs |>.of_le (by exact_mod_cast le_top)), abs_mul,
        abs_of_pos (inv_pos.mpr hδ), one_mul]
    calc δ₁⁻¹ * |iteratedDerivWithin l (fun s ↦ e s c') (Icc a b) s| ≤ δ₁⁻¹ * (δ₁ * Lg ^ l) :=
          mul_le_mul_of_nonneg_left (hebd c' l hl s hs) (by positivity)
      _ = Lg ^ l := by field_simp
  have hmain := hT hab F (Metric.ball 0 3) hS3 hFs Pt L Lg (by positivity) hL hLg hLLg hsliceRows et
      het_s 1 one_pos het_probe
    1 one_pos le_rfl het_bd i hi t ht
  have hR : EqOn (fun s ↦ f s (e s) - f s 0 - ∑ c, e s c * ∂[c] (f s) 0)
      (fun s ↦ δ₁ ^ 2 * F s (et s)) (Icc a b) := by
    intro s _
    have hee : δ₁ • et s = e s := by rw [het]; simp [smul_smul, mul_inv_cancel₀ hδ.ne']
    change _ = δ₁ ^ 2 * (δ₁⁻¹ ^ 2 * (f s (δ₁ • et s) - f s 0 - δ₁ * ∑ c, et s c * ∂[c] (f s) 0))
    rw [hee]
    have hsum : δ₁ * ∑ c, et s c * ∂[c] (f s) 0 = ∑ c, e s c * ∂[c] (f s) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      change δ₁ * (δ₁⁻¹ * e s c * _) = _; field_simp
    rw [hsum]; field_simp
  have hFe : ContDiffOn ℝ ∞ (fun s ↦ F s (et s)) (Icc a b) :=
    hFs.comp (contDiffOn_id.prodMk het_s) fun s hs ↦
      ⟨hs, by simpa using het_probe s hs 0 (Metric.mem_ball_self one_pos)⟩
  rw [iteratedDerivWithin_congr hR ht,
      iteratedDerivWithin_const_mul ht hU _
      (hFe.contDiffWithinAt ht |>.of_le (by exact_mod_cast le_top)), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < δ₁ ^ 2)]
  calc δ₁ ^ 2 * |iteratedDerivWithin i (fun s ↦ F s (et s)) (Icc a b) t| ≤
        δ₁ ^ 2 * (C * (∑ q ∈ Finset.range (j + 1), Pt ^ (q + 1)) * Lg ^ i) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = C * (∑ q ∈ Finset.range (j + 1), (40 * P ^ 3) ^ (q + 1)) * δ₁ ^ 2 * Lg ^ i := by
      rw [hPt]; ring

/-- Time rows of a vector function pass to each coordinate. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_coordRows {a b : ℝ} (hab : a < b) (y : ℝ → R2)
    (jm : ℕ) (cy : ℕ → ℝ)
    (hy : Layer.FunTimeRows (Icc a b) y jm cy) (c : Fin 2) :
    Layer.FunTimeRows (Icc a b) (fun s ↦ y s c) jm cy := by
  obtain ⟨hys, hyb⟩ := hy
  refine ⟨(EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hys, fun n hn t ht ↦ ?_⟩
  rw [← Layer.timeRows_quad_pres_aux_proj hab _ hys n _ ht c, Real.norm_eq_abs]
  refine le_trans ?_ (hyb n hn t ht)
  have := PiLp.norm_apply_le (iteratedDerivWithin n y (Icc a b) t) c
  rwa [Real.norm_eq_abs] at this

/-- Time rows of the Taylor remainder of a vector field paired with `ξ`, of size
`Ξ δ₁² (Lx + Lg)^i`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_remPair (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : Fin 2 → ℝ → R2 → ℝ) (r : ℝ), 0 < r →
    (∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f c z.1 z.2) (Icc a b ×ˢ Metric.ball 0 r)) →
    ∀ (P L Lg Lx Ξ : ℝ), 1 ≤ P → 0 ≤ L → 1 ≤ Lg → L ≤ Lg → 0 ≤ Lx → 0 ≤ Ξ →
    (∀ c, ∀ p ≤ j, ∀ k ≤ j + 2, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball 0 r) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f c s x) (Icc a b) t) ≤
        ENNReal.ofReal (P ^ (k + 1) * L ^ p)) →
    ∀ (ξ : ℝ → R2), Layer.FunTimeRows (Icc a b) ξ j (fun i ↦ Ξ * Lx ^ i) →
    ∀ (e : ℝ → R2), ContDiffOn ℝ ∞ e (Icc a b) → ∀ (δ₁ : ℝ), 0 < δ₁ → δ₁ ≤ 1 → 3 * δ₁ ≤ r →
    (∀ c' : Fin 2, Kit.Weight.Bdd δ₁ (fun l ↦ Lg ^ l) j (fun s ↦ e s c') (Icc a b)) →
    Layer.FunTimeRows (Icc a b) (fun s ↦ ∑ c : Fin 2, ξ s c *
          (f c s (e s) - f c s 0 - ∑ c', e s c' * ∂[c'] (f c s) 0)) j
        (fun i ↦ C * (∑ q ∈ Finset.range (j + 1), (40 * P ^ 3) ^ (q + 1)) * Ξ *
          δ₁ ^ 2 * (Lx + Lg) ^ i) := by
  obtain ⟨Cq, hCq0, hQ⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_quadRem j
  refine ⟨2 * Cq, by positivity, ?_⟩
  intro a b hab f r hr hf P L Lg Lx Ξ hP hL hLg hLLg hLx hΞ hrows ξ hξ e he δ₁ hδ hδ1 h3 hebd
  have hU := uniqueDiffOn_Icc hab
  have hSr : IsOpen (Metric.ball (0 : R2) r) := Metric.isOpen_ball
  have h0r : (0 : R2) ∈ Metric.ball (0 : R2) r := Metric.mem_ball_self hr
  set Pp : ℝ := ∑ q ∈ Finset.range (j + 1), (40 * P ^ 3) ^ (q + 1) with hPp
  have hPp0 : 0 ≤ Pp := by positivity
  have hein : ∀ s ∈ Icc a b, e s ∈ Metric.ball (0 : R2) r := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    have hc : ∀ c : Fin 2, |e s c| ≤ δ₁ := by
      intro c; have h0 := hebd c 0 (Nat.zero_le _) s hs
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h0
    calc ‖e s‖ ≤ |e s 0| + |e s 1| := norm_le_abs_add_abs _
      _ ≤ δ₁ + δ₁ := add_le_add (hc 0) (hc 1)
      _ < r := by linarith
  have hRem : ∀ c : Fin 2, Layer.FunTimeRows (Icc a b)
      (fun s ↦ f c s (e s) - f c s 0 - ∑ c', e s c' * ∂[c'] (f c s) 0) j (fun i ↦
        Cq * Pp * δ₁ ^ 2 * Lg ^ i) := by
    intro c
    have hpdz : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ∂[c'] (f c s) 0) (Icc a b) := by
      intro c'
      have h2 := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open (f c) a b hab _ hSr (hf c)).2
      exact (h2.clm_apply contDiffOn_const).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦
          ⟨hs, h0r⟩
    have hs1 : ContDiffOn ℝ ∞ (fun s ↦ f c s (e s)) (Icc a b) :=
      (hf c).comp (contDiffOn_id.prodMk he) fun s hs ↦ ⟨hs, hein s hs⟩
    have hs2 : ContDiffOn ℝ ∞ (fun s ↦ f c s 0) (Icc a b) :=
      (hf c).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, h0r⟩
    have hs3 : ContDiffOn ℝ ∞ (fun s ↦ ∑ c', e s c' * ∂[c'] (f c s) 0) (Icc a b) :=
      ContDiffOn.sum fun c' _ ↦
        (((EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn he).mul (hpdz c'))
    refine ⟨(hs1.sub hs2).sub hs3, fun n hn s hs ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have := hQ hab (f c) r hr (hf c) P L Lg hP hL hLg hLLg (hrows c) e he δ₁ hδ hδ1
        h3 hebd n hn s hs
    calc _ ≤ Cq * Pp * δ₁ ^ 2 * Lg ^ n := this
      _ = _ := by ring
  have hprod : ∀ c : Fin 2, Layer.FunTimeRows (Icc a b)
      (fun s ↦ ξ s c * (f c s (e s) - f c s 0 - ∑ c', e s c' * ∂[c'] (f c s) 0)) j
      (fun n ↦ Ξ * (Cq * Pp * δ₁ ^ 2) * (Lx + Lg) ^ n) := by
    intro c
    have hξc := nodeRelN_deriv_bound_s_cyl_7_aux_coordRows hab ξ j _ hξ c
    have hB := Layer.funTimeRows_bilinear hab (ContinuousLinearMap.mul ℝ ℝ) _ _ j _ _
      (fun n ↦ by positivity) hξc (hRem c)
    refine ⟨hB.1, fun n hn s hs ↦ (hB.2 n hn s hs).trans ?_⟩
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (Ξ * Lx ^ i) * (Cq * Pp * δ₁ ^ 2 * Lg ^ (n - i)) =
        Ξ * (Cq * Pp * δ₁ ^ 2) * (Lx + Lg) ^ n :=
      nodeRelN_deriv_bound_s_cyl_7_aux_geomConv Ξ (Cq * Pp * δ₁ ^ 2) Lx Lg n
    change ‖ContinuousLinearMap.mul ℝ ℝ‖ * _ ≤ _
    rw [hsum]
    have h0 : 0 ≤ Ξ * (Cq * Pp * δ₁ ^ 2) * (Lx + Lg) ^ n := by positivity
    calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Ξ * (Cq * Pp * δ₁ ^ 2) * (Lx + Lg) ^ n) ≤
          1 * (Ξ * (Cq * Pp * δ₁ ^ 2) * (Lx + Lg) ^ n) :=
          mul_le_mul_of_nonneg_right hmul h0
      _ = _ := one_mul _
  have hsum2 := (Layer.funTimeRows_add_smul hab _ _ j _ _ (hprod 0) (hprod 1) 1).1
  have hfun : (fun s ↦ ∑ c : Fin 2,
      ξ s c * (f c s (e s) - f c s 0 - ∑ c', e s c' * ∂[c'] (f c s) 0)) =
      fun s ↦ ξ s 0 * (f 0 s (e s) - f 0 s 0 - ∑ c', e s c' * ∂[c'] (f 0 s) 0) +
        ξ s 1 * (f 1 s (e s) - f 1 s 0 - ∑ c', e s c' * ∂[c'] (f 1 s) 0) := by norm_num
  rw [hfun]
  refine ⟨hsum2.1, fun i hi t ht ↦ (hsum2.2 i hi t ht).trans (le_of_eq ?_)⟩
  rw [hPp]; ring

/-- `⟨ξ, U(e) - U(0) - DU(0) e⟩` written in coordinates. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_pairComponents (U : R2 → R2)
    (hU : DifferentiableAt ℝ U 0) (ξ e : R2) :
    inner ℝ ξ (U e - U 0 - fderiv ℝ U 0 e) =
      ∑ c : Fin 2, ξ c * ((fun x ↦ U x c) e - (fun x ↦ U x c) 0 - ∑ c',
        e c' * ∂[c'] (fun x ↦ U x c) 0) := by
  have hcomp : ∀ c : Fin 2, fderiv ℝ (fun x ↦ U x c) 0 =
      (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).comp (fderiv ℝ U 0) := by
    intro c
    exact ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).hasFDerivAt.comp (0 : R2) hU.hasFDerivAt).fderiv
  have hbasis : e = e 0 • EuclideanSpace.single 0 (1 : ℝ) +
      e 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have hlin : ∀ c : Fin 2, ∑ c', e c' * ∂[c'] (fun x ↦ U x c) 0 = (fderiv ℝ U 0 e) c := by
    intro c
    simp only [PDE.partialDeriv, hcomp, ContinuousLinearMap.comp_apply, Fin.sum_univ_two]
    conv_rhs => rw [hbasis]
    simp only [map_add, map_smul]
    simp [smul_eq_mul]
  simp only [hlin]
  rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Time rows `K₄.P^(k+1) L^q` of the node background velocity on the disc of radius
`min(2, r₀/2)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_bgField {κ : ℝ} {p : Layer.LayerParams}
    {B : Layer.NodeBackground g} {K₄ : Layer.S4Const} {n : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : Layer.BgTimeDataRing κ p B K₄ n L) (hn : n ≤ p.m0 + 1) :
    (∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fun c s x ↦ B.U s x c) c z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball 0 (min 2 (g.r₀ / 2)))) ∧
    (∀ c : Fin 2, ∀ q ≤ n, ∀ k ≤ n + 3, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnormOn (Metric.ball 0 (min 2 (g.r₀ / 2))) k (fun x ↦
        iteratedDerivWithin q (fun s ↦ (fun c s x ↦ B.U s x c) c s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ q)) ∧
    0 < min 2 (g.r₀ / 2) := by
  have hr0 := g.r₀_pos
  have hr : 0 < min 2 (g.r₀ / 2) := lt_min (by norm_num) (by linarith)
  have hball_slab : Metric.ball (0 : R2) (min 2 (g.r₀ / 2)) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖x‖ < g.r₀ / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    linarith
  have hball2 : Metric.ball (0 : R2) (min 2 (g.r₀ / 2)) ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨fun c ↦ ?_, fun c q hq k hk t ht ↦ ?_, hr⟩
  · have h := (Layer.NodeBackground.WellFormed.smoothU_slab hwf).mono
        (Set.prod_mono le_rfl hball_slab)
    exact (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn h
  · have hk' : k ≤ p.m0 + 2 +
        (p.M + 1) *
        (2 * p.M + 2) := by nlinarith [Nat.zero_le (p.M * (2 * p.M + 2)), Nat.zero_le p.M]
    exact (Analysis.cnormOn_mono_set hball2 k _).trans (hbg.planar.dtU' q hq t ht c k hk')

/-- Time rows of the quadratic Taylor term of the background velocity at the node, paired with
`ξ`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_taylorT (j : ℕ) : ∃ Ct : ℝ, 0 ≤ Ct ∧
    ∀ (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr),
    Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T →
    ThresholdsR NStar Cr Cg K hK χ₀ hχ b T → ∀ m : ℕ, 1 ≤ m → j ≤ (T.pl.P m).m0 →
    ∀ τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar,
    ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ'), T.IsKinOnRing m τ' R →
    ∀ K₄ : Layer.S4Const,
    Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
    ∀ L : ℝ, Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ (j + 1) L →
    ∀ a' b' : ℝ, a' < b' → T.pl.tIn m ≤ a' → b' ≤ τ' →
    ∀ Sz Rt : ℝ, 0 ≤ Sz → 0 ≤ Rt →
    (∀ j', 1 ≤ j' → j' ≤ j + 1 →
      ∀ u ∈ Icc a' b', ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m))
      u‖ ≤ Sz * Rt ^ (j' - 1)) →
    T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) →
    Layer.FunTimeRows (Icc a' b')
      (fun s ↦ inner ℝ (T.pl.xi m s) ((T.nbg m τ').U s (-T.nodeRel m s) - (T.nbg m τ').U s 0 -
        fderiv ℝ ((T.nbg m τ').U s) 0 (-T.nodeRel m s)))
      (j + 1)
      (fun i ↦ Ct *
        (∑ q ∈ Finset.range (j + 2), (40 * K₄.P ^ 3) ^ (q + 1)) *
        (T.pl.N m * Layer.rowG 18 (j + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β)) *
          (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ^ 2 *
        (L + (1 + L + Rt + Sz / (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) ^ i) := by
  obtain ⟨Cr2, hCr2, hRP⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_remPair (j + 1)
  refine ⟨Cr2, hCr2, ?_⟩
  intro NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm hcap τ' hτ' R hKin K₄ hRH L hBg a' b' hab ha hb Sz Rt
      hSz hRt hrows hbox
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hera : T.pl.tIn m < τ' := hτ'.1
  set ρ : ℝ := T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m with hρ
  have hwf : (T.nbg m τ').WellFormed := hRH.wf
  obtain ⟨hfs, hfrows, hr0⟩ :=
    nodeRelN_deriv_bound_s_cyl_7_aux_bgField (K₄ := K₄) hwf hBg (by omega)
  have hP1 : 1 ≤ K₄.P := K₄.P_one
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans hP1) hBg.planar.P_le
  have hBgj : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ j L :=
    Layer.bgTimeDataRing_mono hBg (Nat.le_succ _)
  have hξE := nodeRelN_deriv_bound_s_cyl_7_aux_xiRows Cr T m hm τ' R hKin K₄ hRH j L hBgj hera
  have hξW := (Layer.funTimeRows_restrict hab ha hb _ hξE.1).2.2 _ _ hξE
  have hpN : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right (by omega)]
  have hN : 0 < T.pl.N m := by rw [hpN]; unfold Layer.LayerParams.N; positivity
  have hlog1 : 1 ≤ Real.log (T.pl.P m).N := hRH.gauge.one_le_log_N
  have hG1 : 1 ≤ T.gaugeL Cg m := by
    change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
    unfold Layer.LayerParams.gauge
    exact Real.one_le_rpow hlog1
        (by have := hΘ.cg (T.pl.P m).β (T.pl.P m).β_pos; have := (T.pl.P m).β_pos; positivity)
  have hρpos : 0 < ρ := by
    rw [hρ]; exact mul_pos (Real.rpow_pos_of_pos hN _) (zero_lt_one.trans_le hG1)
  have hbT : b' < T.pl.Tstar := lt_of_le_of_lt hb hτ'.2
  set Lg' : ℝ := 1 + L + Rt + Sz / ρ with hLg'
  have hLg'1 : 1 ≤ Lg' := by rw [hLg']; have := div_nonneg hSz hρpos.le; linarith
  have hnode : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) := by
    have h0 : 0 ≤ T.pl.tIn m := by
      change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
    exact (hΘ.node m).sub (hΘ.xc.mono fun s hs ↦ ⟨h0.trans hs.1, hs.2⟩)
  have hdist : ∀ u ∈ Icc a' b', ‖T.nodeRel m u‖ ≤ ρ := fun u hu ↦
    nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm u ⟨ha.trans hu.1, lt_of_le_of_lt hu.2 hbT⟩
  obtain ⟨heS, hebd⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_dBdd T m hab ha hbT hnode (j + 1) Sz Rt ρ
      ρ Lg' hRt hLg'1
    (by rw [hLg']; have := div_nonneg hSz hρpos.le; linarith) le_rfl
    (by rw [hLg']; have h1 : Sz = ρ * (Sz / ρ) := by field_simp
        nlinarith [hρpos.le, hSz, hRt, hL0, div_nonneg hSz hρpos.le]) hρpos.le hrows hdist
  have hr : 0 < min 2 (g.r₀ / 2) := hr0
  have hfW : ∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m τ').U z.1 z.2 c)
      (Icc a' b' ×ˢ Metric.ball 0 (min 2 (g.r₀ / 2))) :=
    fun c ↦ (hfs c).mono (Set.prod_mono (Icc_subset_Icc ha hb) le_rfl)
  have hrowsW : ∀ c, ∀ p ≤ j + 1, ∀ k ≤ j + 1 + 2, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.ball 0 (min 2 (g.r₀ / 2))) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ (T.nbg m τ').U s x c) (Icc a' b') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ p) := by
    intro c p hp k hk t ht
    have hEq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ (T.nbg m τ').U s x c) (Icc a' b') t)
        (fun x ↦ iteratedDerivWithin p (fun s ↦ (T.nbg m τ').U s x c) (Icc (T.pl.tIn m) τ') t)
          (Metric.ball 0 (min 2 (g.r₀ / 2))) := by
      intro x hx
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ (T.nbg m τ').U s x c) (Icc (T.pl.tIn m) τ') :=
        (hfs c).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, hx⟩
      exact (Layer.funTimeRows_restrict hab ha hb _ hsl).2.1 p t ht
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball hEq]
    exact hfrows c p hp k (by omega) t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hρ1 : ρ ≤ 1 := le_trans (le_trans hbox (min_le_left _ _)) (by norm_num)
  have h3ρ : 3 * ρ ≤ min 2 (g.r₀ / 2) := by
    have h1 : ρ ≤ 1 / 8 := le_trans hbox (min_le_left _ _)
    have h2 : ρ ≤ g.R₀ / 16 := le_trans hbox (min_le_right _ _)
    have := g.R₀_le
    exact le_min (by linarith) (by linarith)
  have hΞ0 : 0 ≤ T.pl.N m * Layer.rowG 18 (j + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    have : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := zero_le_one.trans (K₄.P_one.trans hRH.gauge.P)
    have : 0 ≤ Layer.rowG 18 (j + 1) := by unfold Layer.rowG; positivity
    positivity
  have hmain := hRP hab (fun c s x ↦ (T.nbg m τ').U s x c) _ hr hfW K₄.P L Lg' L _ hP1 hL0 hLg'1
      (by rw [hLg']; have := div_nonneg hSz hρpos.le; linarith)
    hL0 hΞ0 hrowsW (T.pl.xi m) hξW (fun s ↦ -T.nodeRel m s) heS ρ hρpos hρ1 h3ρ hebd
  have heq : EqOn
      (fun s ↦ inner ℝ (T.pl.xi m s) ((T.nbg m τ').U s (-T.nodeRel m s) - (T.nbg m τ').U s 0 -
        fderiv ℝ ((T.nbg m τ').U s) 0 (-T.nodeRel m s)))
      (fun s ↦ ∑ c : Fin 2, T.pl.xi m s c *
        ((fun c s x ↦ (T.nbg m τ').U s x c) c s (-T.nodeRel m s) -
          (fun c s x ↦ (T.nbg m τ').U s x c) c s 0 -
          ∑ c', (-T.nodeRel m s) c' * ∂[c'] ((fun c s x ↦ (T.nbg m τ').U s x c) c s) 0))
            (Icc a' b') := by
    intro s hs
    have hdU : DifferentiableAt ℝ ((T.nbg m τ').U s) 0 :=
      Layer.NodeBackground.WellFormed.differentiableAt_U_zero hwf s ⟨ha.trans hs.1, hs.2.trans hb⟩
    exact nodeRelN_deriv_bound_s_cyl_7_aux_pairComponents ((T.nbg m τ').U s) hdU (T.pl.xi m s)
        (-T.nodeRel m s)
  have h2 := nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr hmain heq
  refine ⟨h2.1, fun i hi t ht ↦ (h2.2 i hi t ht).trans (le_of_eq ?_)⟩
  simp only [hρ, hLg']

end SolutionConstruction
end Ring
end EulerBlowup
