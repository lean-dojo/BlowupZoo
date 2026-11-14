/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import EulerBlowup.Evolution.RecipeRegR.Velocity
import CAS.CEGA

/-!
# Regularity of the background jets

The coefficients that the background contributes to the ring recipe, the Taylor polynomials at the
node of `1 / r`, `r_c / r`, `1 / r³`, the effective buoyancy `κ_eff`, `gz` and `ω / r`, form smooth
families on regular data (`reg_bgJetsR_fam`). Their jets are Leibniz sums against the jets of
`c / r^k` seen from the node (`reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa`,
`smoothFam_taylorTrunc_of_jet_eq_sum`). They have `C^n` size bounds (`reg_bgJetsR_size`) and
Lipschitz bounds for close data (`reg_bgJetsR_lip`), and the node-line vorticity term `FtO_Hline`
stays in the package `PresPkg` with a size bound (`reg_FtO_Hline_pkg`, `reg_FtO_Hline_size`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

/-- Mixed partials of a translate at 0 are the mixed partials at the translation point. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_mixed_transl (F : R2 → ℝ) (a : R2) (p q : ℕ) :
    Analysis.mixedPartial p q (fun y ↦ F (a + y)) 0 = Analysis.mixedPartial p q F a := by
  unfold Analysis.mixedPartial
  rw [Layer.iteratedPartialDeriv_comp_const_add, add_zero]

/-- A function smooth on an open set has each mixed partial bounded and Lipschitz on a compact
convex subset. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds {U K : Set R2} (hU : IsOpen U)
    (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U)
    {F : R2 → ℝ} (hF : ContDiffOn ℝ ∞ F U) (p q : ℕ) :
    ∃ B₀ L₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ L₀ ∧ (∀ y ∈ K, |Analysis.mixedPartial p q F y| ≤ B₀) ∧
      ∀ y ∈ K, ∀ z ∈ K, |Analysis.mixedPartial p q F y - Analysis.mixedPartial p q F z| ≤
        L₀ * ‖y - z‖ := by
  have hFd : ContDiffOn ℝ ∞ (Analysis.mixedPartial p q F) U := cnormOn_add_le_aux_smooth hU hF _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hFd.continuousOn.mono hKU)
  have hdF : ContinuousOn (fderiv ℝ (Analysis.mixedPartial p q F)) U :=
    hFd.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (hdF.mono hKU)
  refine ⟨max C 0, max C' 0, le_max_right _ _, le_max_right _ _, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have := hC y hy
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hdiff : ∀ x ∈ K, DifferentiableAt ℝ (Analysis.mixedPartial p q F) x := fun x hx ↦
      (hFd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hKU hx))
    have h := hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := max C' 0) hdiff
      (fun x hx ↦ (hC' x hx).trans (le_max_left C' 0)) hz hy
    rw [Real.norm_eq_abs] at h
    exact h

/-- The same with one bound and one Lipschitz constant for all mixed partials up to order `m`. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds_unif {U K : Set R2} (hU : IsOpen U)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U)
    {F : R2 → ℝ} (hF : ContDiffOn ℝ ∞ F U) (m : ℕ) :
    ∃ B₀ L₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ L₀ ∧
    (∀ p q : ℕ, p + q ≤ m → ∀ y ∈ K, |Analysis.mixedPartial p q F y| ≤ B₀) ∧
      ∀ p q : ℕ, p + q ≤ m → ∀ y ∈ K, ∀ z ∈ K, |Analysis.mixedPartial p q F y -
        Analysis.mixedPartial p q F z| ≤ L₀ * ‖y - z‖ := by
  choose B L hB hL hb hl using fun pq : ℕ × ℕ ↦
      reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds hU hK hKc hKU hF pq.1 pq.2
  set I : Finset (ℕ × ℕ) := Finset.range (m + 1) ×ˢ Finset.range (m + 1) with hI
  have hmem : ∀ p q : ℕ, p + q ≤ m → (p, q) ∈ I := fun p q h ↦ by grind
  refine ⟨∑ pq ∈ I, B pq, ∑ pq ∈ I, L pq, Finset.sum_nonneg fun pq _ ↦
      hB pq, Finset.sum_nonneg fun pq _ ↦ hL pq,
    fun p q hpq y hy ↦ ?_, fun p q hpq y hy z hz ↦ ?_⟩
  · exact (hb (p, q) y hy).trans (Finset.single_le_sum (fun pq _ ↦ hB pq) (hmem p q hpq))
  · exact (hl (p, q) y hy z hz).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun pq _ ↦ hL pq) (hmem p q hpq))
      (norm_nonneg _))

/-- Functions that agree on an open set containing 0 have the same mixed partials at 0. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_local {S : Set R2} (hS : IsOpen S)
    (h0 : (0 : R2) ∈ S)
    {f g : R2 → ℝ} (h : EqOn f g S) (p q : ℕ) :
    Analysis.mixedPartial p q f 0 = Analysis.mixedPartial p q g 0 :=
  Evolution.iterPartial_congr hS h _ h0

/-- The mixed partials at 0 of `∂₀ f` are those of `f` with one more `∂₀`. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_pd0 {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    Analysis.mixedPartial a b (pd 0 f) 0 = Analysis.mixedPartial (a + 1) b f 0 := by
  have e1 : Analysis.mixedPartial a b (pd 0 f) =
      iteratedPartialDeriv ((List.replicate a (0 : Fin 2) ++
        List.replicate b (1 : Fin 2)) ++ [0]) f := by
    rw [Analysis.iterPartial_append]
    rfl
  rw [e1, Analysis.iterPartial_eq_mixedPartial (hf.of_le (by exact_mod_cast le_top)) _ le_rfl]
  congr 1 <;> simp [List.count_replicate]

/-- The closed core disc is off the axis, a node plus an offset of size below `R₀ / 2` stays in it,
and the distance to the axis is `r₀ + y 1`. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_half (g : RingGeom) (k : ℕ) :
    IsOpen {y : R2 | 0 < g.rad y} ∧
    ContDiffOn ℝ ∞ (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) {y : R2 | 0 < g.rad y} ∧
    IsCompact (Metric.closedBall (0 : R2) g.R₀) ∧ Convex ℝ (Metric.closedBall (0 : R2) g.R₀) ∧
    Metric.closedBall (0 : R2) g.R₀ ⊆ {y : R2 | 0 < g.rad y} ∧
    (∀ xc : R2, g.NodeOK xc → ∀ x ∈ Metric.ball (0 : R2) (g.R₀ / 2), xc + x ∈
      Metric.closedBall (0 : R2) g.R₀) ∧
    (∀ y : R2, g.rad y = g.r₀ + y 1) := by
  have hrad : ∀ y : R2, g.rad y = g.r₀ + y 1 := fun y ↦ by simp [RingGeom.rad, Ring3D.rr]
  have hc : Continuous (fun y : R2 ↦ g.rad y) := by
    have : (fun y : R2 ↦ g.rad y) = fun y ↦ g.r₀ + y 1 := funext hrad
    rw [this]; fun_prop
  have hU : IsOpen {y : R2 | 0 < g.rad y} := isOpen_lt continuous_const hc
  have hsm : ContDiffOn ℝ ∞ (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) {y : R2 | 0 < g.rad y} := by
    have h1 : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
      have : (fun y : R2 ↦ g.rad y) = fun y ↦ g.r₀ + y 1 := funext hrad
      rw [this]
      exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (h1.pow k).contDiffOn.inv fun y hy ↦ pow_ne_zero _ (ne_of_gt hy)
  have hR := g.R₀_le
  have hr := g.r₀_pos
  refine ⟨hU, hsm, isCompact_closedBall _ _, convex_closedBall _ _, fun y hy ↦
      ?_, fun xc hxc x hx ↦ ?_, hrad⟩
  · have h1 : |y 1| ≤ g.R₀ := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 hy)
    change 0 < g.rad y
    rw [hrad]
    linarith [abs_le.1 h1]
  · rw [mem_closedBall_zero_iff]
    have h1 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h2 : ‖x‖ < g.R₀ / 2 := mem_ball_zero_iff.1 hx
    linarith [norm_add_le xc x]

/-- A smooth function on the plane that equals `c / r^k` near a node, used to take jets of
`r^(-k)`. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_standin (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc)
    (k : ℕ) (c : ℝ) :
    ∃ Gs : R2 → ℝ, ContDiff ℝ ∞ Gs ∧
      EqOn (fun x ↦ c * ((g.radN xc x) ^ k)⁻¹) Gs (Metric.ball (0 : R2) (g.R₀ / 4)) := by
  obtain ⟨hU, hsm, -, -, -, -, hrad⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g k
  have hR := g.R₀_pos
  have hRle := g.R₀_le
  have hr := g.r₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨g.R₀ / 4, g.R₀ / 2, by positivity, by linarith⟩
  refine ⟨fun x ↦ χ x * (c * ((g.radN xc x) ^ k)⁻¹), ?_, fun x hx ↦ ?_⟩
  · have hpos : ∀ x ∈ Metric.ball (0 : R2) g.R₀, 0 < g.radN xc x := by
      intro x hx
      change 0 < g.rad (xc + x)
      rw [hrad]
      have h1 : |xc 1| ≤ g.R₀ / 2 := by
        have := PiLp.norm_apply_le xc 1
        rw [Real.norm_eq_abs] at this
        exact this.trans hxc
      have h2 : |x 1| ≤ g.R₀ := by
        have := PiLp.norm_apply_le x 1
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_of_lt (mem_ball_zero_iff.1 hx))
      have : (xc + x) 1 = xc 1 + x 1 := rfl
      rw [this]
      linarith [abs_le.1 h1, abs_le.1 h2]
    have hsmB : ContDiffOn ℝ ∞ (fun x ↦ χ x * (c * ((g.radN xc x) ^ k)⁻¹))
        (Metric.ball (0 : R2) g.R₀) := by
      refine χ.contDiff.contDiffOn.mul (contDiffOn_const.mul ?_)
      have hmaps : Set.MapsTo (fun x : R2 ↦ xc + x) (Metric.ball (0 : R2) g.R₀)
          {y : R2 | 0 < g.rad y} :=
        fun x hx ↦ hpos x hx
      exact hsm.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
    refine contDiff_of_contDiffOn_tsupport_subset Metric.isOpen_ball hsmB ?_
    refine (tsupport_mul_subset_left (f := fun x ↦ χ x)).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change g.R₀ / 2 < g.R₀; linarith)
  · change c * ((g.radN xc x) ^ k)⁻¹ = χ x * (c * ((g.radN xc x) ^ k)⁻¹)
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

/-- Leibniz rule for the jet at the node of `f · c r^(-k)`. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_comp (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc)
    (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (c : ℝ) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ f x * (c * ((g.radN xc x) ^ k)⁻¹)) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * Analysis.mixedPartial a b f 0 *
          (c * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) xc) := by
  obtain ⟨Gs, hGs, hEq⟩ := reg_bgJetsR_fam_s_cyl_0_aux_standin g xc hxc k c
  have hS : IsOpen (Metric.ball (0 : R2) (g.R₀ / 4)) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 4) :=
    Metric.mem_ball_self (by have := g.R₀_pos; positivity)
  have e1 : Analysis.mixedPartial p q (fun x ↦ f x * (c * ((g.radN xc x) ^ k)⁻¹)) 0 =
      Analysis.mixedPartial p q (fun x ↦ f x * Gs x) 0 :=
    reg_bgJetsR_fam_s_cyl_0_aux_jet_local hS h0 (fun x hx ↦ by
      show f x * _ = f x * Gs x; exact congrArg (fun z ↦ f x * z) (hEq hx)) p q
  rw [e1, Analysis.E23_leibniz p q f Gs (hf.of_le (by exact_mod_cast le_top))
      (hGs.of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [← reg_bgJetsR_fam_s_cyl_0_aux_jet_local hS h0 hEq (p - a) (q - b)]
  have e2 : (fun x ↦ c * ((g.radN xc x) ^ k)⁻¹) = fun x ↦
      c * (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc + x) := rfl
  rw [e2]
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_const_mul]
  change c * iteratedPartialDeriv _ (fun y ↦ (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc + y)) 0 = _
  rw [Layer.iteratedPartialDeriv_comp_const_add (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) xc, add_zero]

/-- Along a continuous node path off the axis, the mixed partials of `r^(-k)` at the node are
continuous in time. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_path_cont (g : RingGeom) (k : ℕ)
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (p q : ℕ) :
    ContinuousOn (fun t ↦ Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc t)) I := by
  obtain ⟨hU, hsm, -, -, hKU, hball, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g k
  have hmaps : Set.MapsTo xc I {y : R2 | 0 < g.rad y} := fun t ht ↦ by
    have := hball (xc t) (hok t ht) 0 (Metric.mem_ball_self (by have := g.R₀_pos; positivity))
    rw [add_zero] at this
    exact hKU this
  exact (cnormOn_add_le_aux_smooth hU hsm _).continuousOn.comp hxc hmaps

/-- The jet at offset 0 of `1 / r` seen from the node is the jet of `1 / r` at the node. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_invR (g : RingGeom) (xc : R2) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ (g.radN xc x)⁻¹) 0 =
      Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc := by
  have e : (fun x ↦ (g.radN xc x)⁻¹) = fun x ↦ (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc + x) := by
    funext x; simp only [pow_one]; rfl
  rw [e]; exact reg_bgJetsR_fam_s_cyl_0_aux_mixed_transl (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc p q

/-- The jet of `c / r` seen from the node. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_cR (g : RingGeom) (xc : R2) (c : ℝ) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ c / g.radN xc x) 0 =
      c * Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc := by
  have e : (fun x ↦ c / g.radN xc x) = fun x ↦ c * (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc + x) := by
    funext x; simp only [pow_one, div_eq_mul_inv]; rfl
  rw [e]
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_const_mul]
  change c * iteratedPartialDeriv _ (fun y ↦ (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc + y)) 0 = _
  rw [Layer.iteratedPartialDeriv_comp_const_add (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc, add_zero]

/-- The jet of `1 / r³` seen from the node. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3 (g : RingGeom) (xc : R2) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ ((g.radN xc x) ^ 3)⁻¹) 0 =
      Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc := by
  have e : (fun x ↦ ((g.radN xc x) ^ 3)⁻¹) = fun x ↦
      (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) (xc + x) := rfl
  rw [e]; exact reg_bgJetsR_fam_s_cyl_0_aux_mixed_transl (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc p q

/-- Leibniz rule for the jet of the effective buoyancy `2 f / r³`. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc)
    (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ 2 * f x / (g.radN xc x) ^ 3) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * Analysis.mixedPartial a b f 0 *
          (2 * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc) := by
  have e : (fun x ↦ 2 * f x / (g.radN xc x) ^ 3) = fun x ↦ f x * (2 * ((g.radN xc x) ^ 3)⁻¹) := by
    grind
  rw [e, reg_bgJetsR_fam_s_cyl_0_aux_jet_comp g xc hxc f hf 3 2 p q]

/-- Leibniz rule for the jet of `2 ∂₀ f / r³`. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_gz (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ 2 * pd 0 f x / (g.radN xc x) ^ 3) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * Analysis.mixedPartial (a + 1) b f 0 *
          (2 * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc) := by
  have hpd : ContDiff ℝ ∞ (pd 0 f) := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g xc hxc (pd 0 f) hpd p q]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_pd0 hf]

/-- Leibniz rule for the jet of `f / r`. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_jet_omR (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc)
    (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (p q : ℕ) :
    Analysis.mixedPartial p q (fun x ↦ f x / g.radN xc x) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * Analysis.mixedPartial a b f 0 *
          (1 * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc) := by
  have e : (fun x ↦ f x / g.radN xc x) = fun x ↦ f x * (1 * ((g.radN xc x) ^ 1)⁻¹) := by grind
  rw [e, reg_bgJetsR_fam_s_cyl_0_aux_jet_comp g xc hxc f hf 1 1 p q]

/-- Along a continuous node path, the Taylor polynomials of `1 / r` form a smooth family. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_invR (g : RingGeom) (M : ℕ)
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ (g.radN (xc t) x)⁻¹) x) := by
  refine Evolution.smoothFam_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ (g.radN (xc t) x)⁻¹) 0) =
      fun t ↦ Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc t) :=
        funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_invR g (xc t) p q
  rw [e]; exact reg_bgJetsR_fam_s_cyl_0_aux_path_cont g 1 hxc hok p q

/-- The Taylor polynomials of `c(t) / r` form a smooth family. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_cR (g : RingGeom) (M : ℕ) {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) {c : ℝ → ℝ} (hc : ContinuousOn c I) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ c t / g.radN (xc t) x) x) := by
  refine Evolution.smoothFam_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ c t / g.radN (xc t) x) 0) =
      fun t ↦ c t * Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc t) :=
        funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_cR g (xc t) (c t) p q
  rw [e]; exact hc.mul (reg_bgJetsR_fam_s_cyl_0_aux_path_cont g 1 hxc hok p q)

/-- The Taylor polynomials of `1 / r³` form a smooth family. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_invR3 (g : RingGeom) (M : ℕ)
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ ((g.radN (xc t) x) ^ 3)⁻¹) x) := by
  refine Evolution.smoothFam_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ ((g.radN (xc t) x) ^ 3)⁻¹) 0) =
      fun t ↦ Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) (xc t) :=
        funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3 g (xc t) p q
  rw [e]; exact reg_bgJetsR_fam_s_cyl_0_aux_path_cont g 3 hxc hok p q

/-- A Taylor-truncated family is smooth when each jet at the origin is a Leibniz sum of continuous
coefficients against the jets of `c / rad ^ k` along the centre path. -/
private theorem smoothFam_taylorTrunc_of_jet_eq_sum (g : RingGeom) (M k : ℕ) (c : ℝ)
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I) (hok : ∀ t ∈ I, g.NodeOK (xc t)) {F : ℝ → R2 → ℝ} (u : ℝ → ℕ → ℕ → ℝ)
    (hu : ∀ a b : ℕ, a + b ≤ M → ContinuousOn (fun t ↦ u t a b) I)
    (hF : ∀ t ∈ I, ∀ p q : ℕ, Analysis.mixedPartial p q (F t) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * u t a b *
          (c * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc t))) :
    Evolution.SmoothFam I univ (fun t x ↦ Analysis.taylorTrunc M (F t) x) := by
  refine Evolution.smoothFam_taylorTrunc I M _ fun p q hpq ↦ ?_
  refine (continuousOn_finsetSum _ fun a ha ↦ continuousOn_finsetSum _ fun b hb ↦ ?_).congr
    fun t ht ↦ hF t ht p q
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  exact (continuousOn_const.mul (hu a b (by omega))).mul
    (continuousOn_const.mul (reg_bgJetsR_fam_s_cyl_0_aux_path_cont g k hxc hok _ _))

/-- The Taylor polynomials of the effective buoyancy `2 f / r³` form a smooth family when the jets
of `f` are continuous in time. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_kappa (g : RingGeom) (M : ℕ)
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M → ContinuousOn (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ 2 * f t x / (g.radN (xc t) x) ^ 3) x) :=
  smoothFam_taylorTrunc_of_jet_eq_sum g M 3 2 hxc hok (fun t a b ↦
    Analysis.mixedPartial a b (f t) 0) hj
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g (xc t) (hok t ht) (f t) (hf t ht)

/-- The Taylor polynomials of `2 ∂₀ f / r³` form a smooth family. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_gz (g : RingGeom) (M : ℕ) {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M + 1 → ContinuousOn (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ 2 * pd 0 (f t) x / (g.radN (xc t) x) ^ 3) x) :=
  smoothFam_taylorTrunc_of_jet_eq_sum g M 3 2 hxc hok (fun t a b ↦
    Analysis.mixedPartial (a + 1) b (f t) 0)
    (fun a b hab ↦ hj (a + 1) b (by omega))
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_gz g (xc t) (hok t ht) (f t) (hf t ht)

/-- The Taylor polynomials of `f / r` form a smooth family. -/
private theorem reg_bgJetsR_fam_s_cyl_0_aux_fam_omR (g : RingGeom) (M : ℕ) {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContinuousOn xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M → ContinuousOn (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFam I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ f t x / g.radN (xc t) x) x) :=
  smoothFam_taylorTrunc_of_jet_eq_sum g M 1 1 hxc hok (fun t a b ↦
    Analysis.mixedPartial a b (f t) 0) hj
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_omR g (xc t) (hok t ht) (f t) (hf t ht)

/-- On regular data the node scalars `ω_c / r_c`, `H` and the jets of the background swirl and
vorticity at the node are continuous in time. -/
theorem reg_bgJetsR_fam_s_cyl_0_aux_scalars {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g} {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) :
    ContinuousOn B.rc (Icc B.tIn τ) ∧ (∀ t ∈ Icc B.tIn τ, 7 * g.r₀ / 8 ≤ B.rc t ∧ 0 < B.rc t) ∧
    ContinuousOn B.mu (Icc B.tIn τ) ∧ ContinuousOn B.kappaC (Icc B.tIn τ) ∧
    ContinuousOn B.gz (Icc B.tIn τ) ∧
    ContinuousOn (fun t ↦ B.OmC t / B.rc t) (Icc B.tIn τ) ∧
    (∀ i : Fin 2, ContinuousOn (fun t ↦ B.H t i) (Icc B.tIn τ)) ∧
    (∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContinuousOn (fun t ↦ Analysis.mixedPartial a b (B.Th t) 0) (Icc B.tIn τ)) ∧
    (∀ a b : ℕ, a + b ≤ p.M →
      ContinuousOn (fun t ↦ Analysis.mixedPartial a b (B.Om t) 0) (Icc B.tIn τ)) := by
  have hxc := h.xc_cont
  have hok := h.node_ok
  have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
  have hrad := (reg_bgJetsR_fam_s_cyl_0_aux_half g 1).2.2.2.2.2.2
  have hr0 := g.r₀_pos
  have hR := g.R₀_le
  have erc : B.rc = fun t ↦ g.r₀ + (B.xc t) 1 := funext fun t ↦ hrad _
  have hrc : ContinuousOn B.rc (Icc B.tIn τ) := by
    rw [erc]
    exact continuousOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hxc)
  have hrc7 : ∀ t ∈ Icc B.tIn τ, 7 * g.r₀ / 8 ≤ B.rc t ∧ 0 < B.rc t := by
    intro t ht
    have h1 : |(B.xc t) 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le (B.xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hok t ht)
    rw [erc]
    constructor <;> (simp only; linarith [abs_le.1 h1])
  have hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContinuousOn (fun t ↦ Analysis.mixedPartial a b (B.Th t) 0) (Icc B.tIn τ) := by
    intro a b hab
    rcases Nat.lt_or_ge (a + b) (p.M + 1) with hlt | hge
    · exact h.planar.jTh_cont a b (by omega)
    · exact h.jTh_hi_cont a b (by omega)
  have hjOm : ∀ a b : ℕ, a + b ≤ p.M →
      ContinuousOn (fun t ↦ Analysis.mixedPartial a b (B.Om t) 0) (Icc B.tIn τ) :=
    fun a b hab ↦ h.planar.jOm_cont a b hab
  have hrc3 : ContinuousOn (fun t ↦ B.rc t ^ 3) (Icc B.tIn τ) := hrc.pow 3
  have hrc3ne : ∀ t ∈ Icc B.tIn τ, B.rc t ^ 3 ≠ 0 :=
    fun t ht ↦ pow_ne_zero _ (ne_of_gt (hrc7 t ht).2)
  refine ⟨hrc, hrc7, ?_, ?_, ?_, ?_, ?_, hjTh, hjOm⟩
  · change ContinuousOn (fun t ↦ (B.xcdot t) 1 / B.rc t) (Icc B.tIn τ)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        h.xcdot_cont).div hrc
      fun t ht ↦ ne_of_gt (hrc7 t ht).2
  · change ContinuousOn (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) (Icc B.tIn τ)
    have hG : ContinuousOn (fun t ↦ B.GamC t) (Icc B.tIn τ) := hjTh 0 0 (by omega)
    exact ((continuousOn_const.mul hG).div hrc3 hrc3ne)
  · change ContinuousOn (fun t ↦ 2 * (B.G t 0) / B.rc t ^ 3) (Icc B.tIn τ)
    have e : (fun t ↦ B.G t 0) = fun t ↦ Analysis.mixedPartial 1 0 (B.Th t) 0 :=
      funext fun t ↦ (Evolution.reg_bgScalars_fam_aux_G B.toBackground t).1
    exact ((continuousOn_const.mul (by rw [e]; exact hjTh 1 0 (by omega))).div hrc3 hrc3ne)
  · have hO : ContinuousOn (fun t ↦ B.OmC t) (Icc B.tIn τ) := hjOm 0 0 (by omega)
    exact hO.div hrc fun t ht ↦ ne_of_gt (hrc7 t ht).2
  · intro i
    have e : (fun t ↦ B.H t) = fun t ↦ (Analysis.mixedPartial 1 0 (B.Om t) 0) • (e 0 : R2) +
        (Analysis.mixedPartial 0 1 (B.Om t) 0) • e 1 := rfl
    have hH : ContinuousOn (fun t ↦ B.H t) (Icc B.tIn τ) := by
      rw [e]
      exact ((hjOm 1 0 (by omega)).smul continuousOn_const).add
          ((hjOm 0 1 (by omega)).smul continuousOn_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hH

/-- The ring background coefficients of the recipe are smooth families on regular data: the Taylor
polynomials of `1 / r`, `r_c / r`, `1 / r³`, `κ_eff`, `gz`, `ω / r`, and the node scalars `H`,
`ω_c / r_c`, `gz`, `κ_C`, `μ`, `r_c` are continuous. -/
theorem reg_bgJetsR_fam {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (i : Fin 2) :
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ -B.PMinvR p.M t x) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ -(B.PMU p.M t x 1 * B.PMinvR p.M t x) -
      B.mu t * (B.PMrcOverR p.M t x - 1)) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ -B.PMOmOverR p.M t x) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ -(B.PMgz p.M t x - B.gz t)) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ -B.PMinvR3 p.M t x) ∧
    ContinuousOn (fun t ↦ B.H t i) (Icc B.tIn τ) ∧
    ContinuousOn (fun t ↦ -(B.OmC t / B.rc t)) (Icc B.tIn τ) ∧
    ContinuousOn (fun t ↦ -B.gz t) (Icc B.tIn τ) ∧ ContinuousOn B.kappaC (Icc B.tIn τ) ∧
    ContinuousOn B.mu (Icc B.tIn τ) ∧ ContinuousOn B.rc (Icc B.tIn τ) := by
  obtain ⟨hrc, hrc7, hmu, hkap, hgz, hOmC, hH, hjTh, hjOm⟩ := reg_bgJetsR_fam_s_cyl_0_aux_scalars h
  have hxc := h.xc_cont
  have hok := h.node_ok
  have hTh : ∀ t ∈ Icc B.tIn τ, ContDiff ℝ ∞ (B.Th t) := fun t ht ↦ (h.smooth_bg t ht).1
  have hOm : ∀ t ∈ Icc B.tIn τ, ContDiff ℝ ∞ (B.Om t) := fun t ht ↦ (h.smooth_bg t ht).2.1
  have hU : IsOpen (univ : Set R2) := isOpen_univ
  have f1 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMinvR p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU (reg_bgJetsR_fam_s_cyl_0_aux_fam_invR g p.M hxc hok)
      (fun t _ x _ ↦ rfl)
  have f2 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMrcOverR p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU (reg_bgJetsR_fam_s_cyl_0_aux_fam_cR g p.M hxc hok hrc)
      (fun t _ x _ ↦ rfl)
  have f3 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMinvR3 p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU (reg_bgJetsR_fam_s_cyl_0_aux_fam_invR3 g p.M hxc hok)
      (fun t _ x _ ↦ rfl)
  have f4 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU
      (reg_bgJetsR_fam_s_cyl_0_aux_fam_kappa g p.M hxc hok (fun t ↦ B.Th t) hTh
        (fun a b hab ↦ hjTh a b (by omega)))
      (fun t _ x _ ↦ rfl)
  have f5 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMgz p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU
      (reg_bgJetsR_fam_s_cyl_0_aux_fam_gz g p.M hxc hok (fun t ↦ B.Th t) hTh hjTh)
      (fun t _ x _ ↦ rfl)
  have f6 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMOmOverR p.M t x) :=
    Evolution.reg_bgScalars_fam_aux_congr hU
      (reg_bgJetsR_fam_s_cyl_0_aux_fam_omR g p.M hxc hok (fun t ↦ B.Om t) hOm hjOm)
      (fun t _ x _ ↦ rfl)
  have fU : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x 1) :=
    ((Evolution.reg_bgScalars_fam_aux_taylor h.planar).2.2.1 1).1
  have cmu : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.mu t) :=
    Evolution.smoothFam_const univ hmu
  have ckap : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.kappaC t) :=
    Evolution.smoothFam_const univ hkap
  have cgz : Evolution.SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.gz t) :=
    Evolution.smoothFam_const univ hgz
  have c1 : Evolution.SmoothFam (Icc B.tIn τ) univ (fun (_ : ℝ) (_ : R2) ↦ (1 : ℝ)) :=
    Evolution.smoothFam_const univ continuousOn_const
  refine ⟨reg_uMpres_pkg_aux_rneg hU f1, ?_, Evolution.smoothFam_sub hU f4 ckap, f4,
      reg_uMpres_pkg_aux_rneg hU f6,
    reg_uMpres_pkg_aux_rneg hU (Evolution.smoothFam_sub hU f5 cgz),
      reg_uMpres_pkg_aux_rneg hU f3, hH i,
      hOmC.neg, hgz.neg, hkap, hmu, hrc⟩
  exact Evolution.smoothFam_sub hU (reg_uMpres_pkg_aux_rneg hU (Evolution.smoothFam_mul hU fU f1))
    (Evolution.smoothFam_mul hU cmu (Evolution.smoothFam_sub hU f2 c1))

/-- Bound for a double binomial sum of products. -/
private theorem reg_bgJetsR_size_s_cyl_0_aux_dsum (p q : ℕ) (u v : ℕ → ℕ → ℝ)
    (A Bv : ℝ) (hA : 0 ≤ A)
    (hu : ∀ a b : ℕ, a ≤ p → b ≤ q → |u a b| ≤ A) (hv : ∀ a b : ℕ, |v a b| ≤ Bv) :
    |∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1), (Nat.choose p a : ℝ) * Nat.choose q b *
      u a b * v a b| ≤
      2 ^ p * 2 ^ q * A * Bv := by
  have hterm : ∀ a ∈ Finset.range (p + 1), ∀ b ∈ Finset.range (q + 1),
      |(Nat.choose p a : ℝ) * Nat.choose q b * u a b * v a b| ≤
          (Nat.choose p a : ℝ) * Nat.choose q b * (A * Bv) := by
    intro a ha b hb
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hu a b (by have := Finset.mem_range.1 ha; omega)
      (by have := Finset.mem_range.1 hb; omega)) (hv a b) (abs_nonneg _) hA) (by positivity)
  have h2p : ∑ a ∈ Finset.range (p + 1), (Nat.choose p a : ℝ) = 2 ^ p := by
    exact_mod_cast Nat.sum_range_choose p
  have h2q : ∑ b ∈ Finset.range (q + 1), (Nat.choose q b : ℝ) = 2 ^ q := by
    exact_mod_cast Nat.sum_range_choose q
  calc |∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * u a b * v a b|
      ≤ ∑ a ∈ Finset.range (p + 1), |∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * u a b * v a b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * (A * Bv) :=
        Finset.sum_le_sum fun a ha ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ hterm a ha b hb)
    _ = (∑ a ∈ Finset.range (p + 1), (Nat.choose p a : ℝ)) * (∑ b ∈ Finset.range (q + 1),
        (Nat.choose q b : ℝ)) * (A * Bv) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
    _ = 2 ^ p * 2 ^ q * A * Bv := by rw [h2p, h2q]; ring

/-- Negation does not change a `C^n` bound. -/
private theorem reg_bgJetsR_size_s_cyl_0_aux_cn_neg {S : Set R2} {n : ℕ} {f : R2 → ℝ}
    {b : ℝ} (h : Analysis.cnormOn S n f ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S n (fun x ↦ -f x) ≤ ENNReal.ofReal b := by
  have h1 := Evolution.cnormOn_const_mul_le (S := S) (-1) h
  rw [abs_neg, abs_one, one_mul] at h1
  have e : (fun x ↦ (-1 : ℝ) * f x) = fun x ↦ -f x := by funext x; ring
  rw [e] at h1; exact h1

/-- On regular data, the node values are jets at 0 of the background, and `|H| ≤ 2 (|R| + 1)`. -/
private theorem reg_bgJetsR_size_s_cyl_0_aux_data {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g} {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (t : ℝ) (ht : t ∈ Icc B.tIn τ) :
    B.xc t ∈ Metric.closedBall (0 : R2) g.R₀ ∧ g.NodeOK (B.xc t) ∧
    (7 * g.r₀ / 8 ≤ B.rc t ∧ B.rc t ≤ g.r₀ + g.R₀ ∧ 0 < B.rc t) ∧
    ContDiff ℝ ∞ (B.Th t) ∧ ContDiff ℝ ∞ (B.Om t) ∧
    (∀ a b : ℕ, a + b ≤ p.M + 1 → |Analysis.mixedPartial a b (B.Th t) 0| ≤ |R| + 1) ∧
    (∀ a b : ℕ, a + b ≤ p.M → |Analysis.mixedPartial a b (B.Om t) 0| ≤ |R| + 1) ∧
    ‖B.xcdot t‖ ≤ |R| + 1 ∧
    B.GamC t = Analysis.mixedPartial 0 0 (B.Th t) 0 ∧
    B.G t 0 = Analysis.mixedPartial 1 0 (B.Th t) 0 ∧
    B.OmC t = Analysis.mixedPartial 0 0 (B.Om t) 0 ∧
    (∀ i : Fin 2, |B.H t i| ≤ 2 * (|R| + 1)) := by
  obtain ⟨-, -, -, -, -, hball, hrad⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g 1
  have hok := h.node_ok t ht
  have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
  have hK : B.xc t ∈ Metric.closedBall (0 : R2) g.R₀ := by
    have := hball (B.xc t) hok 0 (Metric.mem_ball_self (by have := g.R₀_pos; positivity))
    rwa [add_zero] at this
  have hRp : R ≤ |R| + 1 := by linarith [le_abs_self R]
  have hrc : 7 * g.r₀ / 8 ≤ B.rc t ∧ B.rc t ≤ g.r₀ + g.R₀ ∧ 0 < B.rc t := by
    have h1 : |(B.xc t) 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le (B.xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hok
    have e : B.rc t = g.r₀ + (B.xc t) 1 := hrad _
    have := g.R₀_le
    have := g.r₀_pos
    rw [e]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_le.1 h1]
  have hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 → |Analysis.mixedPartial a b (B.Th t) 0| ≤ |R| + 1 := by
    intro a b hab
    rcases Nat.lt_or_ge (a + b) (p.M + 1) with hlt | hge
    · exact ((h.planar.jets_bd t ht a b (by omega)).1).trans hRp
    · exact (h.jTh_hi_bd t ht a b (by omega)).trans hRp
  have hjOm : ∀ a b : ℕ, a + b ≤ p.M → |Analysis.mixedPartial a b (B.Om t) 0| ≤ |R| + 1 :=
    fun a b hab ↦ ((h.planar.jets_bd t ht a b hab).2.2).trans hRp
  have hG : B.G t 0 = Analysis.mixedPartial 1 0 (B.Th t) 0 :=
    (Evolution.reg_bgScalars_fam_aux_G B.toBackground t).1
  refine ⟨hK, hok, hrc, (h.smooth_bg t ht).1, (h.smooth_bg t ht).2.1, hjTh, hjOm,
      (h.xcdot_bd t ht).trans hRp, rfl, hG, rfl,
    fun i ↦ ?_⟩
  have eH : B.H t = (Analysis.mixedPartial 1 0 (B.Om t) 0) • (e 0 : R2) +
      (Analysis.mixedPartial 0 1 (B.Om t) 0) • e 1 := rfl
  have hn : ‖B.H t‖ ≤ |Analysis.mixedPartial 1 0 (B.Om t) 0| +
      |Analysis.mixedPartial 0 1 (B.Om t) 0| := by
    rw [eH]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_eq_abs] <;> simp [e]
  have h1 := hjOm 1 0 (by omega)
  have h2 := hjOm 0 1 (by omega)
  have h3 : |B.H t i| ≤ ‖B.H t‖ := by
    have := PiLp.norm_apply_le (B.H t) i
    rwa [Real.norm_eq_abs] at this
  linarith

/-- Bounds on the jets at the node of `1 / r`, `r_c / r`, `1 / r³`, `κ_eff`, `gz` and `ω / r` from
bounds on the jets of the background. -/
private theorem reg_bgJetsR_size_s_cyl_0_aux_jets (g : RingGeom) (M : ℕ) :
    ∃ B1 B3 : ℝ, 0 ≤ B1 ∧ 0 ≤ B3 ∧ ∀ (xc : R2), g.NodeOK xc → xc ∈ Metric.closedBall (0 : R2) g.R₀ →
      ∀ (Th Om : R2 → ℝ) (Rp rc : ℝ), 0 ≤ Rp → ContDiff ℝ ∞ Th → ContDiff ℝ ∞ Om →
      (∀ a b : ℕ, a + b ≤ M + 1 → |Analysis.mixedPartial a b Th 0| ≤ Rp) →
      (∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b Om 0| ≤ Rp) →
      ∀ p q : ℕ, p + q ≤ M →
        |Analysis.mixedPartial p q (fun x ↦ (g.radN xc x)⁻¹) 0| ≤ B1 ∧
        |Analysis.mixedPartial p q (fun x ↦ rc / g.radN xc x) 0| ≤ |rc| * B1 ∧
        |Analysis.mixedPartial p q (fun x ↦ ((g.radN xc x) ^ 3)⁻¹) 0| ≤ B3 ∧
        |Analysis.mixedPartial p q (fun x ↦ 2 * Th x / (g.radN xc x) ^ 3) 0| ≤
            2 ^ M * 2 ^ M * Rp * (2 * B3) ∧
        |Analysis.mixedPartial p q (fun x ↦ 2 * pd 0 Th x / (g.radN xc x) ^ 3) 0| ≤
            2 ^ M * 2 ^ M * Rp * (2 * B3) ∧
        |Analysis.mixedPartial p q (fun x ↦ Om x / g.radN xc x) 0| ≤
            2 ^ M * 2 ^ M * Rp * (1 * B1) := by
  obtain ⟨hU1, hsm1, hK, hKc, hKU1, -, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g 1
  obtain ⟨hU3, hsm3, -, -, hKU3, -, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g 3
  obtain ⟨B1, L1, hB10, -, hb1, -⟩ :=
    reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds_unif hU1 hK hKc hKU1 hsm1 (M + 1)
  obtain ⟨B3, L3, hB30, -, hb3, -⟩ :=
    reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds_unif hU3 hK hKc hKU3 hsm3 (M + 1)
  refine ⟨B1, B3, hB10, hB30, fun xc hxc hxK Th Om Rp rc hRp hTh hOm hjTh hjOm p q hpq ↦
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_invR]; exact hb1 p q (by omega) _ hxK
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_cR, abs_mul]; exact mul_le_mul_of_nonneg_left
        (hb1 p q (by omega) _ hxK) (abs_nonneg _)
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3]; exact hb3 p q (by omega) _ hxK
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g xc hxc Th hTh]
    refine (reg_bgJetsR_size_s_cyl_0_aux_dsum p q _ _ Rp (2 * B3) hRp
        (fun a b ha hb ↦ hjTh a b (by omega)) (fun a b ↦ ?_)).trans ?_
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hb3 _ _ (by omega) _ hxK) (by norm_num)
    · have hp : (2 : ℝ) ^ p ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℝ) ^ q ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 0 ≤ Rp * (2 * B3) := by positivity
      calc (2 : ℝ) ^ p * 2 ^ q * Rp * (2 * B3) = (2 ^ p * 2 ^ q) * (Rp * (2 * B3)) := by ring
        _ ≤ (2 ^ M * 2 ^ M) * (Rp * (2 * B3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) this
        _ = _ := by ring
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_gz g xc hxc Th hTh]
    refine (reg_bgJetsR_size_s_cyl_0_aux_dsum p q _ _ Rp (2 * B3) hRp (fun a b ha hb ↦
        hjTh (a + 1) b (by omega)) (fun a b ↦ ?_)).trans ?_
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hb3 _ _ (by omega) _ hxK) (by norm_num)
    · have hp : (2 : ℝ) ^ p ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℝ) ^ q ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 0 ≤ Rp * (2 * B3) := by positivity
      calc (2 : ℝ) ^ p * 2 ^ q * Rp * (2 * B3) = (2 ^ p * 2 ^ q) * (Rp * (2 * B3)) := by ring
        _ ≤ (2 ^ M * 2 ^ M) * (Rp * (2 * B3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) this
        _ = _ := by ring
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_omR g xc hxc Om hOm]
    refine (reg_bgJetsR_size_s_cyl_0_aux_dsum p q _ _ Rp (1 * B1) hRp
        (fun a b ha hb ↦ hjOm a b (by omega)) (fun a b ↦ ?_)).trans ?_
    · rw [abs_mul, abs_one]
      exact mul_le_mul_of_nonneg_left (hb1 _ _ (by omega) _ hxK) (by norm_num)
    · have hp : (2 : ℝ) ^ p ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℝ) ^ q ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 0 ≤ Rp * (1 * B1) := by positivity
      calc (2 : ℝ) ^ p * 2 ^ q * Rp * (1 * B1) = (2 ^ p * 2 ^ q) * (Rp * (1 * B1)) := by ring
        _ ≤ (2 ^ M * 2 ^ M) * (Rp * (1 * B1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) this
        _ = _ := by ring

/-- On regular data, the Taylor polynomials and node scalars of the ring background have `C^n` norms
on the disc of radius `r₀` bounded by one constant. -/
private theorem reg_bgJetsR_size_s_cyl_0_aux_PM (g : RingGeom) (p : Layer.LayerParams)
    (R r₀ : ℝ) (n : ℕ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {Pr : Layer.Profiles} {κc : ℝ} {B : BgR g} {D : Evolution.KinData p.M} {τ γ c : ℝ},
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMinvR p.M t) ≤ ENNReal.ofReal C0 ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMrcOverR p.M t) ≤ ENNReal.ofReal C0 ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMinvR3 p.M t) ≤ ENNReal.ofReal C0 ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMkappa p.M t) ≤ ENNReal.ofReal C0 ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMgz p.M t) ≤ ENNReal.ofReal C0 ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (B.PMOmOverR p.M t) ≤ ENNReal.ofReal C0 ∧
        (ContDiffOn ℝ ∞ (fun x ↦ B.PMU p.M t x 1) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMU p.M t x 1) ≤ ENNReal.ofReal C0) ∧
        |B.mu t| ≤ C0 ∧ |B.kappaC t| ≤ C0 ∧ |B.gz t| ≤ C0 ∧ |B.OmC t / B.rc t| ≤ C0 ∧
            (∀ i : Fin 2, |B.H t i| ≤ C0) ∧
        7 * g.r₀ / 8 ≤ B.rc t := by
  obtain ⟨B1, B3, hB10, hB30, hJ⟩ := reg_bgJetsR_size_s_cyl_0_aux_jets g p.M
  obtain ⟨Ct, hCt0, hCt⟩ := Evolution.cnormOn_taylorTrunc_le p.M n r₀
  obtain ⟨CT, hCT0, hCT⟩ := Evolution.reg_bgScalars_size_aux_taylor p R r₀ n
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  set Rp : ℝ := |R| + 1 with hRp
  set rlo : ℝ := 7 * g.r₀ / 8 with hrlo
  set rhi : ℝ := g.r₀ + g.R₀ with hrhi
  have hRp0 : 0 ≤ Rp := by positivity
  have hrlo0 : 0 < rlo := by positivity
  have hrhi0 : 0 ≤ rhi := by positivity
  set C0 : ℝ := Ct * B1 + Ct * (rhi * B1) + Ct * B3 + Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3)) +
    Ct * (2 ^ p.M * 2 ^ p.M * Rp * (1 * B1)) + CT * |R| + Rp / rlo + 2 * Rp / rlo ^ 3 +
      2 * Rp with hC0
  have hall : ∀ x ∈ [Ct * B1, Ct * (rhi * B1), Ct * B3, Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3)),
      Ct * (2 ^ p.M * 2 ^ p.M * Rp * (1 * B1)), CT * |R|, Rp / rlo, 2 * Rp / rlo ^ 3, 2 * Rp], 0 ≤
        x ∧ x ≤ C0 := by
    have h1 : 0 ≤ Ct * B1 := by positivity
    have h2 : 0 ≤ Ct * (rhi * B1) := by positivity
    have h3 : 0 ≤ Ct * B3 := by positivity
    have h4 : 0 ≤ Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3)) := by positivity
    have h5 : 0 ≤ Ct * (2 ^ p.M * 2 ^ p.M * Rp * (1 * B1)) := by positivity
    have h6 : 0 ≤ CT * |R| := by positivity
    have h7 : 0 ≤ Rp / rlo := by positivity
    have h8 : 0 ≤ 2 * Rp / rlo ^ 3 := by positivity
    have h9 : 0 ≤ 2 * Rp := by positivity
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by assumption, by rw [hC0]; linarith⟩
  have hC00 : 0 ≤ C0 := (hall (Ct * B1) (by simp)).1.trans (hall (Ct * B1) (by simp)).2
  refine ⟨C0, hC00, fun {Pr κc B D τ γ c} h t ht ↦ ?_⟩
  obtain ⟨hxK, hok, ⟨hrc7, hrchi, hrcpos⟩, hTh, hOm, hjTh, hjOm, hxd, hGam, hG, hOmC, hH⟩ :=
    reg_bgJetsR_size_s_cyl_0_aux_data h t ht
  have hJt := hJ (B.xc t) hok hxK (B.Th t) (B.Om t) Rp (B.rc t) hRp0 hTh hOm hjTh hjOm
  have hrcabs : |B.rc t| ≤ rhi := by rw [abs_of_pos hrcpos]; exact hrchi
  have up : ∀ {y : ℝ}, y ∈ [Ct * B1, Ct * (rhi * B1), Ct * B3,
      Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3)),
      Ct * (2 ^ p.M * 2 ^ p.M * Rp * (1 * B1)), CT * |R|, Rp / rlo, 2 * Rp / rlo ^ 3, 2 * Rp] →
      ∀ {v : ℝ≥0∞}, v ≤ ENNReal.ofReal y → v ≤ ENNReal.ofReal C0 :=
    fun {y} hy {v} hv ↦ hv.trans (ENNReal.ofReal_le_ofReal (hall y hy).2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc7⟩
  · exact up (by simp) (hCt (fun x ↦ (B.rad t x)⁻¹) B1 hB10 fun p' q' hpq ↦ (hJt p' q' hpq).1)
  · refine up (y := Ct * (rhi * B1)) (by simp)
        (hCt (fun x ↦ B.rc t / B.rad t x) (rhi * B1) (by positivity) fun p' q' hpq ↦ ?_)
    exact ((hJt p' q' hpq).2.1).trans (mul_le_mul_of_nonneg_right hrcabs hB10)
  · exact up (by simp) (hCt (fun x ↦ ((B.rad t x) ^ 3)⁻¹) B3 hB30 fun p' q' hpq ↦
        (hJt p' q' hpq).2.2.1)
  · exact up (y := Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3))) (by simp)
      (hCt (B.kappaEffN t) _ (by positivity) fun p' q' hpq ↦ (hJt p' q' hpq).2.2.2.1)
  · exact up (y := Ct * (2 ^ p.M * 2 ^ p.M * Rp * (2 * B3))) (by simp)
      (hCt (B.gzField t) _ (by positivity) fun p' q' hpq ↦ (hJt p' q' hpq).2.2.2.2.1)
  · exact up (y := Ct * (2 ^ p.M * 2 ^ p.M * Rp * (1 * B1))) (by simp)
      (hCt (fun x ↦ B.Om t x / B.rad t x) _ (by positivity) fun p' q' hpq ↦
        (hJt p' q' hpq).2.2.2.2.2)
  · obtain ⟨hs, hb⟩ := ((hCT h.planar t ht).2.2.1 1).1
    exact ⟨hs, up (by simp) ((Evolution.cnormOn_mono_order (Nat.le_succ n) _).trans hb)⟩
  · refine ((hall (Rp / rlo) (by simp)).2).trans' ?_
    change |(B.xcdot t) 1 / B.rc t| ≤ Rp / rlo
    rw [abs_div, abs_of_pos hrcpos]
    have h1 : |(B.xcdot t) 1| ≤ Rp := by
      have := PiLp.norm_apply_le (B.xcdot t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hxd
    exact div_le_div₀ hRp0 h1 hrlo0 hrc7
  · refine ((hall (2 * Rp / rlo ^ 3) (by simp)).2).trans' ?_
    change |2 * B.GamC t / B.rc t ^ 3| ≤ 2 * Rp / rlo ^ 3
    rw [hGam, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hrcpos 3)]
    exact div_le_div₀ (by positivity) (by linarith [hjTh 0 0 (by omega)]) (pow_pos hrlo0 3)
      (pow_le_pow_left₀ hrlo0.le hrc7 3)
  · refine ((hall (2 * Rp / rlo ^ 3) (by simp)).2).trans' ?_
    change |2 * B.G t 0 / B.rc t ^ 3| ≤ 2 * Rp / rlo ^ 3
    rw [hG, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hrcpos 3)]
    have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
    exact div_le_div₀ (by positivity) (by linarith [hjTh 1 0 (by omega)]) (pow_pos hrlo0 3)
      (pow_le_pow_left₀ hrlo0.le hrc7 3)
  · refine ((hall (Rp / rlo) (by simp)).2).trans' ?_
    rw [hOmC, abs_div, abs_of_pos hrcpos]
    exact div_le_div₀ hRp0 (hjOm 0 0 (by omega)) hrlo0 hrc7
  · exact fun i ↦ (hH i).trans (hall (2 * Rp) (by simp)).2

/-- Size bound: on regular data all ring background coefficients of the vorticity force have `C^n`
norms on the disc of radius `r₀` at most `C`. -/
theorem reg_bgJetsR_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ (i : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B.PMinvR p.M t x) ≤ ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n
          (fun x ↦ -(B.PMU p.M t x 1 * B.PMinvR p.M t x) - B.mu t * (B.PMrcOverR p.M t x - 1)) ≤
            ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMkappa p.M t x - B.kappaC t) ≤
          ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMkappa p.M t x) ≤ ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B.PMOmOverR p.M t x) ≤ ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -(B.PMgz p.M t x - B.gz t)) ≤
          ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B.PMinvR3 p.M t x) ≤ ENNReal.ofReal C ∧
        |B.H t i| ≤ C ∧ |B.OmC t / B.rc t| ≤ C ∧ |B.gz t| ≤ C ∧ |B.kappaC t| ≤ C ∧ |B.mu t| ≤ C ∧
        7 * g.r₀ / 8 ≤ B.rc t := by
  obtain ⟨C0, hC00, hPM⟩ := reg_bgJetsR_size_s_cyl_0_aux_PM g p R r₀ n
  set C : ℝ := 2 ^ n * C0 * C0 + C0 * (C0 + 1) + C0 with hC
  have hnn1 : 0 ≤ 2 ^ n * C0 * C0 := by positivity
  have hnn2 : C0 ≤ C0 * (C0 + 1) := by nlinarith
  have hC0C : C0 ≤ C := by rw [hC]; linarith
  have hC0C' : C0 + C0 ≤ C := by rw [hC]; linarith
  refine ⟨C, hC00.trans hC0C, fun B D τ hT h i t ht ↦ ?_⟩
  obtain ⟨P1, P2, P3, Pk, Pg, Po, ⟨sU, PU⟩, hmu, hkap, hgz, hOmC, hH, hrc7⟩ := hPM h t ht
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  have sm : ∀ (f : R2 → ℝ), ContDiffOn ℝ ∞ (Analysis.taylorTrunc p.M f) (ball (0 : R2) r₀) :=
    fun f ↦ (brace_split_aux_taylor p.M f).contDiffOn
  have mono : ∀ {v : ℝ≥0∞} {y : ℝ}, v ≤ ENNReal.ofReal y → y ≤ C → v ≤ ENNReal.ofReal C :=
    fun hv hy ↦ hv.trans (ENNReal.ofReal_le_ofReal hy)
  refine ⟨?_, ?_, ?_, mono Pk hC0C, ?_, ?_, ?_, (hH i).trans hC0C, hOmC.trans hC0C, hgz.trans hC0C,
      hkap.trans hC0C,
    hmu.trans hC0C, hrc7⟩
  · exact mono (reg_bgJetsR_size_s_cyl_0_aux_cn_neg P1) hC0C
  · have hA : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        -(B.PMU p.M t x 1 * B.PMinvR p.M t x)) ≤
        ENNReal.ofReal (2 ^ n * C0 * C0) :=
      reg_bgJetsR_size_s_cyl_0_aux_cn_neg
        (Evolution.cnormOn_mul_le hS sU (sm _) hC00 hC00 PU P1)
    have hBm : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.mu t * (B.PMrcOverR p.M t x - 1)) ≤
        ENNReal.ofReal (C0 * (C0 + 1)) := by
      have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMrcOverR p.M t x - 1) ≤
          ENNReal.ofReal (C0 + |(1 : ℝ)|) :=
        Evolution.cnormOn_sub_le hS (sm _) contDiffOn_const hC00 (abs_nonneg _) P2
          (Evolution.cnormOn_const_le _ n (1 : ℝ))
      rw [abs_one] at h1
      have h2 := Evolution.cnormOn_const_mul_le (S := ball (0 : R2) r₀) (B.mu t) h1
      exact h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmu (by positivity)))
    have h := Evolution.cnormOn_sub_le hS (((sU.mul (sm _)).neg))
        (contDiffOn_const.mul ((sm _).sub contDiffOn_const))
      (by positivity) (by positivity) hA hBm
    exact mono h (by rw [hC]; linarith)
  · exact mono (Evolution.cnormOn_sub_le hS (sm _) contDiffOn_const hC00 hC00 Pk
      ((Evolution.cnormOn_const_le _ n (B.kappaC t)).trans (ENNReal.ofReal_le_ofReal hkap))) hC0C'
  · exact mono (reg_bgJetsR_size_s_cyl_0_aux_cn_neg Po) hC0C
  · exact mono (reg_bgJetsR_size_s_cyl_0_aux_cn_neg
        (Evolution.cnormOn_sub_le hS (sm _) contDiffOn_const hC00 hC00 Pg
      ((Evolution.cnormOn_const_le _ n (B.gz t)).trans (ENNReal.ofReal_le_ofReal hgz)))) hC0C'
  · exact mono (reg_bgJetsR_size_s_cyl_0_aux_cn_neg P3) hC0C

/-- Splitting the difference of two double binomial sums of products. -/
private theorem reg_bgJetsR_lip_s_cyl_0_aux_dsum_split (p q : ℕ) (u₁ u₂ v₁ v₂ : ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
      (Nat.choose p a : ℝ) * Nat.choose q b * u₁ a b * v₁ a b) -
    (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
      (Nat.choose p a : ℝ) * Nat.choose q b * u₂ a b * v₂ a b) =
    (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * (u₁ a b - u₂ a b) * v₁ a b) +
    (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * u₂ a b * (v₁ a b - v₂ a b)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `|1/r₁ - 1/r₂| ≤ |r₁ - r₂| / rlo²` for `r₁, r₂ ≥ rlo > 0`. -/
private theorem reg_bgJetsR_lip_s_cyl_0_aux_inv_diff {r₁ r₂ rlo : ℝ} (h0 : 0 < rlo) (h1 : rlo ≤ r₁)
    (h2 : rlo ≤ r₂) :
    |r₁⁻¹ - r₂⁻¹| ≤ |r₁ - r₂| / rlo ^ 2 := by
  have hr1 : 0 < r₁ := by linarith
  have hr2 : 0 < r₂ := by linarith
  have e : r₁⁻¹ - r₂⁻¹ = (r₂ - r₁) / (r₁ * r₂) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hr1 hr2), abs_sub_comm]
  exact div_le_div₀ (abs_nonneg _) le_rfl (by positivity)
      (by rw [sq]; exact mul_le_mul h1 h2 h0.le hr1.le)

/-- `|1/r₁³ - 1/r₂³| ≤ (3 rhi² / rlo⁶) |r₁ - r₂|` for `r₁, r₂ ∈ [rlo, rhi]`. -/
private theorem reg_bgJetsR_lip_s_cyl_0_aux_inv3_diff {r₁ r₂ rlo rhi : ℝ} (h0 : 0 < rlo)
    (h1 : rlo ≤ r₁)
    (h2 : rlo ≤ r₂) (h1' : r₁ ≤ rhi) (h2' : r₂ ≤ rhi) :
    |(r₁ ^ 3)⁻¹ - (r₂ ^ 3)⁻¹| ≤ (3 * rhi ^ 2 / rlo ^ 6) * |r₁ - r₂| := by
  have hr1 : 0 < r₁ := by linarith
  have hr2 : 0 < r₂ := by linarith
  have hrhi : 0 ≤ rhi := by linarith
  have e : (r₁ ^ 3)⁻¹ - (r₂ ^ 3)⁻¹ = ((r₂ - r₁) * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2)) /
      (r₁ ^ 3 * r₂ ^ 3) := by
    cas
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos hr1 3) (pow_pos hr2 3)), abs_sub_comm,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2)]
  have hnum : r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2 ≤ 3 * rhi ^ 2 := by
    nlinarith [mul_le_mul h1' h2' hr2.le hrhi, pow_le_pow_left₀ hr1.le h1' 2,
        pow_le_pow_left₀ hr2.le h2' 2]
  have hden : rlo ^ 6 ≤ r₁ ^ 3 * r₂ ^ 3 := by
    have := mul_le_mul (pow_le_pow_left₀ h0.le h1 3) (pow_le_pow_left₀ h0.le h2 3) (by positivity)
        (by positivity)
    calc rlo ^ 6 = rlo ^ 3 * rlo ^ 3 := by ring
      _ ≤ _ := this
  calc |r₁ - r₂| * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2) / (r₁ ^ 3 * r₂ ^ 3)
      ≤ |r₁ - r₂| * (3 * rhi ^ 2) / rlo ^ 6 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
          (by positivity) hden
    _ = (3 * rhi ^ 2 / rlo ^ 6) * |r₁ - r₂| := by ring

/-- `|a₁ b₁ - a₂ b₂| ≤ |a₁ - a₂| |b₁| + |a₂| |b₁ - b₂|`. -/
private theorem reg_bgJetsR_lip_s_cyl_0_aux_prod_diff (a₁ a₂ b₁ b₂ : ℝ) : |a₁ * b₁ - a₂ * b₂| ≤
    |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
  have e : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])

/-- Lipschitz bounds on the jets at the node of the ring coefficients from `δ`-close background jets
and nodes. -/
private theorem reg_bgJetsR_lip_s_cyl_0_aux_jets_diff (g : RingGeom) (M : ℕ) :
    ∃ B1 B3 L1 L3 : ℝ, 0 ≤ B1 ∧ 0 ≤ B3 ∧ 0 ≤ L1 ∧ 0 ≤ L3 ∧
      ∀ (xc₁ xc₂ : R2), g.NodeOK xc₁ → g.NodeOK xc₂ → xc₁ ∈ Metric.closedBall (0 : R2) g.R₀ →
      xc₂ ∈ Metric.closedBall (0 : R2) g.R₀ →
      ∀ (Th₁ Th₂ Om₁ Om₂ : R2 → ℝ) (Rp rc₁ rc₂ δ : ℝ), 0 ≤ Rp → 0 ≤ δ →
      ContDiff ℝ ∞ Th₁ → ContDiff ℝ ∞ Th₂ → ContDiff ℝ ∞ Om₁ → ContDiff ℝ ∞ Om₂ →
      (∀ a b : ℕ, a + b ≤ M + 1 → |Analysis.mixedPartial a b Th₁ 0| ≤ Rp ∧
        |Analysis.mixedPartial a b Th₂ 0| ≤ Rp ∧
        |Analysis.mixedPartial a b Th₁ 0 - Analysis.mixedPartial a b Th₂ 0| ≤ δ) →
      (∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b Om₁ 0| ≤ Rp ∧
            |Analysis.mixedPartial a b Om₂ 0| ≤ Rp ∧
        |Analysis.mixedPartial a b Om₁ 0 - Analysis.mixedPartial a b Om₂ 0| ≤ δ) →
      ‖xc₁ - xc₂‖ ≤ δ → |rc₁ - rc₂| ≤ δ →
      ∀ p q : ℕ, p + q ≤ M →
        |Analysis.mixedPartial p q (fun x ↦ (g.radN xc₁ x)⁻¹) 0 -
            Analysis.mixedPartial p q (fun x ↦ (g.radN xc₂ x)⁻¹) 0| ≤ L1 * δ ∧
        |Analysis.mixedPartial p q (fun x ↦ rc₁ / g.radN xc₁ x) 0 -
            Analysis.mixedPartial p q (fun x ↦ rc₂ / g.radN xc₂ x) 0| ≤
          (B1 + |rc₂| * L1) * δ ∧
        |Analysis.mixedPartial p q (fun x ↦ ((g.radN xc₁ x) ^ 3)⁻¹) 0 -
            Analysis.mixedPartial p q (fun x ↦
            ((g.radN xc₂ x) ^ 3)⁻¹) 0| ≤ L3 * δ ∧
        |Analysis.mixedPartial p q (fun x ↦ 2 * Th₁ x / (g.radN xc₁ x) ^ 3) 0 -
          Analysis.mixedPartial p q (fun x ↦ 2 * Th₂ x / (g.radN xc₂ x) ^ 3) 0| ≤
            2 ^ M * 2 ^ M * (2 * B3 + Rp * (2 * L3)) * δ ∧
        |Analysis.mixedPartial p q (fun x ↦ 2 * pd 0 Th₁ x / (g.radN xc₁ x) ^ 3) 0 -
          Analysis.mixedPartial p q (fun x ↦ 2 * pd 0 Th₂ x / (g.radN xc₂ x) ^ 3) 0| ≤
            2 ^ M * 2 ^ M * (2 * B3 + Rp * (2 * L3)) * δ ∧
        |Analysis.mixedPartial p q (fun x ↦ Om₁ x / g.radN xc₁ x) 0 -
            Analysis.mixedPartial p q (fun x ↦
            Om₂ x / g.radN xc₂ x) 0| ≤
          2 ^ M * 2 ^ M * (1 * B1 + Rp * (1 * L1)) * δ := by
  obtain ⟨hU1, hsm1, hK, hKc, hKU1, -, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g 1
  obtain ⟨hU3, hsm3, -, -, hKU3, -, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g 3
  obtain ⟨B1, L1, hB10, hL10, hb1, hl1⟩ :=
    reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds_unif hU1 hK hKc hKU1 hsm1 (M + 1)
  obtain ⟨B3, L3, hB30, hL30, hb3, hl3⟩ :=
    reg_bgJetsR_fam_s_cyl_0_aux_jet_bounds_unif hU3 hK hKc hKU3 hsm3 (M + 1)
  refine ⟨B1, B3, L1, L3, hB10, hB30, hL10, hL30, ?_⟩
  intro xc₁ xc₂ hok₁ hok₂ hK₁ hK₂ Th₁ Th₂ Om₁ Om₂ Rp rc₁ rc₂ δ hRp hδ hTh₁ hTh₂ hOm₁ hOm₂ hjTh hjOm
      hxc hrc p q hpq
  have d1 : ∀ p' q' : ℕ, p' + q' ≤ M + 1 →
      |Analysis.mixedPartial p' q' (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc₁ -
          Analysis.mixedPartial p' q' (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc₂| ≤ L1 * δ :=
    fun p' q' h ↦ (hl1 p' q' h _ hK₁ _ hK₂).trans (mul_le_mul_of_nonneg_left hxc hL10)
  have d3 : ∀ p' q' : ℕ, p' + q' ≤ M + 1 →
      |Analysis.mixedPartial p' q' (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc₁ -
          Analysis.mixedPartial p' q' (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) xc₂| ≤ L3 * δ :=
    fun p' q' h ↦ (hl3 p' q' h _ hK₁ _ hK₂).trans (mul_le_mul_of_nonneg_left hxc hL30)
  have hpM : (2 : ℝ) ^ p * 2 ^ q ≤ 2 ^ M * 2 ^ M :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have comp : ∀ (u₁ u₂ v₁ v₂ : ℕ → ℕ → ℝ) (A Bv dA dB : ℝ), 0 ≤ A → 0 ≤ Bv → 0 ≤ dA → 0 ≤ dB →
      (∀ a b : ℕ, a ≤ p → b ≤ q → |u₂ a b| ≤ A ∧ |u₁ a b - u₂ a b| ≤ dA) →
      (∀ a b : ℕ, |v₁ a b| ≤ Bv ∧ |v₁ a b - v₂ a b| ≤ dB) →
      |(∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (Nat.choose p a : ℝ) * Nat.choose q b * u₁ a b * v₁ a b) -
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (Nat.choose p a : ℝ) * Nat.choose q b * u₂ a b * v₂ a b)| ≤
        2 ^ M * 2 ^ M * (dA * Bv + A * dB) := by
    intro u₁ u₂ v₁ v₂ A Bv dA dB hA hBv hdA hdB hu hv
    rw [reg_bgJetsR_lip_s_cyl_0_aux_dsum_split]
    refine (abs_add_le _ _).trans ?_
    have h1 := reg_bgJetsR_size_s_cyl_0_aux_dsum p q (fun a b ↦ u₁ a b - u₂ a b) v₁ dA Bv hdA
        (fun a b ha hb ↦ (hu a b ha hb).2) (fun a b ↦ (hv a b).1)
    have h2 := reg_bgJetsR_size_s_cyl_0_aux_dsum p q u₂ (fun a b ↦ v₁ a b - v₂ a b) A dB hA
        (fun a b ha hb ↦ (hu a b ha hb).1) (fun a b ↦ (hv a b).2)
    have h3 : 0 ≤ dA * Bv + A * dB := by positivity
    calc _ ≤ 2 ^ p * 2 ^ q * dA * Bv + 2 ^ p * 2 ^ q * A * dB := add_le_add h1 h2
      _ = (2 ^ p * 2 ^ q) * (dA * Bv + A * dB) := by ring
      _ ≤ (2 ^ M * 2 ^ M) * (dA * Bv + A * dB) := mul_le_mul_of_nonneg_right hpM h3
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_invR, reg_bgJetsR_fam_s_cyl_0_aux_jet_invR];
        exact d1 p q (by omega)
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_cR, reg_bgJetsR_fam_s_cyl_0_aux_jet_cR]
    refine (reg_bgJetsR_lip_s_cyl_0_aux_prod_diff _ _ _ _).trans ?_
    have e1 := hb1 p q (by omega) _ hK₁
    have e2 := d1 p q (by omega)
    calc |rc₁ - rc₂| * |Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc₁| +
        |rc₂| * |Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc₁ -
            Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) xc₂|
        ≤ δ * B1 + |rc₂| * (L1 * δ) :=
          add_le_add (mul_le_mul hrc e1 (abs_nonneg _) hδ)
              (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
      _ = (B1 + |rc₂| * L1) * δ := by ring
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3, reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3];
        exact d3 p q (by omega)
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g xc₁ hok₁ Th₁ hTh₁,
        reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g xc₂ hok₂ Th₂ hTh₂]
    refine (comp _ _ _ _ Rp (2 * B3) δ (2 * (L3 * δ)) hRp (by positivity) hδ (by positivity)
      (fun a b ha hb ↦ ⟨(hjTh a b (by omega)).2.1, (hjTh a b (by omega)).2.2⟩)
        (fun a b ↦ ⟨?_, ?_⟩)).trans (le_of_eq (by ring))
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hb3 _ _ (by omega) _ hK₁) (by norm_num)
    · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (d3 _ _ (by omega)) (by norm_num)
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_gz g xc₁ hok₁ Th₁ hTh₁,
        reg_bgJetsR_fam_s_cyl_0_aux_jet_gz g xc₂ hok₂ Th₂ hTh₂]
    refine (comp (fun a b ↦ Analysis.mixedPartial (a + 1) b Th₁ 0) (fun a b ↦
        Analysis.mixedPartial (a + 1) b Th₂ 0) _ _ Rp (2 * B3) δ (2 * (L3 * δ))
      hRp (by positivity) hδ (by positivity)
      (fun a b ha hb ↦ ⟨(hjTh (a + 1) b (by omega)).2.1, (hjTh (a + 1) b (by omega)).2.2⟩)
        (fun a b ↦ ⟨?_, ?_⟩)).trans (le_of_eq (by ring))
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hb3 _ _ (by omega) _ hK₁) (by norm_num)
    · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (d3 _ _ (by omega)) (by norm_num)
  · rw [reg_bgJetsR_fam_s_cyl_0_aux_jet_omR g xc₁ hok₁ Om₁ hOm₁,
        reg_bgJetsR_fam_s_cyl_0_aux_jet_omR g xc₂ hok₂ Om₂ hOm₂]
    refine (comp _ _ _ _ Rp (1 * B1) δ (1 * (L1 * δ)) hRp (by positivity) hδ (by positivity)
      (fun a b ha hb ↦ ⟨(hjOm a b (by omega)).2.1, (hjOm a b (by omega)).2.2⟩)
        (fun a b ↦ ⟨?_, ?_⟩)).trans (le_of_eq (by ring))
    · rw [abs_mul, abs_one]
      exact mul_le_mul_of_nonneg_left (hb1 _ _ (by omega) _ hK₁) (by norm_num)
    · rw [← mul_sub, abs_mul, abs_one]
      exact mul_le_mul_of_nonneg_left (d1 _ _ (by omega)) (by norm_num)

set_option maxHeartbeats 800000 in
-- 247771 heartbeats: 37 `positivity`, 16 `simp`, 11 `omega`; 261-line proof, 27-line statement

/-- Lipschitz bound: for `δ`-close regular ring data, all ring background coefficients of the
vorticity force differ in `C^n` on the disc of radius `r₀` by at most `C δ`. -/
theorem reg_bgJetsR_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn →
      B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ (i : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMinvR p.M t x - B₂.PMinvR p.M t x) ≤
          ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          (-(B₁.PMU p.M t x 1 * B₁.PMinvR p.M t x) - B₁.mu t * (B₁.PMrcOverR p.M t x - 1)) -
          (-(B₂.PMU p.M t x 1 * B₂.PMinvR p.M t x) - B₂.mu t * (B₂.PMrcOverR p.M t x - 1))) ≤
            ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          (B₁.PMkappa p.M t x - B₁.kappaC t) - (B₂.PMkappa p.M t x - B₂.kappaC t)) ≤
            ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMkappa p.M t x - B₂.PMkappa p.M t x) ≤
          ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          B₁.PMOmOverR p.M t x - B₂.PMOmOverR p.M t x) ≤
          ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          (B₁.PMgz p.M t x - B₁.gz t) - (B₂.PMgz p.M t x - B₂.gz t)) ≤ ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMinvR3 p.M t x - B₂.PMinvR3 p.M t x) ≤
          ENNReal.ofReal (C * δ) ∧
        |B₁.H t i - B₂.H t i| ≤ C * δ ∧ |B₁.OmC t / B₁.rc t - B₂.OmC t / B₂.rc t| ≤ C * δ ∧
            |B₁.gz t - B₂.gz t| ≤ C * δ ∧
        |B₁.kappaC t - B₂.kappaC t| ≤ C * δ ∧ |B₁.mu t - B₂.mu t| ≤ C * δ := by
  obtain ⟨C0, hC00, hPM⟩ := reg_bgJetsR_size_s_cyl_0_aux_PM g p R r₀ n
  obtain ⟨B1, B3, L1, L3, hB10, hB30, hL10, hL30, hJD⟩ :=
    reg_bgJetsR_lip_s_cyl_0_aux_jets_diff g p.M
  obtain ⟨Cs, hCs0, hCs⟩ := Evolution.cnormOn_taylorTrunc_sub_le p.M n r₀
  obtain ⟨CS, hCS0, hCS⟩ := Evolution.reg_bgScalars_lip_aux_taylor p r₀ n
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  set Rp : ℝ := |R| + 1 with hRp
  set rlo : ℝ := 7 * g.r₀ / 8 with hrlo
  set rhi : ℝ := g.r₀ + g.R₀ with hrhi
  have hRp0 : 0 ≤ Rp := by positivity
  have hrlo0 : 0 < rlo := by positivity
  have hrhi0 : 0 ≤ rhi := by positivity
  set d2 : ℝ := B1 + rhi * L1 with hd2
  set dk : ℝ := 2 ^ p.M * 2 ^ p.M * (2 * B3 + Rp * (2 * L3)) with hdk
  set dO : ℝ := 2 ^ p.M * 2 ^ p.M * (1 * B1 + Rp * (1 * L1)) with hdO
  set smu : ℝ := 1 / rlo + Rp / rlo ^ 2 with hsmu
  set skap : ℝ := 2 * (1 / rlo ^ 3 + Rp * (3 * rhi ^ 2 / rlo ^ 6)) with hskap
  have hd20 : 0 ≤ d2 := by positivity
  have hdk0 : 0 ≤ dk := by positivity
  have hdO0 : 0 ≤ dO := by positivity
  have hsmu0 : 0 ≤ smu := by positivity
  have hskap0 : 0 ≤ skap := by positivity
  set c2 : ℝ := 2 ^ n * CS * C0 + 2 ^ n * C0 * (Cs * L1) + smu * (C0 + 1) + C0 * (Cs * d2) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  set C : ℝ := Cs * L1 + c2 + (Cs * dk + skap) + Cs * dk + Cs * dO + (Cs * dk + skap) + Cs * L3 +
      2 + smu + skap + skap + smu
    with hC
  have hnn : 0 ≤ Cs * L1 ∧ 0 ≤ Cs * dk ∧ 0 ≤ Cs * dO ∧ 0 ≤ Cs * L3 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hCnn : 0 ≤ C := by rw [hC]; linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2]
  refine ⟨C, hCnn, fun B₁ B₂ D₁ D₂ τ hT htIn hAf h₁ h₂ δ hδ hcl i t ht ↦ ?_⟩
  have ht₂ : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨hxK₁, hok₁, ⟨hrc7₁, hrchi₁, hrcpos₁⟩, hTh₁, hOm₁, hjTh₁, hjOm₁, hxd₁,
      hGam₁, hG₁, hOmC₁, -⟩ := reg_bgJetsR_size_s_cyl_0_aux_data h₁ t ht
  obtain ⟨hxK₂, hok₂, ⟨hrc7₂, hrchi₂, hrcpos₂⟩, hTh₂, hOm₂, hjTh₂, hjOm₂, hxd₂,
      hGam₂, hG₂, hOmC₂, -⟩ := reg_bgJetsR_size_s_cyl_0_aux_data h₂ t ht₂
  obtain ⟨P1, P2, P3, Pk, Pg, Po, ⟨sU₁, PU₁⟩, hmu₁, hkap₁, hgz₁, hOc₁, -, -⟩ := hPM h₁ t ht
  obtain ⟨-, -, -, -, -, -, ⟨sU₂, PU₂⟩, hmu₂, -, -, -, -, -⟩ := hPM h₂ t ht₂
  have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
  have hxc : ‖B₁.xc t - B₂.xc t‖ ≤ δ := hcl.xc t ht
  have hrad := (reg_bgJetsR_fam_s_cyl_0_aux_half g 1).2.2.2.2.2.2
  have hrc : |B₁.rc t - B₂.rc t| ≤ δ := by
    have e : B₁.rc t - B₂.rc t = (B₁.xc t - B₂.xc t) 1 := by
      rw [show B₁.rc t = g.r₀ + (B₁.xc t) 1 from hrad _, show B₂.rc t =
          g.r₀ + (B₂.xc t) 1 from hrad _]
      simp only [PiLp.sub_apply]; ring
    rw [e]
    have := PiLp.norm_apply_le (B₁.xc t - B₂.xc t) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hxc
  have hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 → |Analysis.mixedPartial a b (B₁.Th t) 0| ≤ Rp ∧
      |Analysis.mixedPartial a b (B₂.Th t) 0| ≤ Rp ∧
      |Analysis.mixedPartial a b (B₁.Th t) 0 - Analysis.mixedPartial a b (B₂.Th t) 0| ≤ δ := by
    intro a b hab
    refine ⟨hjTh₁ a b hab, hjTh₂ a b hab, ?_⟩
    rcases Nat.lt_or_ge (a + b) (p.M + 1) with hlt | hge
    · exact hcl.planar.jTh t ht a b (by omega)
    · exact hcl.jTh_hi t ht a b (by omega)
  have hjOm : ∀ a b : ℕ, a + b ≤ p.M → |Analysis.mixedPartial a b (B₁.Om t) 0| ≤ Rp ∧
      |Analysis.mixedPartial a b (B₂.Om t) 0| ≤ Rp ∧
      |Analysis.mixedPartial a b (B₁.Om t) 0 - Analysis.mixedPartial a b (B₂.Om t) 0| ≤ δ :=
    fun a b hab ↦ ⟨hjOm₁ a b hab, hjOm₂ a b hab, hcl.planar.jOm t ht a b hab⟩
  have hJt := hJD (B₁.xc t) (B₂.xc t) hok₁ hok₂ hxK₁ hxK₂ (B₁.Th t) (B₂.Th t) (B₁.Om t) (B₂.Om t) Rp
      (B₁.rc t) (B₂.rc t) δ
    hRp0 hδ hTh₁ hTh₂ hOm₁ hOm₂ hjTh hjOm hxc hrc
  have hrc₂abs : |B₂.rc t| ≤ rhi := by rw [abs_of_pos hrcpos₂]; exact hrchi₂
  have sm : ∀ (f : R2 → ℝ), ContDiffOn ℝ ∞ (Analysis.taylorTrunc p.M f) (ball (0 : R2) r₀) :=
    fun f ↦ (brace_split_aux_taylor p.M f).contDiffOn
  have D1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMinvR p.M t x - B₂.PMinvR p.M t x) ≤
      ENNReal.ofReal (Cs * (L1 * δ)) :=
    hCs (fun x ↦ (B₁.rad t x)⁻¹) (fun x ↦ (B₂.rad t x)⁻¹) (L1 * δ) (by positivity) fun p' q' h ↦
      (hJt p' q' h).1
  have D2 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
      B₁.PMrcOverR p.M t x - B₂.PMrcOverR p.M t x) ≤ ENNReal.ofReal (Cs * (d2 * δ)) := by
    refine hCs (fun x ↦ B₁.rc t / B₁.rad t x) (fun x ↦ B₂.rc t / B₂.rad t x) (d2 * δ)
        (by positivity) fun p' q' h ↦ ?_
    refine ((hJt p' q' h).2.1).trans (mul_le_mul_of_nonneg_right ?_ hδ)
    rw [hd2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrc₂abs hL10)
  have D3 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
      B₁.PMinvR3 p.M t x - B₂.PMinvR3 p.M t x) ≤
      ENNReal.ofReal (Cs * (L3 * δ)) :=
    hCs (fun x ↦ ((B₁.rad t x) ^ 3)⁻¹) (fun x ↦ ((B₂.rad t x) ^ 3)⁻¹) (L3 * δ) (by positivity)
      fun p' q' h ↦ (hJt p' q' h).2.2.1
  have Dk : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
      B₁.PMkappa p.M t x - B₂.PMkappa p.M t x) ≤
      ENNReal.ofReal (Cs * (dk * δ)) :=
    hCs (B₁.kappaEffN t) (B₂.kappaEffN t) (dk * δ) (by positivity) fun p' q' h ↦
      (hJt p' q' h).2.2.2.1
  have Dg : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMgz p.M t x - B₂.PMgz p.M t x) ≤
      ENNReal.ofReal (Cs * (dk * δ)) :=
    hCs (B₁.gzField t) (B₂.gzField t) (dk * δ) (by positivity) fun p' q' h ↦ (hJt p' q' h).2.2.2.2.1
  have Do : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
      B₁.PMOmOverR p.M t x - B₂.PMOmOverR p.M t x) ≤ ENNReal.ofReal (Cs * (dO * δ)) :=
    hCs (fun x ↦ B₁.Om t x / B₁.rad t x) (fun x ↦ B₂.Om t x / B₂.rad t x) (dO * δ) (by positivity)
      fun p' q' h ↦ (hJt p' q' h).2.2.2.2.2
  have DU : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMU p.M t x 1 - B₂.PMU p.M t x 1) ≤
      ENNReal.ofReal (CS * δ) :=
    (Evolution.cnormOn_mono_order (Nat.le_succ n) _).trans (((hCS hδ hcl.planar t ht).2.2.1 1).1)
  have hinv : |(B₁.rc t)⁻¹ - (B₂.rc t)⁻¹| ≤ δ / rlo ^ 2 :=
    (reg_bgJetsR_lip_s_cyl_0_aux_inv_diff hrlo0 hrc7₁ hrc7₂).trans
      (div_le_div_of_nonneg_right hrc (by positivity))
  have hinv3 : |(B₁.rc t ^ 3)⁻¹ - (B₂.rc t ^ 3)⁻¹| ≤ (3 * rhi ^ 2 / rlo ^ 6) * δ :=
    (reg_bgJetsR_lip_s_cyl_0_aux_inv3_diff hrlo0 hrc7₁ hrc7₂ hrchi₁ hrchi₂).trans
      (mul_le_mul_of_nonneg_left hrc (by positivity))
  have hinv₁ : |(B₁.rc t)⁻¹| ≤ 1 / rlo := by
    rw [abs_of_pos (inv_pos.2 hrcpos₁), one_div]; exact inv_anti₀ hrlo0 hrc7₁
  have hinv3₁ : |(B₁.rc t ^ 3)⁻¹| ≤ 1 / rlo ^ 3 := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hrcpos₁ 3)), one_div]
    exact inv_anti₀ (pow_pos hrlo0 3) (pow_le_pow_left₀ hrlo0.le hrc7₁ 3)
  have Smu : |B₁.mu t - B₂.mu t| ≤ smu * δ := by
    change |(B₁.xcdot t) 1 / B₁.rc t - (B₂.xcdot t) 1 / B₂.rc t| ≤ smu * δ
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine (reg_bgJetsR_lip_s_cyl_0_aux_prod_diff _ _ _ _).trans ?_
    have h1 : |(B₁.xcdot t) 1 - (B₂.xcdot t) 1| ≤ δ := by
      have := PiLp.norm_apply_le (B₁.xcdot t - B₂.xcdot t) 1
      rw [Real.norm_eq_abs, PiLp.sub_apply] at this
      exact this.trans (hcl.xcdot t ht)
    have h2 : |(B₂.xcdot t) 1| ≤ Rp := by
      have := PiLp.norm_apply_le (B₂.xcdot t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hxd₂
    calc |(B₁.xcdot t) 1 - (B₂.xcdot t) 1| * |(B₁.rc t)⁻¹| +
          |(B₂.xcdot t) 1| * |(B₁.rc t)⁻¹ - (B₂.rc t)⁻¹|
        ≤ δ * (1 / rlo) + Rp * (δ / rlo ^ 2) :=
          add_le_add (mul_le_mul h1 hinv₁ (abs_nonneg _) hδ)
              (mul_le_mul h2 hinv (abs_nonneg _) hRp0)
      _ = smu * δ := by rw [hsmu]; ring
  have Skap : ∀ (Γ₁ Γ₂ : ℝ), |Γ₁| ≤ Rp → |Γ₂| ≤ Rp → |Γ₁ - Γ₂| ≤ δ →
      |2 * Γ₁ / B₁.rc t ^ 3 - 2 * Γ₂ / B₂.rc t ^ 3| ≤ skap * δ := by
    intro Γ₁ Γ₂ b₁ b₂ d
    have e : 2 * Γ₁ / B₁.rc t ^ 3 - 2 * Γ₂ / B₂.rc t ^ 3 =
        2 * (Γ₁ * (B₁.rc t ^ 3)⁻¹ - Γ₂ * (B₂.rc t ^ 3)⁻¹) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left
        (reg_bgJetsR_lip_s_cyl_0_aux_prod_diff _ _ _ _) (by norm_num)).trans ?_
    calc 2 * (|Γ₁ - Γ₂| * |(B₁.rc t ^ 3)⁻¹| + |Γ₂| * |(B₁.rc t ^ 3)⁻¹ - (B₂.rc t ^ 3)⁻¹|)
        ≤ 2 * (δ * (1 / rlo ^ 3) + Rp * ((3 * rhi ^ 2 / rlo ^ 6) * δ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul d hinv3₁ (abs_nonneg _) hδ)
              (mul_le_mul b₂ hinv3 (abs_nonneg _) hRp0))
            (by norm_num)
      _ = skap * δ := by rw [hskap]; ring
  have SK : |B₁.kappaC t - B₂.kappaC t| ≤ skap * δ := by
    change |2 * B₁.GamC t / B₁.rc t ^ 3 - 2 * B₂.GamC t / B₂.rc t ^ 3| ≤ skap * δ
    rw [hGam₁, hGam₂]
    exact Skap _ _ (hjTh 0 0 (by omega)).1 (hjTh 0 0 (by omega)).2.1 (hjTh 0 0 (by omega)).2.2
  have SG : |B₁.gz t - B₂.gz t| ≤ skap * δ := by
    change |2 * B₁.G t 0 / B₁.rc t ^ 3 - 2 * B₂.G t 0 / B₂.rc t ^ 3| ≤ skap * δ
    rw [hG₁, hG₂]
    exact Skap _ _ (hjTh 1 0 (by omega)).1 (hjTh 1 0 (by omega)).2.1 (hjTh 1 0 (by omega)).2.2
  have SO : |B₁.OmC t / B₁.rc t - B₂.OmC t / B₂.rc t| ≤ smu * δ := by
    rw [hOmC₁, hOmC₂, div_eq_mul_inv, div_eq_mul_inv]
    refine (reg_bgJetsR_lip_s_cyl_0_aux_prod_diff _ _ _ _).trans ?_
    obtain ⟨-, b₂, d⟩ := hjOm 0 0 (by omega)
    calc _ ≤ δ * (1 / rlo) + Rp * (δ / rlo ^ 2) := add_le_add (mul_le_mul d hinv₁ (abs_nonneg _) hδ)
          (mul_le_mul b₂ hinv (abs_nonneg _) hRp0)
      _ = smu * δ := by rw [hsmu]; ring
  have SH : |B₁.H t i - B₂.H t i| ≤ 2 * δ := by
    have eH : B₁.H t - B₂.H t =
        (Analysis.mixedPartial 1 0 (B₁.Om t) 0 - Analysis.mixedPartial 1 0 (B₂.Om t) 0) •
          (e 0 : R2) +
        (Analysis.mixedPartial 0 1 (B₁.Om t) 0 - Analysis.mixedPartial 0 1 (B₂.Om t) 0) • e 1 := by
      change ((Analysis.mixedPartial 1 0 (B₁.Om t) 0) • (e 0 : R2) +
          (Analysis.mixedPartial 0 1 (B₁.Om t) 0) • e 1) -
        ((Analysis.mixedPartial 1 0 (B₂.Om t) 0) • (e 0 : R2) +
          (Analysis.mixedPartial 0 1 (B₂.Om t) 0) • e 1) = _
      rw [sub_smul, sub_smul]; abel
    have hn : ‖B₁.H t - B₂.H t‖ ≤ δ + δ := by
      rw [eH]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]; simp only [e, Fin.isValue,
            PiLp.norm_single, norm_one, mul_one]; exact (hjOm 1 0 (by omega)).2.2
      · rw [norm_smul, Real.norm_eq_abs]; simp only [e, Fin.isValue,
            PiLp.norm_single, norm_one, mul_one]; exact (hjOm 0 1 (by omega)).2.2
    have h3 : |B₁.H t i - B₂.H t i| ≤ ‖B₁.H t - B₂.H t‖ := by
      have := PiLp.norm_apply_le (B₁.H t - B₂.H t) i
      rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
    linarith
  have mono : ∀ {v : ℝ≥0∞} {y : ℝ}, v ≤ ENNReal.ofReal y → y ≤ C * δ → v ≤ ENNReal.ofReal (C * δ) :=
    fun hv hy ↦ hv.trans (ENNReal.ofReal_le_ofReal hy)
  have cmp : ∀ {y : ℝ}, 0 ≤ y → y ≤ C → y * δ ≤ C * δ := fun hy h ↦ mul_le_mul_of_nonneg_right h hδ
  have leC : ∀ {y : ℝ}, y ∈ [Cs * L1, c2, Cs * dk + skap, Cs * dk, Cs * dO, Cs * L3, 2, smu, skap] →
      y ≤ C := by
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    obtain ⟨h1, h2, h3, h4⟩ := hnn
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hC]; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mono D1 (by rw [← mul_assoc]; exact cmp hnn.1 (leC (by simp)))
  · have e :
        (fun x ↦ (-(B₁.PMU p.M t x 1 * B₁.PMinvR p.M t x) - B₁.mu t * (B₁.PMrcOverR p.M t x - 1)) -
          (-(B₂.PMU p.M t x 1 * B₂.PMinvR p.M t x) - B₂.mu t * (B₂.PMrcOverR p.M t x - 1))) =
        fun x ↦
          (-((B₁.PMU p.M t x 1 - B₂.PMU p.M t x 1) * B₁.PMinvR p.M t x +
            B₂.PMU p.M t x 1 * (B₁.PMinvR p.M t x - B₂.PMinvR p.M t x))) -
          ((B₁.mu t - B₂.mu t) * (B₁.PMrcOverR p.M t x - 1) +
            B₂.mu t * (B₁.PMrcOverR p.M t x - B₂.PMrcOverR p.M t x)) := by
      funext x; ring
    rw [e]
    have hA1 := Evolution.cnormOn_mul_le hS (sU₁.sub sU₂) (sm _) (by positivity) hC00 DU P1
    have hA2 := Evolution.cnormOn_mul_le hS sU₂ ((sm _).sub (sm _)) hC00 (by positivity) PU₂ D1
    have hA := reg_bgJetsR_size_s_cyl_0_aux_cn_neg
        (Evolution.cnormOn_add_le hS ((sU₁.sub sU₂).mul (sm _)) (sU₂.mul ((sm _).sub (sm _)))
      (by positivity) (by positivity) hA1 hA2)
    have hQ1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMrcOverR p.M t x - 1) ≤
        ENNReal.ofReal (C0 + |(1 : ℝ)|) :=
      Evolution.cnormOn_sub_le hS (sm _) contDiffOn_const hC00 (abs_nonneg _) P2
        (Evolution.cnormOn_const_le _ n (1 : ℝ))
    rw [abs_one] at hQ1
    have hB1 := Evolution.cnormOn_const_mul_le (S := ball (0 : R2) r₀) (B₁.mu t - B₂.mu t) hQ1
    have hB2 := Evolution.cnormOn_const_mul_le (S := ball (0 : R2) r₀) (B₂.mu t) D2
    have hB := Evolution.cnormOn_add_le hS (contDiffOn_const.mul ((sm _).sub contDiffOn_const))
        (contDiffOn_const.mul ((sm _).sub (sm _)))
      (by positivity) (by positivity) hB1 hB2
    have h :=
      Evolution.cnormOn_sub_le hS
        (((((sU₁.sub sU₂).mul (sm _)).add (sU₂.mul ((sm _).sub (sm _)))).neg))
      ((contDiffOn_const.mul ((sm _).sub contDiffOn_const)).add
        (contDiffOn_const.mul ((sm _).sub (sm _))))
      (by positivity) (by positivity) hA hB
    refine mono h ?_
    have t1 : |B₁.mu t - B₂.mu t| * (C0 + 1) ≤ smu * δ * (C0 + 1) :=
      mul_le_mul_of_nonneg_right Smu (by positivity)
    have t2 : |B₂.mu t| * (Cs * (d2 * δ)) ≤ C0 * (Cs * (d2 * δ)) :=
      mul_le_mul_of_nonneg_right hmu₂ (by positivity)
    have t3 : c2 * δ ≤ C * δ := cmp hc20 (leC (by simp))
    have t4 : 2 ^ n * (CS * δ) * C0 + 2 ^ n * C0 * (Cs * (L1 * δ)) +
        (smu * δ * (C0 + 1) + C0 * (Cs * (d2 * δ))) = c2 * δ := by
      ring
    linarith
  · have e : (fun x ↦ (B₁.PMkappa p.M t x - B₁.kappaC t) - (B₂.PMkappa p.M t x - B₂.kappaC t)) =
        fun x ↦ (B₁.PMkappa p.M t x - B₂.PMkappa p.M t x) - (B₁.kappaC t - B₂.kappaC t) := by
          funext x; ring
    rw [e]
    have h := Evolution.cnormOn_sub_le hS ((sm _).sub (sm _)) contDiffOn_const (by positivity)
        (by positivity) Dk
      ((Evolution.cnormOn_const_le _ n (B₁.kappaC t - B₂.kappaC t)).trans
        (ENNReal.ofReal_le_ofReal SK))
    refine mono h ?_
    have := cmp (y := Cs * dk + skap) (by positivity) (leC (by simp))
    linarith
  · exact mono Dk (by rw [← mul_assoc]; exact cmp hnn.2.1 (leC (by simp)))
  · exact mono Do (by rw [← mul_assoc]; exact cmp hnn.2.2.1 (leC (by simp)))
  · have e : (fun x ↦ (B₁.PMgz p.M t x - B₁.gz t) - (B₂.PMgz p.M t x - B₂.gz t)) =
        fun x ↦ (B₁.PMgz p.M t x - B₂.PMgz p.M t x) - (B₁.gz t - B₂.gz t) := by funext x; ring
    rw [e]
    have h := Evolution.cnormOn_sub_le hS ((sm _).sub (sm _)) contDiffOn_const (by positivity)
        (by positivity) Dg
      ((Evolution.cnormOn_const_le _ n (B₁.gz t - B₂.gz t)).trans (ENNReal.ofReal_le_ofReal SG))
    refine mono h ?_
    have := cmp (y := Cs * dk + skap) (by positivity) (leC (by simp))
    linarith
  · exact mono D3 (by rw [← mul_assoc]; exact cmp hnn.2.2.2 (leC (by simp)))
  · exact SH.trans (cmp (by norm_num) (leC (by simp)))
  · exact SO.trans (cmp hsmu0 (leC (by simp)))
  · exact SG.trans (cmp hskap0 (leC (by simp)))
  · exact SK.trans (cmp hskap0 (leC (by simp)))
  · exact Smu.trans (cmp hsmu0 (leC (by simp)))

/-- The node-line vorticity term `FtO_Hline` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
theorem reg_FtO_Hline_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_Hline B κc D N Z j) := by
  have hF : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (uFrPres (D.xi N) (Z j).om m) :=
    fun m ↦ reg_uFrPres_pkg h.planar N (Z j).om (hZ.om j le_rfl) m
  have hH : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.H t m) :=
    fun m ↦ smoothFam_const univ (reg_bgJetsR_fam h m).2.2.2.2.2.2.2.1
  have hO : SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ -(B.OmC t / B.rc t)) :=
    smoothFam_const univ (reg_bgJetsR_fam h 0).2.2.2.2.2.2.2.2.1
  exact reg_add_pkg (reg_add_pkg (reg_smulFun_pkg (hH 0) (hF 0)) (reg_smulFun_pkg (hH 1) (hF 1)))
      (reg_smulFun_pkg hO (hF 1))

/-- Size bound for the node-line vorticity term `FtO_Hline` of piece `j`: its coefficients have
`C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_Hline_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_Hline B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hT h Z _ _ _ ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cr, hCr0, hCr⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cf, hCf0, hCf⟩ := reg_uFrPres_size Pr p κc N T R γ c r₀ n
  refine ⟨Cs * Cr * (Cf * β) + Cs * Cr * (Cf * β) + Cs * Cr * (Cf * β), by positivity,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have le0 : n ≤ n + (2 * p.M + 1) := by omega
  have hK := seedSupp_subset h.planar
  have hF : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (uFrPres (D.xi N) (Z j).om m) :=
    fun m ↦ reg_uFrPres_pkg h.planar N (Z j).om (hZ.om j le_rfl) m
  have hH : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.H t m) :=
    fun m ↦ smoothFam_const univ (reg_bgJetsR_fam h m).2.2.2.2.2.2.2.1
  have hO : SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ -(B.OmC t / B.rc t)) :=
    smoothFam_const univ (reg_bgJetsR_fam h 0).2.2.2.2.2.2.2.2.1
  have sF : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cf * β) (uFrPres (D.xi N) (Z j).om m) :=
    fun m l q s hs ↦
    hCf B.toBackground D τ hT h.planar (Z j).om β hβ (hZ.om j le_rfl)
      (reg_aux_presSize_order le0 (hS.om j le_rfl)) l m q s hs
  have hHb : ∀ m : Fin 2, ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B.H t m) t) ≤
      ENNReal.ofReal Cr := fun m t ht ↦
    (cnormOn_const_le _ n (B.H t m)).trans
      (ENNReal.ofReal_le_ofReal (hCr B D τ hT h m t ht).2.2.2.2.2.2.2.1)
  have hOb : ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -(B.OmC t / B.rc t)) t) ≤
      ENNReal.ofReal Cr := fun t ht ↦ by
    refine (cnormOn_const_le _ n (-(B.OmC t / B.rc t))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact (hCr B D τ hT h 0 t ht).2.2.2.2.2.2.2.2.1
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cs * Cr * (Cf * β))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B.H t m) (uFrPres (D.xi N) (Z j).om m)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cr (Cf * β) hCr0
      (by positivity) hK (hH m)
      (hHb m) (hF m) (sF m)
  have so : PresSize (Icc B.tIn τ) n (Cs * Cr * (Cf * β))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ -(B.OmC t / B.rc t))
        (uFrPres (D.xi N) (Z j).om 1)) :=
    hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cr (Cf * β) hCr0
      (by positivity) hK
      hO hOb (hF 1) (sF 1)
  exact reg_add_size (by positivity) (by positivity)
    (reg_add_pkg (reg_smulFun_pkg (hH 0) (hF 0)) (reg_smulFun_pkg (hH 1) (hF 1)))
      (reg_smulFun_pkg hO (hF 1))
    (reg_add_size (by positivity) (by positivity) (reg_smulFun_pkg (hH 0) (hF 0))
      (reg_smulFun_pkg (hH 1) (hF 1)) (sm 0) (sm 1)) so

end Evolution
end Ring
end EulerBlowup
