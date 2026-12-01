/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Proofs.Planar.BogovskiiOperator
import Mathlib.Geometry.Manifold.IsManifold.Basic
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Cascade.Framework.Planar.SlabCalculus
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import PDE.Analysis.Calculus.Laplacian.Regularity

/-!
# Zero mean of the vorticity residual of a compact layer

Planar calculus for part (a) of Lemma 5.8. For a temperature `θ` and a stream function `ψ` that are
smooth on a time slab and supported in a fixed ball, and a trace free matrix `D`, the vorticity
residual `∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` is integrable with integral zero
(`integral_Etilde_eq_zero`). The other lemmas are the divergence and integration by parts facts it
uses.
-/

public section

noncomputable section
open Real Set MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.PlanarMeanAux

open BoussinesqBlowup AffineCore.Planar AffineCore.Planar.Slab

/-- `1 + 1 ≤ ∞` in `WithTop ℕ∞`, a smoothness index fact. -/
private theorem one_le_infty_pm : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by norm_num
/-- `3 ≤ ∞` in `WithTop ℕ∞`, a smoothness index fact. -/
private theorem three_le_infty_pm : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
/-- `1 + 2 ≤ ∞` in `WithTop ℕ∞`, a smoothness index fact. -/
theorem one_two_le_infty_pm : (1 : WithTop ℕ∞) + 2 ≤ ∞ := right_eq_inf.mp rfl

/-- Each component of a vector field differentiable at `x` is differentiable at `x`. -/
private theorem differentiableAt_apply_pm {w : R2 → R2} {x : R2} (hw : DifferentiableAt ℝ w x)
    (i : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ w y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp x hw

/-- Product rule for the divergence: `div (g w) = w · ∇g + g div w`. -/
private theorem div2_smul_pm {g : R2 → ℝ} {w : R2 → R2} {x : R2} (hg : DifferentiableAt ℝ g x)
    (hw : DifferentiableAt ℝ w x) :
    div2 (fun y ↦ g y • w y) x = advect w g x + g x * div2 w x := by
  have hc : ∀ i : Fin 2, (fun y ↦ (g y • w y) i) = fun y ↦ g y * w y i := fun i ↦ by rfl
  simp only [div2, advect, hc, pd_mul hg (differentiableAt_apply_pm hw 0),
    pd_mul hg (differentiableAt_apply_pm hw 1)]
  ring

/-- The divergence of a linear field `x ↦ D x` is the trace of `D`. -/
private theorem div2_linear_pm (D : R2 →L[ℝ] R2) (x : R2) : div2 (fun y ↦ D y) x = Mat2.tr D := by
  rw [← tr_fderiv_eq_div2 D.differentiableAt, ContinuousLinearMap.fderiv]

/-- The divergence is additive on fields differentiable at the point. -/
private theorem div2_add_pm {u v : R2 → R2} {x : R2} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    div2 (fun y ↦ u y + v y) x = div2 u x + div2 v x := by
  have hc : ∀ i : Fin 2, (fun y ↦ (u y + v y) i) = fun y ↦ u y i + v y i := fun i ↦ by rfl
  simp only [div2, hc, pd_add (differentiableAt_apply_pm hu _) (differentiableAt_apply_pm hv _)]
  ring

/-- For a `C^1` divergence free field `w` and a `C^1` compactly supported `g`, the advection
`w · ∇g` is integrable with integral zero. -/
private theorem integral_advect_pm {w : R2 → R2} {g : R2 → ℝ} (hw : ContDiff ℝ 1 w)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hdiv : ∀ x, div2 w x = 0) :
    Integrable (fun x ↦ advect w g x) ∧ ∫ x, advect w g x = 0 := by
  have hsm : ContDiff ℝ 1 (fun y ↦ g y • w y) := hg.smul hw
  have hsc : HasCompactSupport (fun y ↦ g y • w y) := hgc.smul_right
  have heq : (fun x ↦ advect w g x) = fun x ↦ div2 (fun y ↦ g y • w y) x := by
    funext x
    rw [div2_smul_pm (hg.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x), hdiv x,
      mul_zero, add_zero]
  have hint : Integrable (fun x ↦ advect w g x) := by
    have hcont : Continuous (fun x ↦ advect w g x) := by
      unfold advect
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp hw.continuous).mul
          (pd_continuous hg one_ne_zero 0)).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp hw.continuous).mul
          (pd_continuous hg one_ne_zero 1))
    refine hcont.integrable_of_hasCompactSupport ?_
    exact ((HasCompactSupport.partialDeriv hgc 0).mul_left).add
        ((HasCompactSupport.partialDeriv hgc 1).mul_left)
  refine ⟨hint, ?_⟩
  rw [heq]
  exact integral_div2_eq_zero hsm one_ne_zero hsc

/-- The Laplacian of a smooth compactly supported function is integrable. -/
private theorem integrable_laplacian_pm {h : R2 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    Integrable (fun x ↦ Δ h x) := by
  have hfun : (fun x ↦ Δ h x) = fun x ↦ pd 0 (pd 0 h) x + pd 1 (pd 1 h) x :=
    funext fun x ↦ laplacian_eq_pd_pd hh ENat.LEInfty.out x
  have hs : ∀ j, ContDiff ℝ 1 (pd j h) := fun j ↦ pd_contDiff_of_le hh one_le_infty_pm j
  have hcs : ∀ j, HasCompactSupport (pd j h) := fun j ↦ HasCompactSupport.partialDeriv hc j
  have hint : ∀ j, Integrable (fun x ↦ pd j (pd j h) x) :=
    fun j ↦ (pd_continuous (hs j) one_ne_zero j).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hcs j) j)
  rw [hfun]
  exact (hint 0).add (hint 1)

/-- The vorticity residual `∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` of a compactly supported layer on
the linear background `D` with `tr D = 0` is integrable on the plane and has integral zero, at every
time of the slab. -/
theorem integral_Etilde_eq_zero {S : Set ℝ} (hS : IsTimeSlab S) {θ ψ : ℝ → R2 → ℝ}
    (hθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (S ×ˢ univ))
    (hψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.1 z.2) (S ×ˢ univ)) {R : ℝ}
    (hθR : ∀ τ ∈ S, ∀ y : R2, R < ‖y‖ → θ τ y = 0) (hψR : ∀ τ ∈ S, ∀ y : R2, R < ‖y‖ → ψ τ y = 0)
    (D : R2 →L[ℝ] R2) (htr : Mat2.tr D = 0) {t : ℝ} (ht : t ∈ S) :
    Integrable (fun x ↦ pdt (fun τ y ↦ Δ (ψ τ) y) t x
        + advect (fun y ↦ D y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x - pd 0 (θ t) x)
      ∧ ∫ x, (pdt (fun τ y ↦ Δ (ψ τ) y) t x
        + advect (fun y ↦ D y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x - pd 0 (θ t) x) = 0 := by
  have hψt : ContDiff ℝ ∞ (ψ t) := slice_contDiff hψ ht
  have hθt : ContDiff ℝ ∞ (θ t) := slice_contDiff hθ ht
  have hθc : HasCompactSupport (θ t) :=
    Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish (hθR t ht)
  have hcomm : ∀ x, pdt (fun τ y ↦ Δ (ψ τ) y) t x = Δ (pdt ψ t) x :=
    fun x ↦ pdt_laplacian_comm hS hψ three_le_infty_pm ht x
  have hpt : ContDiff ℝ ∞ (pdt ψ t) :=
    slice_contDiff (g := fun τ y ↦ pdt ψ τ y)
      (Planar.SubstPressureStatement.contDiffOn_pdt hS hψ) ht
  have hptc : HasCompactSupport (pdt ψ t) :=
    Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish (fun y hy ↦
      pdt_vanish_gt hS hψR ht y hy)
  have h1i : Integrable (fun x ↦ pdt (fun τ y ↦ Δ (ψ τ) y) t x) := by
    have := integrable_laplacian_pm hpt hptc
    exact this.congr (Filter.Eventually.of_forall (fun x ↦ (hcomm x).symm))
  have h1 : ∫ x, pdt (fun τ y ↦ Δ (ψ τ) y) t x = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hcomm)]
    exact integral_laplacian_eq_zero hpt ENat.LEInfty.out hptc
  have hg : ContDiff ℝ 1 (fun y ↦ Δ (ψ t) y) := hψt.laplacian one_two_le_infty_pm
  have hgc : HasCompactSupport (fun y ↦ Δ (ψ t) y) :=
    Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish
      (laplacian_vanish_gt hψt ENat.LEInfty.out (hψR t ht))
  have hw : ContDiff ℝ 1 (fun y ↦ D y + perpGrad (ψ t) y) :=
    D.contDiff.add (perpGrad_contDiff_of_le hψt one_le_infty_pm)
  have hdiv : ∀ x, div2 (fun y ↦ D y + perpGrad (ψ t) y) x = 0 := by
    intro x
    have hpd : DifferentiableAt ℝ (perpGrad (ψ t)) x :=
      ((perpGrad_contDiff_of_le hψt one_le_infty_pm).differentiable one_ne_zero) x
    rw [div2_add_pm D.differentiableAt hpd, div2_linear_pm D x, htr,
      div2_perpGrad hψt ENat.LEInfty.out x, add_zero]
  obtain ⟨h2i, h2⟩ := integral_advect_pm hw hg hgc hdiv
  have h3i : Integrable (fun x ↦ pd 0 (θ t) x) :=
    (pd_continuous hθt (by simp) 0).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv hθc 0)
  have h3 : ∫ x, pd 0 (θ t) x = 0 := integral_pd_eq_zero hθt (by simp) hθc 0
  have h12 : Integrable (fun x ↦ pdt (fun τ y ↦ Δ (ψ τ) y) t x
      + advect (fun y ↦ D y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x) := h1i.add h2i
  have h123 : Integrable (fun x ↦ pdt (fun τ y ↦ Δ (ψ τ) y) t x
      + advect (fun y ↦ D y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x - pd 0 (θ t) x) := h12.sub h3i
  refine ⟨h123, ?_⟩
  rw [integral_sub h12 h3i, integral_add h1i h2i, h1, h2, h3]
  ring

end AffineCore.Construction.Cascade.PlanarMeanAux
