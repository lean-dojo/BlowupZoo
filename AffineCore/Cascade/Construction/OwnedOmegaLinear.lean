/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add

public import AffineCore.Design.Statement.Planar

/-!
# The owned vorticity residual on an affine background

The owned vorticity residual `ownedOmega Θb Ψb θ ψ` is the vorticity residual of background plus
layer minus that of the background. Where the background velocity is linear, `∇⊥Ψb = D x`, and its
vorticity `ΔΨb` is locally constant, it reduces to `Etil D θ ψ`, the residual of the layer on the
linear flow (`ownedOmega_child_58`). The other lemmas are the derivative rules this uses.
-/

public section

noncomputable section
open Real Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Cascade.OwnedOmegaLinear

open BoussinesqBlowup AffineCore.Planar

/-- A function that is constant near `x` has zero partial derivatives at `x`. -/
private theorem pd_eq_zero_of_eventually_const_58 {f : R2 → ℝ} {x : R2} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y = c) (i : Fin 2) : pd i f x = 0 := by
  unfold pd
  rw [Filter.EventuallyEq.fderiv_eq (h : f =ᶠ[𝓝 x] fun _ ↦ c)]
  simp

/-- The rotated gradient is additive at points of differentiability. -/
theorem perpGrad_add_58 {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    perpGrad (fun y ↦ f y + g y) x = perpGrad f x + perpGrad g x := by
  simp only [perpGrad, pd_add hf hg]
  rw [neg_add, add_smul, add_smul]
  abel

/-- The time derivative is additive at points of differentiability. -/
private theorem pdt_add_58 {f g : ℝ → R2 → ℝ} {t : ℝ} {x : R2} (ht : 0 < t)
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ x) t) (hg : DifferentiableAt ℝ (fun τ ↦ g τ x) t) :
    pdt (fun τ y ↦ f τ y + g τ y) t x = pdt f t x + pdt g t x := by
  unfold pdt
  have hs : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  rw [derivWithin_of_mem_nhds hs, derivWithin_of_mem_nhds hs, derivWithin_of_mem_nhds hs]
  exact deriv_add hf hg

/-- The time derivative at `t` only depends on the function near `t`. -/
theorem pdt_congr_58 {f g : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    (h : (fun τ ↦ f τ x) =ᶠ[𝓝 t] fun τ ↦ g τ x) : pdt f t x = pdt g t x := by
  unfold pdt
  exact (h.filter_mono nhdsWithin_le_nhds).derivWithin_eq h.self_of_nhds

/-- Where the background velocity is `D x` and its vorticity is locally constant, the owned
vorticity residual of the layer is `∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ`, under `C²` regularity of
the stream functions near `(t, x)`. -/
theorem ownedOmega_child_58 {Θb Ψb θ ψ : ℝ → R2 → ℝ} {D : Mat2} {t : ℝ} {x : R2} (ht : 0 < t)
    (hΘ : DifferentiableAt ℝ (Θb t) x) (hθ : DifferentiableAt ℝ (θ t) x)
    (hΨ2 : ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 2 (Ψb τ) x) (hψ2 : ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 2 (ψ τ) x)
    (hΨ2x : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (Ψb t) y) (hψ2x : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (ψ t) y)
    (hub : perpGrad (Ψb t) x = D x) (hconst : ∀ᶠ y in 𝓝 x, Δ (Ψb t) y = Δ (Ψb t) x)
    (hdb : DifferentiableAt ℝ (fun τ ↦ Δ (Ψb τ) x) t)
    (hds : DifferentiableAt ℝ (fun τ ↦ Δ (ψ τ) x) t)
    (hΔψ : DifferentiableAt ℝ (fun y ↦ Δ (ψ t) y) x) :
    ownedOmega Θb Ψb θ ψ t x
      = pdt (fun τ y ↦ Δ (ψ τ) y) t x
          + advect (fun y ↦ D y + perpGrad (ψ t) y) (fun y ↦ Δ (ψ t) y) x - pd 0 (θ t) x := by
  have hsumT : (fun τ ↦ Δ (fun y ↦ Ψb τ y + ψ τ y) x)
      =ᶠ[𝓝 t] fun τ ↦ Δ (Ψb τ) x + Δ (ψ τ) x := by
    filter_upwards [hΨ2, hψ2] with τ h1 h2
    exact h1.laplacian_add h2
  have hsumX : (fun y ↦ Δ (fun y ↦ Ψb t y + ψ t y) y)
      =ᶠ[𝓝 x] fun y ↦ Δ (Ψb t) y + Δ (ψ t) y := by
    filter_upwards [hΨ2x, hψ2x] with y h1 h2
    exact h1.laplacian_add h2
  have hP : pdt (fun τ y ↦ Δ (fun y ↦ Ψb τ y + ψ τ y) y) t x
      = pdt (fun τ y ↦ Δ (Ψb τ) y) t x + pdt (fun τ y ↦ Δ (ψ τ) y) t x := by
    rw [pdt_congr_58 (f := fun τ y ↦ Δ (fun y ↦ Ψb τ y + ψ τ y) y)
      (g := fun τ y ↦ Δ (Ψb τ) y + Δ (ψ τ) y) hsumT]
    exact pdt_add_58 (f := fun τ y ↦ Δ (Ψb τ) y) (g := fun τ y ↦ Δ (ψ τ) y) ht hdb hds
  have hΨd : DifferentiableAt ℝ (Ψb t) x := (hΨ2.self_of_nhds.differentiableAt (by norm_num))
  have hψd : DifferentiableAt ℝ (ψ t) x := (hψ2.self_of_nhds.differentiableAt (by norm_num))
  have hU : perpGrad (fun y ↦ Ψb t y + ψ t y) x = D x + perpGrad (ψ t) x := by
    rw [perpGrad_add_58 hΨd hψd, hub]
  have hG : ∀ i, pd i (fun y ↦ Δ (fun y ↦ Ψb t y + ψ t y) y) x = pd i (fun y ↦ Δ (ψ t) y) x := by
    intro i
    rw [pd_congr_nhds hsumX, pd_add ?_ hΔψ, pd_eq_zero_of_eventually_const_58 hconst, zero_add]
    exact (Filter.EventuallyEq.differentiableAt_iff
      (show (fun y ↦ Δ (Ψb t) y) =ᶠ[𝓝 x] fun _ ↦ Δ (Ψb t) x from hconst)).mpr
      (differentiableAt_const _)
  have hG0 : ∀ i, pd i (fun y ↦ Δ (Ψb t) y) x = 0 :=
    fun i ↦ pd_eq_zero_of_eventually_const_58 hconst i
  have hT : pd 0 (fun y ↦ Θb t y + θ t y) x = pd 0 (Θb t) x + pd 0 (θ t) x := pd_add hΘ hθ 0
  simp only [ownedOmega, Romega, advect, hP, hU, hG, hG0, hT, mul_zero, add_zero]
  ring

end AffineCore.Construction.Cascade.OwnedOmegaLinear
