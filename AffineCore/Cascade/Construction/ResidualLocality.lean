/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Construction.OwnedOmegaLinear

/-!
# Locality of the planar residuals

The planar operators at `(t, x)` only see their arguments near that point. These congruence lemmas
let the residuals of a layer be computed with any field that agrees with it locally, as in
`LayerResidualLocal.ownedOmega_congr_layers`.
-/

public section

noncomputable section
open Real Set Filter Topology InnerProductSpace Laplacian

namespace AffineCore.Construction.Cascade.ResidualLocality

open BoussinesqBlowup

/-- A property near `(t, x)` holds near `x` at time `t`. -/
private theorem eventually_section_x {P : ℝ → R2 → Prop} {t : ℝ} {x : R2}
    (h : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), P q.1 q.2) : ∀ᶠ y in 𝓝 x, P t y :=
  (Continuous.prodMk_right t).continuousAt.eventually h

/-- A property near `(t, x)` holds, for times near `t`, near `x`. -/
private theorem eventually_section_tx {P : ℝ → R2 → Prop} {t : ℝ} {x : R2}
    (h : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), P q.1 q.2) : ∀ᶠ τ in 𝓝 t, ∀ᶠ y in 𝓝 x, P τ y := by
  rw [nhds_prod_eq] at h
  exact h.curry

/-- The rotated gradient at `x` only depends on the function near `x`. -/
theorem perpGrad_congr {f g : R2 → ℝ} {x : R2} (h : f =ᶠ[𝓝 x] g) : perpGrad f x = perpGrad g x := by
  simp only [perpGrad, pd_congr_nhds h]

/-- The Laplacian at `x` only depends on the function near `x`. -/
theorem laplacian_congr {f g : R2 → ℝ} {x : R2} (h : f =ᶠ[𝓝 x] g) : Δ f x = Δ g x :=
  (laplacian_congr_nhds h).self_of_nhds

/-- The advection `u · ∇f` at `x` only depends on `u x` and on `f` near `x`. -/
private theorem advect_congr {u v : R2 → R2} {f g : R2 → ℝ} {x : R2} (hu : u x = v x)
    (h : f =ᶠ[𝓝 x] g) :
    advect u f x = advect v g x := by
  simp only [advect, hu, pd_congr_nhds h]

/-- The vorticity residual `Romega` at `(t, x)` only depends on the fields near `(t, x)`. -/
theorem Romega_congr {Θ₁ Ψ₁ Θ₂ Ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    (hΘ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), Θ₁ q.1 q.2 = Θ₂ q.1 q.2)
    (hΨ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), Ψ₁ q.1 q.2 = Ψ₂ q.1 q.2) :
    Planar.Romega Θ₁ Ψ₁ t x = Planar.Romega Θ₂ Ψ₂ t x := by
  have hΘx : Θ₁ t =ᶠ[𝓝 x] Θ₂ t := eventually_section_x (P := fun τ y ↦ Θ₁ τ y = Θ₂ τ y) hΘ
  have hΨx : Ψ₁ t =ᶠ[𝓝 x] Ψ₂ t := eventually_section_x (P := fun τ y ↦ Ψ₁ τ y = Ψ₂ τ y) hΨ
  have hΔx : Δ (Ψ₁ t) =ᶠ[𝓝 x] Δ (Ψ₂ t) := laplacian_congr_nhds hΨx
  have hΔt : (fun τ ↦ Δ (Ψ₁ τ) x) =ᶠ[𝓝 t] (fun τ ↦ Δ (Ψ₂ τ) x) :=
    (eventually_section_tx (P := fun τ y ↦ Ψ₁ τ y = Ψ₂ τ y) hΨ).mono fun τ hτ ↦ laplacian_congr hτ
  unfold Planar.Romega
  rw [OwnedOmegaLinear.pdt_congr_58 (f := fun τ y ↦ Δ (Ψ₁ τ) y) (g := fun τ y ↦ Δ (Ψ₂ τ) y) hΔt,
    advect_congr (perpGrad_congr hΨx) hΔx, pd_congr_nhds hΘx]

end AffineCore.Construction.Cascade.ResidualLocality
