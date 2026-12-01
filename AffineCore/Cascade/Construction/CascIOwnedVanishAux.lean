/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Framework.Calculus

/-!
# The owned residuals at flat points

At a point where the layer is flat to second order, both the owned residuals and the lifted
residuals `Etheta`, `Eomega` vanish, so the owned-force identity holds there. We prove the vanishing
statements and the flatness of lifts: first derivatives of a lift vanish where the lifted function
is flat (`casc_i_own_natural_flat_space`, `casc_i_own_natural_flat_time`), also through the
Laplacian in natural coordinates, and at the planting time one-sided derivatives in time extend to
`[0, ∞)`. `casc_i_own_c_theta` and `casc_i_own_c_omega` are the two identities at a flat point.
-/

public section

noncomputable section
open Real Set InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIOwnedVanishAux

open BoussinesqBlowup

/-- Adding a function with zero derivative at `x` does not change the derivative there. -/
private theorem casc_i_own_fderiv_add_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hg : HasFDerivAt g (0 : E →L[ℝ] F) x) :
    fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg.differentiableAt, hg.fderiv,
      add_zero]
  · have hfg : ¬ DifferentiableAt ℝ (fun y ↦ f y + g y) x := by
      intro h
      have : DifferentiableAt ℝ (fun y ↦ (f y + g y) - g y) x := h.sub hg.differentiableAt
      simp only [add_sub_cancel_right] at this
      exact hf this
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hfg]

/-- Adding a function with zero derivative within `s` at `x` does not change the derivative within
`s`. -/
private theorem casc_i_own_derivWithin_add_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {s : Set ℝ} {x : ℝ} (hg : HasDerivWithinAt g 0 s x) :
    derivWithin (fun y ↦ f y + g y) s x = derivWithin f s x := by
  by_cases hf : DifferentiableWithinAt ℝ f s x
  · by_cases hu : UniqueDiffWithinAt ℝ s x
    · rw [show (fun y ↦ f y + g y) = f + g from rfl,
        derivWithin_add hf hg.differentiableWithinAt, hg.derivWithin hu, add_zero]
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hu,
        derivWithin_zero_of_not_uniqueDiffWithinAt hu]
  · have hfg : ¬ DifferentiableWithinAt ℝ (fun y ↦ f y + g y) s x := by
      intro h
      have : DifferentiableWithinAt ℝ (fun y ↦ (f y + g y) - g y) s x :=
        h.sub hg.differentiableWithinAt
      simp only [add_sub_cancel_right] at this
      exact hf this
    rw [derivWithin_zero_of_not_differentiableWithinAt hf,
      derivWithin_zero_of_not_differentiableWithinAt hfg]

/-- The owned temperature residual vanishes where the layer temperature has zero time and space
derivatives and the layer stream function zero space derivative. -/
private theorem casc_i_own_ownedTheta_eq_zero (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2)
    (h1 : HasDerivWithinAt (fun τ ↦ θ τ x) 0 (Ici 0) t)
    (h2 : HasFDerivAt (θ t) (0 : R2 →L[ℝ] ℝ) x) (h3 : HasFDerivAt (ψ t) (0 : R2 →L[ℝ] ℝ) x) :
    Planar.ownedTheta Θ Ψ θ ψ t x = 0 := by
  unfold Planar.ownedTheta Planar.Rtheta
  simp only [pdt, advect, perpGrad, pd]
  rw [casc_i_own_derivWithin_add_zero h1, casc_i_own_fderiv_add_zero h2,
    casc_i_own_fderiv_add_zero h3]
  exact sub_self _

/-- The owned vorticity residual vanishes where the layer contribution to the vorticity has zero
time and space derivatives and the layer fields zero space derivatives. -/
private theorem casc_i_own_ownedOmega_eq_zero (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2)
    (h1 : HasDerivWithinAt (fun τ ↦ Δ (fun y ↦ Ψ τ y + ψ τ y) x - Δ (Ψ τ) x) 0 (Ici 0) t)
    (h2 : HasFDerivAt (θ t) (0 : R2 →L[ℝ] ℝ) x) (h3 : HasFDerivAt (ψ t) (0 : R2 →L[ℝ] ℝ) x)
    (h4 : HasFDerivAt (fun y ↦ Δ (fun y' ↦ Ψ t y' + ψ t y') y - Δ (Ψ t) y)
      (0 : R2 →L[ℝ] ℝ) x) :
    Planar.ownedOmega Θ Ψ θ ψ t x = 0 := by
  unfold Planar.ownedOmega Planar.Romega
  simp only [pdt, advect, perpGrad, pd]
  have e1 : (fun τ ↦ Δ (fun y ↦ Ψ τ y + ψ τ y) x)
      = fun τ ↦ Δ (Ψ τ) x + (Δ (fun y ↦ Ψ τ y + ψ τ y) x - Δ (Ψ τ) x) := by norm_num
  have e2 : (fun y ↦ Δ (fun y' ↦ Ψ t y' + ψ t y') y)
      = fun y ↦ Δ (Ψ t) y + (Δ (fun y' ↦ Ψ t y' + ψ t y') y - Δ (Ψ t) y) := by norm_num
  rw [e1, casc_i_own_derivWithin_add_zero h1, e2, casc_i_own_fderiv_add_zero h4,
    casc_i_own_fderiv_add_zero h2, casc_i_own_fderiv_add_zero h3]
  exact sub_self _

/-- A function that vanishes near `t` within `s` and at `t` has zero derivative within `s`. -/
private theorem casc_i_own_hasDerivWithinAt_zero_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {s : Set ℝ} {t : ℝ} (h : ∀ᶠ τ in 𝓝[s] t, g τ = 0)
    (ht : g t = 0) : HasDerivWithinAt g 0 s t :=
  (hasDerivWithinAt_const t s (0 : F)).congr_of_eventuallyEq (h.mono (fun _ hy ↦ hy)) ht

/-- The owned temperature residual vanishes where the layer vanishes nearby. -/
theorem casc_i_own_ownedTheta_eq_zero_of_eventually (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2)
    (hθt : ∀ᶠ τ in 𝓝[Ici 0] t, θ τ x = 0) (hθx : ∀ᶠ y in 𝓝 x, θ t y = 0)
    (hψx : ∀ᶠ y in 𝓝 x, ψ t y = 0) : Planar.ownedTheta Θ Ψ θ ψ t x = 0 :=
  casc_i_own_ownedTheta_eq_zero Θ Ψ θ ψ t x
    (casc_i_own_hasDerivWithinAt_zero_of_eventually hθt hθx.self_of_nhds)
    (hasFDerivAt_zero_of_eventually_const 0 hθx)
    (hasFDerivAt_zero_of_eventually_const 0 hψx)

/-- The owned vorticity residual vanishes where the layer vanishes nearby. -/
theorem casc_i_own_ownedOmega_eq_zero_of_eventually (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2)
    (ht : 0 ≤ t) (hθx : ∀ᶠ y in 𝓝 x, θ t y = 0)
    (hψ : ∀ᶠ τ in 𝓝[Ici 0] t, ∀ᶠ y in 𝓝 x, ψ τ y = 0) : Planar.ownedOmega Θ Ψ θ ψ t x = 0 := by
  have hψx : ∀ᶠ y in 𝓝 x, ψ t y = 0 := hψ.self_of_nhdsWithin ht
  have hΔ : ∀ τ, (∀ᶠ y in 𝓝 x, ψ τ y = 0) →
      ∀ᶠ y in 𝓝 x, Δ (fun y' ↦ Ψ τ y' + ψ τ y') y - Δ (Ψ τ) y = 0 := by
    intro τ hτ
    filter_upwards [hτ.eventually_nhds] with y hy
    have : (fun y' ↦ Ψ τ y' + ψ τ y') =ᶠ[𝓝 y] Ψ τ := by
      filter_upwards [hy] with y' hy'
      rw [hy', add_zero]
    rw [(InnerProductSpace.laplacian_congr_nhds this).self_of_nhds, sub_self]
  refine casc_i_own_ownedOmega_eq_zero Θ Ψ θ ψ t x ?_
    (hasFDerivAt_zero_of_eventually_const 0 hθx)
    (hasFDerivAt_zero_of_eventually_const 0 hψx)
    (hasFDerivAt_zero_of_eventually_const 0 (hΔ t hψx))
  refine casc_i_own_hasDerivWithinAt_zero_of_eventually ?_ (hΔ t hψx).self_of_nhds
  filter_upwards [hψ] with τ hτ
  exact (hΔ τ hτ).self_of_nhds

/-- The temperature residual `Etheta` vanishes where `V` and `Ψ` have zero derivative. -/
theorem casc_i_own_Etheta_eq_zero (N : ℝ) (M Minv : ℝ → Mat2) (p : R2) (G : ℝ → R2)
    (V Ψ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) (hV : fderiv ℝ V z = 0) (hΨ : fderiv ℝ Ψ z = 0) :
    Planar.Etheta N M Minv p G V Ψ z = 0 := by
  unfold Planar.Etheta TwoScale.brN CascadeClasses.Js CascadeClasses.brA
      CascadeClasses.dperp TwoScale.dT
    TwoScale.dS TwoScale.dA CascadeClasses.dd
  simp [hV, hΨ]

/-- The vorticity residual `Eomega` vanishes where `V`, `Ψ` and the Laplacian of `Ψ` in natural
coordinates have zero derivative. -/
theorem casc_i_own_Eomega_eq_zero (N : ℝ) (Minv : ℝ → Mat2) (p : R2) (V Ψ : ℝ × ℝ × R2 → ℝ)
    (z : ℝ × ℝ × R2) (hV : fderiv ℝ V z = 0) (hΨ : fderiv ℝ Ψ z = 0)
    (hΔ : fderiv ℝ (fun q : ℝ × ℝ × R2 ↦ TwoScale.DeltaNMAt N (Minv q.1) p Ψ q) z = 0) :
    Planar.Eomega N Minv p V Ψ z = 0 := by
  unfold Planar.Eomega TwoScale.brN CascadeClasses.Js CascadeClasses.brA
      CascadeClasses.dperp TwoScale.dT
    TwoScale.dS TwoScale.dA CascadeClasses.dd
  simp [hV, hΨ, hΔ]

/-- A function that vanishes up to `tin` has zero derivative at points with `t ≤ tin`. -/
theorem casc_i_own_fderiv_eq_zero_of_early {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {tin : ℝ} {φ : ℝ × ℝ × R2 → F} (h0 : ∀ y : ℝ × ℝ × R2, y.1 ≤ tin → φ y = 0)
    {x : ℝ × ℝ × R2} (hx : x.1 ≤ tin) : fderiv ℝ φ x = 0 := by
  by_cases hd : DifferentiableAt ℝ φ x
  · exact CascadeClasses.fderiv_eq_zero_of_early hx hd h0
  · exact fderiv_zero_of_not_differentiableAt hd

/-- The space derivative of the lift vanishes at `x` when the lifted function is flat at the lifted
point. -/
private theorem casc_i_own_natural_flat_space (N : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2)
    (V : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2)
    (hV : HasFDerivAt V (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N * inner ℝ (ζ t) x, Minv t x)) :
    HasFDerivAt (fun y ↦ CascadeClasses.natural N ζ Minv V (t, y)) (0 : R2 →L[ℝ] ℝ) x := by
  have hlift : HasFDerivAt (fun y : R2 ↦ ((t, N * inner ℝ (ζ t) y, Minv t y) : ℝ × ℝ × R2))
      ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ (ζ t)).prod (Minv t))) x := by
    refine (hasFDerivAt_const t x).prodMk (HasFDerivAt.prodMk ?_ (Minv t).hasFDerivAt)
    exact (N • innerSL ℝ (ζ t) : R2 →L[ℝ] ℝ).hasFDerivAt
  have := hV.comp x hlift
  rwa [ContinuousLinearMap.zero_comp] at this

/-- The time derivative of the lift vanishes at `t` when the lifted function is flat at the lifted
point and `ζ`, `Minv` are differentiable. -/
private theorem casc_i_own_natural_flat_time (N : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2)
    (V : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) {s : Set ℝ}
    (hζ : DifferentiableWithinAt ℝ ζ s t) (hM : DifferentiableWithinAt ℝ Minv s t)
    (hV : HasFDerivAt V (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N * inner ℝ (ζ t) x, Minv t x)) :
    HasDerivWithinAt (fun τ ↦ CascadeClasses.natural N ζ Minv V (τ, x)) 0 s t := by
  have hin : DifferentiableWithinAt ℝ (fun τ ↦ N * inner ℝ (ζ τ) x) s t :=
    ((innerSL ℝ x).hasFDerivAt.comp_hasFDerivWithinAt t hζ.hasFDerivWithinAt
      |>.differentiableWithinAt.const_mul N).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun τ ↦ by simp [real_inner_comm])) (by simp [real_inner_comm])
  have hMx : DifferentiableWithinAt ℝ (fun τ ↦ Minv τ x) s t :=
    ((ContinuousLinearMap.apply ℝ R2 x).hasFDerivAt.comp_hasFDerivWithinAt t
      hM.hasFDerivWithinAt).differentiableWithinAt
  have hcurve : DifferentiableWithinAt ℝ
      (fun τ ↦ ((τ, N * inner ℝ (ζ τ) x, Minv τ x) : ℝ × ℝ × R2)) s t :=
    differentiableWithinAt_id.prodMk (hin.prodMk hMx)
  have := hV.comp_hasFDerivWithinAt t hcurve.hasFDerivWithinAt
  rw [ContinuousLinearMap.zero_comp] at this
  exact this.hasDerivWithinAt.congr_deriv (by simp)

/-- A function zero up to `t` with zero right derivative at `t` has zero derivative within `[0, ∞)`.
-/
private theorem casc_i_own_hasDerivWithinAt_Ici0_of_sides (g : ℝ → ℝ) (t : ℝ)
    (hl : ∀ τ, τ ≤ t → g τ = 0) (hr : HasDerivWithinAt g 0 (Ici t) t) :
    HasDerivWithinAt g 0 (Ici 0) t := by
  have hleft : HasDerivWithinAt g 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun τ hτ ↦ hl τ hτ)) (hl t le_rfl)
  have hall : HasDerivWithinAt g 0 (Iic t ∪ Ici t) t := hleft.union hr
  rw [Iic_union_Ici] at hall
  exact hall.mono (subset_univ _)

/-- The product `f g` has zero derivative where `g` vanishes with zero derivative and `f` is
differentiable. -/
private theorem casc_i_own_mul_flat {f g : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f s t) (hg : HasDerivWithinAt g 0 s t) (hg0 : g t = 0) :
    HasDerivWithinAt (fun τ ↦ f τ * g τ) 0 s t := by
  have := hf.hasDerivWithinAt.mul hg
  rwa [hg0, mul_zero, mul_zero, add_zero] at this

/-- `φ ∘ c` has zero derivative within `s` at `t` when `φ` is flat at `c t` and `c` is
differentiable. -/
private theorem casc_i_own_comp_flat_time {φ : ℝ × ℝ × R2 → ℝ} {c : ℝ → ℝ × ℝ × R2} {s : Set ℝ}
    {t : ℝ}
    (hc : DifferentiableWithinAt ℝ c s t) (hφ : HasFDerivAt φ (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (c t)) :
    HasDerivWithinAt (fun τ ↦ φ (c τ)) 0 s t := by
  have := hφ.comp_hasFDerivWithinAt t hc.hasFDerivWithinAt
  rw [ContinuousLinearMap.zero_comp] at this
  exact this.hasDerivWithinAt.congr_deriv (by simp)

/-- The Laplacian in natural coordinates is
`N² kappaOf ∂_s² + 2N ∑ metric_k ∂_(a_k) ∂_s + ∑ metric ∂_a ∂_a`. -/
theorem casc_i_own_DeltaNMAt_expand (N : ℝ) (Minv : Mat2) (p : R2) (Ψ : ℝ × ℝ × R2 → ℝ)
    (q : ℝ × ℝ × R2) :
    TwoScale.DeltaNMAt N Minv p Ψ q
      = N ^ 2 * TwoScale.kappaOf Minv p * TwoScale.dS (TwoScale.dS Ψ) q
        + N * (2 * ∑ k : Fin 2, (TwoScale.metricC Minv p) k * TwoScale.dA k (TwoScale.dS Ψ) q)
        + ∑ k : Fin 2, ∑ l : Fin 2,
            (TwoScale.metricC Minv (e l)) k * TwoScale.dA k (TwoScale.dA l Ψ) q := by rfl

/-- Along a differentiable curve, the Laplacian in natural coordinates of a function flat to second
order has zero time derivative. -/
private theorem casc_i_own_DeltaNM_comp_flat_time (N : ℝ) (Ψ : ℝ × ℝ × R2 → ℝ) (kap : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) (Cm : Fin 2 → Fin 2 → ℝ → ℝ) (c : ℝ → ℝ × ℝ × R2) {s : Set ℝ} {t : ℝ}
    (hkap : DifferentiableWithinAt ℝ kap s t) (hcp : ∀ k, DifferentiableWithinAt ℝ (cp k) s t)
    (hCm : ∀ k l, DifferentiableWithinAt ℝ (Cm k l) s t) (hc : DifferentiableWithinAt ℝ c s t)
    (hflat : ∀ u u' : ℝ × ℝ × R2, CascadeClasses.dd u (CascadeClasses.dd u' Ψ) (c t) = 0 ∧
      HasFDerivAt (CascadeClasses.dd u (CascadeClasses.dd u' Ψ)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (c t)) :
    HasDerivWithinAt (fun τ ↦
      N ^ 2 * kap τ * TwoScale.dS (TwoScale.dS Ψ) (c τ)
        + N * (2 * ∑ k : Fin 2, cp k τ * TwoScale.dA k (TwoScale.dS Ψ) (c τ))
        + ∑ k : Fin 2, ∑ l : Fin 2, Cm k l τ * TwoScale.dA k (TwoScale.dA l Ψ) (c τ)) 0 s t := by
  have term : ∀ (f : ℝ → ℝ) (u u' : ℝ × ℝ × R2), DifferentiableWithinAt ℝ f s t →
      HasDerivWithinAt (fun τ ↦ f τ * CascadeClasses.dd u (CascadeClasses.dd u' Ψ) (c τ)) 0 s t :=
    fun f u u' hf ↦ casc_i_own_mul_flat hf (casc_i_own_comp_flat_time hc (hflat u u').2)
      (hflat u u').1
  simp only [TwoScale.dS, TwoScale.dA, Fin.sum_univ_two]
  have h1 := (term kap CascadeClasses.Ltr.s.vec CascadeClasses.Ltr.s.vec hkap).const_mul (N ^ 2)
  have h2 := (((term (cp 0) (CascadeClasses.dirA (e 0)) CascadeClasses.Ltr.s.vec (hcp 0)).add
    (term (cp 1) (CascadeClasses.dirA (e 1)) CascadeClasses.Ltr.s.vec (hcp 1))).const_mul
      2).const_mul N
  have h3 := ((term (Cm 0 0) (CascadeClasses.dirA (e 0)) (CascadeClasses.dirA (e 0)) (hCm 0 0)).add
    (term (Cm 0 1) (CascadeClasses.dirA (e 0)) (CascadeClasses.dirA (e 1)) (hCm 0 1))).add
    ((term (Cm 1 0) (CascadeClasses.dirA (e 1)) (CascadeClasses.dirA (e 0)) (hCm 1 0)).add
    (term (Cm 1 1) (CascadeClasses.dirA (e 1)) (CascadeClasses.dirA (e 1)) (hCm 1 1)))
  have key := (h1.add h2).add h3
  simp only [mul_zero, add_zero] at key
  refine key.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun τ ↦ ?_)) ?_
  · show _ = _; simp only [Pi.add_apply]; ring
  · simp only [Pi.add_apply]; ring

/-- The lifted Laplacian in natural coordinates of a function flat to second order has zero space
derivative. -/
private theorem casc_i_own_DeltaNM_flat_space (N : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2) (Mc : Mat2)
    (p : R2) (Ψ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2)
    (hflat : ∀ u u' : ℝ × ℝ × R2, HasFDerivAt (CascadeClasses.dd u (CascadeClasses.dd u' Ψ))
      (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N * inner ℝ (ζ t) x, Minv t x)) :
    HasFDerivAt (fun y ↦ TwoScale.DeltaNMAt N Mc p Ψ (t, N * inner ℝ (ζ t) y, Minv t y))
      (0 : R2 →L[ℝ] ℝ) x := by
  have term : ∀ (a : ℝ) (u u' : ℝ × ℝ × R2), HasFDerivAt
      (fun y ↦ a * CascadeClasses.dd u (CascadeClasses.dd u' Ψ) (t, N * inner ℝ (ζ t) y, Minv t y))
      (0 : R2 →L[ℝ] ℝ) x := by
    intro a u u'
    have :=
      (casc_i_own_natural_flat_space N ζ Minv (CascadeClasses.dd u (CascadeClasses.dd u' Ψ)) t x
      (hflat u u')).const_mul a
    simpa [CascadeClasses.natural] using this
  simp only [casc_i_own_DeltaNMAt_expand, TwoScale.dS, TwoScale.dA, Fin.sum_univ_two]
  have h1 := term (N ^ 2 * TwoScale.kappaOf Mc p) CascadeClasses.Ltr.s.vec CascadeClasses.Ltr.s.vec
  have h2 :=
    ((term ((TwoScale.metricC Mc p) 0) (CascadeClasses.dirA (e 0)) CascadeClasses.Ltr.s.vec).add
    (term ((TwoScale.metricC Mc p) 1) (CascadeClasses.dirA (e 1)) CascadeClasses.Ltr.s.vec))
  have h3 :=
    ((term ((TwoScale.metricC Mc (e 0)) 0) (CascadeClasses.dirA (e 0))
        (CascadeClasses.dirA (e 0))).add
    (term ((TwoScale.metricC Mc (e 1)) 0) (CascadeClasses.dirA (e 0))
      (CascadeClasses.dirA (e 1)))).add
    ((term ((TwoScale.metricC Mc (e 0)) 1) (CascadeClasses.dirA (e 1))
      (CascadeClasses.dirA (e 0))).add
    (term ((TwoScale.metricC Mc (e 1)) 1) (CascadeClasses.dirA (e 1)) (CascadeClasses.dirA (e 1))))
  have key := (h1.add ((h2.const_mul 2).const_mul N)).add h3
  simp only [add_zero, smul_zero] at key
  refine key.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y ↦ ?_))
  show _ = _
  simp only [Pi.add_apply]

/-- A zero derivative within `[tIn, T*)` at `t` gives one within `[0, ∞)`, when at `t = tIn` the
function vanishes before. -/
private theorem casc_i_own_hasDerivWithinAt_Ici0_of_lifespan {g : ℝ → ℝ} {tIn Tstar t : ℝ}
    (ht : t ∈ Ico tIn Tstar) (hg : HasDerivWithinAt g 0 (Ico tIn Tstar) t)
    (hl : t = tIn → ∀ τ, τ ≤ t → g τ = 0) : HasDerivWithinAt g 0 (Ici 0) t := by
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · have hl' := hl heq.symm
    subst heq
    have hmem : Ico tIn Tstar ∈ 𝓝[Ici tIn] tIn :=
      mem_nhdsWithin.mpr ⟨Iio Tstar, isOpen_Iio, ht.2, fun τ hτ ↦ ⟨hτ.2, hτ.1⟩⟩
    exact casc_i_own_hasDerivWithinAt_Ici0_of_sides g tIn hl' (hg.mono_of_mem_nhdsWithin hmem)
  · have hmem : Ico tIn Tstar ∈ 𝓝 t :=
      mem_nhds_iff.mpr ⟨Ioo tIn Tstar, Ioo_subset_Ico_self, isOpen_Ioo, ⟨hlt, ht.2⟩⟩
    exact (hg.hasDerivAt hmem).hasDerivWithinAt

/-- The lifted point `τ ↦ (τ, N ⟨ζ τ, x⟩, Minv τ x)` is differentiable where `ζ` and `Minv` are. -/
private theorem casc_i_own_lift_differentiableWithinAt (N : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2)
    (x : R2) {s : Set ℝ} {t : ℝ} (hζ : DifferentiableWithinAt ℝ ζ s t)
    (hM : DifferentiableWithinAt ℝ Minv s t) :
    DifferentiableWithinAt ℝ (fun τ ↦ ((τ, N * inner ℝ (ζ τ) x, Minv τ x) : ℝ × ℝ × R2)) s t := by
  have hin : DifferentiableWithinAt ℝ (fun τ ↦ N * inner ℝ (ζ τ) x) s t :=
    ((innerSL ℝ x).hasFDerivAt.comp_hasFDerivWithinAt t hζ.hasFDerivWithinAt
      |>.differentiableWithinAt.const_mul N).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun τ ↦ by simp [real_inner_comm])) (by simp [real_inner_comm])
  have hMx : DifferentiableWithinAt ℝ (fun τ ↦ Minv τ x) s t :=
    ((ContinuousLinearMap.apply ℝ R2 x).hasFDerivAt.comp_hasFDerivWithinAt t
      hM.hasFDerivWithinAt).differentiableWithinAt
  exact differentiableWithinAt_id.prodMk (hin.prodMk hMx)

/-- At a point of `[tIn, T*)` where the summed levels are flat, the layer temperature force equals
the owned temperature residual, both being zero. -/
theorem casc_i_own_c_theta (Nf : ℝ) (ζ : ℝ → R2) (Mi Mm : ℝ → Mat2) (p : R2) (G : ℝ → R2)
    (Θb Ψb : ℝ → R2 → ℝ) (Vs Ps : ℝ × ℝ × R2 → ℝ) {tIn Tstar t : ℝ} {x : R2}
    (ht : t ∈ Ico tIn Tstar)
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ tIn → Vs z = 0)
    (hζ : DifferentiableWithinAt ℝ ζ (Ico tIn Tstar) t)
    (hMi : DifferentiableWithinAt ℝ Mi (Ico tIn Tstar) t)
    (hflatV : HasFDerivAt Vs (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, Nf * inner ℝ (ζ t) x, Mi t x))
    (hflatP : HasFDerivAt Ps (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, Nf * inner ℝ (ζ t) x, Mi t x)) :
    CascadeClasses.natural Nf ζ Mi (Planar.Etheta Nf Mm Mi p G Vs Ps) (t, x)
      = Planar.ownedTheta Θb Ψb (fun τ y ↦ CascadeClasses.natural Nf ζ Mi Vs (τ, y))
          (fun τ y ↦ CascadeClasses.natural Nf ζ Mi Ps (τ, y)) t x := by
  have hL : CascadeClasses.natural Nf ζ Mi (Planar.Etheta Nf Mm Mi p G Vs Ps) (t, x) = 0 :=
    casc_i_own_Etheta_eq_zero Nf Mm Mi p G Vs Ps _ hflatV.fderiv hflatP.fderiv
  have h1 : HasDerivWithinAt (fun τ ↦ CascadeClasses.natural Nf ζ Mi Vs (τ, x)) 0 (Ici 0) t :=
    casc_i_own_hasDerivWithinAt_Ici0_of_lifespan ht
      (casc_i_own_natural_flat_time Nf ζ Mi Vs t x hζ hMi hflatV)
      (fun heq τ hτ ↦ hearly _ (by simpa [heq] using hτ))
  have hR := casc_i_own_ownedTheta_eq_zero Θb Ψb (fun τ y ↦
      CascadeClasses.natural Nf ζ Mi Vs (τ, y))
    (fun τ y ↦ CascadeClasses.natural Nf ζ Mi Ps (τ, y)) t x h1
    (casc_i_own_natural_flat_space Nf ζ Mi Vs t x hflatV)
    (casc_i_own_natural_flat_space Nf ζ Mi Ps t x hflatP)
  rw [hL, hR]

/-- Directional derivatives of a function that vanishes up to `tin` vanish up to `tin`. -/
theorem casc_i_own_dd_early {tin : ℝ} {Φ : ℝ × ℝ × R2 → ℝ}
    (h0 : ∀ y : ℝ × ℝ × R2, y.1 ≤ tin → Φ y = 0) (u : ℝ × ℝ × R2) :
    ∀ y : ℝ × ℝ × R2, y.1 ≤ tin → CascadeClasses.dd u Φ y = 0 := by
  intro y hy
  simp only [CascadeClasses.dd, casc_i_own_fderiv_eq_zero_of_early h0 hy, zero_apply]

/-- The Laplacian in natural coordinates of a function that vanishes up to `tin` vanishes up to
`tin`. -/
private theorem casc_i_own_DeltaNMAt_early {tin : ℝ} {Ψ : ℝ × ℝ × R2 → ℝ}
    (h0 : ∀ y : ℝ × ℝ × R2, y.1 ≤ tin → Ψ y = 0) (N : ℝ) (M : Mat2) (p : R2) :
    ∀ q : ℝ × ℝ × R2, q.1 ≤ tin → TwoScale.DeltaNMAt N M p Ψ q = 0 := by
  intro q hq
  have h2 : ∀ u u', CascadeClasses.dd u (CascadeClasses.dd u' Ψ) q = 0 :=
    fun u u' ↦ casc_i_own_dd_early (casc_i_own_dd_early h0 u') u q hq
  rw [casc_i_own_DeltaNMAt_expand]
  simp only [TwoScale.dS, TwoScale.dA, h2, mul_zero, Finset.sum_const_zero, add_zero]

/-- The lift of a function smooth on the slab is `C²` in space at every time of `(0, T*)`. -/
private theorem casc_i_own_natural_contDiffAt (Nf : ℝ) (ζ : ℝ → R2) (Mi : ℝ → Mat2)
    {Ps : ℝ × ℝ × R2 → ℝ} {Tstar τ : ℝ}
    (hPs : ContDiffOn ℝ ∞ Ps {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < Tstar}) (hτ : 0 < τ ∧ τ < Tstar)
    (y : R2) : ContDiffAt ℝ 2 (fun y' ↦ CascadeClasses.natural Nf ζ Mi Ps (τ, y')) y := by
  have hopen : IsOpen {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < Tstar} :=
    (isOpen_Ioo (a := 0) (b := Tstar)).preimage continuous_fst
  have hA : ContDiff ℝ ∞ (fun y' : R2 ↦ ((τ, Nf * inner ℝ (ζ τ) y', Mi τ y') : ℝ × ℝ × R2)) :=
    contDiff_const.prodMk ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).prodMk
      (Mi τ).contDiff)
  have hP : ContDiffAt ℝ ∞ Ps (τ, Nf * inner ℝ (ζ τ) y, Mi τ y) :=
    hPs.contDiffAt (hopen.mem_nhds hτ)
  exact ((hP.comp y hA.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top))

/-- Given Lemma 2.3 (I3), at a point of `[tIn, T*)` where the stream function is flat to second
order, the layer vorticity residual equals the owned vorticity residual, both being zero. -/
theorem casc_i_own_c_omega (hI3 : TwoScale.LaplacianLiftStatement) (Nf : ℝ) (ζ : ℝ → R2)
    (Mi Mm : ℝ → Mat2) (p : R2) (Θb Ψb : ℝ → R2 → ℝ) (Vs Ps : ℝ × ℝ × R2 → ℝ)
    (kap : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ) (Cm : Fin 2 → Fin 2 → ℝ → ℝ)
    {tIn Tstar t : ℝ} {x : R2} (htin0 : 0 < tIn) (ht : t ∈ Ico tIn Tstar)
    (hPs : ContDiffOn ℝ ∞ Ps {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < Tstar})
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ tIn → Ps z = 0)
    (hzeta : ∀ τ ∈ Ico tIn Tstar, ζ τ = TwoScale.covec (Mi τ) p)
    (hinv : ∀ τ ∈ Ico tIn Tstar, TwoScale.IsTwoSidedInv (Mm τ) (Mi τ))
    (hdet : ∀ τ ∈ Ico tIn Tstar, Mat2.det (Mm τ) = 1)
    (hζ : DifferentiableWithinAt ℝ ζ (Ico tIn Tstar) t)
    (hMi : DifferentiableWithinAt ℝ Mi (Ico tIn Tstar) t)
    (hkapd : DifferentiableWithinAt ℝ kap (Ico tIn Tstar) t)
    (hcpd : ∀ k, DifferentiableWithinAt ℝ (cp k) (Ico tIn Tstar) t)
    (hCmd : ∀ k l, DifferentiableWithinAt ℝ (Cm k l) (Ico tIn Tstar) t)
    (hkap : ∀ τ ∈ Ico tIn Tstar, TwoScale.kappaOf (Mi τ) p = kap τ)
    (hcp : ∀ τ ∈ Ico tIn Tstar, ∀ k, (TwoScale.metricC (Mi τ) p) k = cp k τ)
    (hCm : ∀ τ ∈ Ico tIn Tstar, ∀ k l, (TwoScale.metricC (Mi τ) (e l)) k = Cm k l τ)
    (hreg : ∀ τ ∈ Ico tIn Tstar, ∃ O : Set R2, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 3 (Ψb τ) O)
    (hflatV : HasFDerivAt Vs (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, Nf * inner ℝ (ζ t) x, Mi t x))
    (hflatP : HasFDerivAt Ps (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, Nf * inner ℝ (ζ t) x, Mi t x))
    (hflat2 : ∀ u u' : ℝ × ℝ × R2,
      CascadeClasses.dd u (CascadeClasses.dd u' Ps) (t, Nf * inner ℝ (ζ t) x, Mi t x) = 0 ∧
      HasFDerivAt (CascadeClasses.dd u (CascadeClasses.dd u' Ps)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
        (t, Nf * inner ℝ (ζ t) x, Mi t x))
    (hΔfd : fderiv ℝ (fun q : ℝ × ℝ × R2 ↦ TwoScale.DeltaNMAt Nf (Mi q.1) p Ps q)
      (t, Nf * inner ℝ (ζ t) x, Mi t x) = 0) :
    CascadeClasses.natural Nf ζ Mi (Planar.Eomega Nf Mi p Vs Ps) (t, x)
      = Planar.ownedOmega Θb Ψb (fun τ y ↦ CascadeClasses.natural Nf ζ Mi Vs (τ, y))
          (fun τ y ↦ CascadeClasses.natural Nf ζ Mi Ps (τ, y)) t x := by
  have hslab : IsOpen {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < Tstar} :=
    (isOpen_Ioo (a := 0) (b := Tstar)).preimage continuous_fst
  have htpos : ∀ τ ∈ Ico tIn Tstar, 0 < τ ∧ τ < Tstar := fun τ hτ ↦ ⟨htin0.trans_le hτ.1, hτ.2⟩
  have hL : CascadeClasses.natural Nf ζ Mi (Planar.Eomega Nf Mi p Vs Ps) (t, x) = 0 :=
    casc_i_own_Eomega_eq_zero Nf Mi p Vs Ps _ hflatV.fderiv hflatP.fderiv hΔfd
  set ψ : ℝ → R2 → ℝ := fun τ y ↦ CascadeClasses.natural Nf ζ Mi Ps (τ, y) with hψ
  have hψ0 : ∀ τ, τ ≤ tIn → ∀ y, ψ τ y = 0 := fun τ hτ y ↦ hearly _ hτ
  have hI3' : ∀ τ ∈ Ico tIn Tstar, ∀ y : R2,
      Δ (ψ τ) y = TwoScale.DeltaNMAt Nf (Mi τ) p Ps (τ, Nf * inner ℝ (ζ τ) y, Mi τ y) := by
    intro τ hτ y
    have hfun : ψ τ = fun y' ↦ CascadeClasses.natural Nf (fun _ ↦ TwoScale.covec (Mi τ) p)
        (fun _ ↦ Mi τ) Ps (τ, y') := by
      funext y'; simp [hψ, CascadeClasses.natural, hzeta τ hτ]
    rw [hfun, hzeta τ hτ]
    exact hI3 (Mm τ) (Mi τ) p Nf _ Ps τ y ⟨hinv τ hτ, hdet τ hτ, hslab, htpos τ hτ⟩
      (hPs.of_le (WithTop.coe_le_coe.2 le_top))
  have hadd : ∀ τ ∈ Ico tIn Tstar, ∀ y : R2, (∃ O : Set R2, IsOpen O ∧ y ∈ O ∧
      ContDiffOn ℝ 3 (Ψb τ) O) →
      Δ (fun y' ↦ Ψb τ y' + ψ τ y') y - Δ (Ψb τ) y = Δ (ψ τ) y := by
    intro τ hτ y ⟨O, hO, hyO, hC⟩
    have h1 : ContDiffAt ℝ 2 (Ψb τ) y :=
      (hC.contDiffAt (hO.mem_nhds hyO)).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 2 (ψ τ) y := casc_i_own_natural_contDiffAt Nf ζ Mi hPs (htpos τ hτ) y
    rw [show (fun y' ↦ Ψb τ y' + ψ τ y') = Ψb τ + ψ τ from rfl, h1.laplacian_add h2]
    ring
  set G : ℝ → ℝ := fun τ ↦ TwoScale.DeltaNMAt Nf (Mi τ) p Ps (τ, Nf * inner ℝ (ζ τ) x, Mi τ x)
    with hG
  have hGearly : ∀ τ, τ ≤ tIn → G τ = 0 :=
    fun τ hτ ↦ casc_i_own_DeltaNMAt_early hearly Nf (Mi τ) p _ hτ
  have hgG : ∀ τ ∈ Ico 0 Tstar, Δ (fun y' ↦ Ψb τ y' + ψ τ y') x - Δ (Ψb τ) x = G τ := by
    intro τ hτ
    rcases lt_or_ge τ tIn with hlt | hge
    · have : (fun y' ↦ Ψb τ y' + ψ τ y') = Ψb τ := by
        funext y'; rw [hψ0 τ hlt.le y', add_zero]
      rw [this, sub_self, hGearly τ hlt.le]
    · obtain ⟨O, hO, hxO, hC⟩ := hreg τ ⟨hge, hτ.2⟩
      rw [hadd τ ⟨hge, hτ.2⟩ x ⟨O, hO, hxO, hC⟩, hI3' τ ⟨hge, hτ.2⟩ x]
  have hGI : HasDerivWithinAt G 0 (Ico tIn Tstar) t := by
    have hc := casc_i_own_lift_differentiableWithinAt Nf ζ Mi x hζ hMi
    have hE := casc_i_own_DeltaNM_comp_flat_time Nf Ps kap cp Cm
      (fun τ ↦ ((τ, Nf * inner ℝ (ζ τ) x, Mi τ x) : ℝ × ℝ × R2)) hkapd hcpd hCmd hc hflat2
    refine hE.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin
      (fun τ hτ ↦ ?_)) ?_
    · simp only [hG, casc_i_own_DeltaNMAt_expand, hkap τ hτ, hcp τ hτ, hCm τ hτ]
    · simp only [hG, casc_i_own_DeltaNMAt_expand, hkap t ht, hcp t ht, hCm t ht]
  have hG0 : HasDerivWithinAt G 0 (Ici 0) t :=
    casc_i_own_hasDerivWithinAt_Ici0_of_lifespan ht hGI (fun heq τ hτ ↦ hGearly τ (heq ▸ hτ))
  have hT : Ico 0 Tstar ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio Tstar, isOpen_Iio, ht.2, fun τ hτ ↦ ⟨hτ.2, hτ.1⟩⟩
  have h1 : HasDerivWithinAt (fun τ ↦ Δ (fun y' ↦ Ψb τ y' + ψ τ y') x - Δ (Ψb τ) x) 0
      (Ici 0) t :=
    hG0.congr_of_eventuallyEq (Filter.eventually_of_mem hT (fun τ hτ ↦ hgG τ hτ))
      (hgG t ⟨htin0.le.trans ht.1, ht.2⟩)
  obtain ⟨O, hO, hxO, hC⟩ := hreg t ht
  have h4 : HasFDerivAt (fun y ↦ Δ (fun y' ↦ Ψb t y' + ψ t y') y - Δ (Ψb t) y)
      (0 : R2 →L[ℝ] ℝ) x := by
    have hsp := casc_i_own_DeltaNM_flat_space Nf ζ Mi (Mi t) p Ps t x (fun u u' ↦ (hflat2 u u').2)
    refine hsp.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hxO) (fun y hy ↦ ?_))
    change Δ (fun y' ↦ Ψb t y' + ψ t y') y - Δ (Ψb t) y
      = TwoScale.DeltaNMAt Nf (Mi t) p Ps (t, Nf * inner ℝ (ζ t) y, Mi t y)
    rw [hadd t ht y ⟨O, hO, hy, hC⟩, hI3' t ht y]
  have hR := casc_i_own_ownedOmega_eq_zero Θb Ψb (fun τ y ↦
      CascadeClasses.natural Nf ζ Mi Vs (τ, y))
    ψ t x h1 (casc_i_own_natural_flat_space Nf ζ Mi Vs t x hflatV)
    (casc_i_own_natural_flat_space Nf ζ Mi Ps t x hflatP) h4
  rw [hL, hψ] at *
  exact hR.symm

/-- A function that vanishes for `|a| > ℓ` and at `z` with `|a| ≥ ℓ` has zero derivative at `z`. -/
theorem casc_i_own_fderiv_eq_zero_of_exterior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ell : ℝ} (hell : 0 < ell) {φ : ℝ × ℝ × R2 → F}
    (h0 : ∀ y : ℝ × ℝ × R2, ell < ‖y.2.2‖ → φ y = 0) {z : ℝ × ℝ × R2} (hz0 : φ z = 0)
    (hzl : ell ≤ ‖z.2.2‖) : fderiv ℝ φ z = 0 := by
  by_cases hd : DifferentiableAt ℝ φ z
  swap
  · exact fderiv_zero_of_not_differentiableAt hd
  set a0 : R2 := z.2.2 with ha0
  have ha0pos : 0 < ‖a0‖ := hell.trans_le hzl
  set Lf : (ℝ × ℝ × R2) →L[ℝ] ℝ := (innerSL ℝ a0).comp
    ((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)))
  have hLf_apply : ∀ q : ℝ × ℝ × R2, Lf q = inner ℝ a0 q.2.2 := fun q ↦ rfl
  set H : Set (ℝ × ℝ × R2) := {q | ‖a0‖ ^ 2 < Lf q} with hH
  have hHopen : IsOpen H := isOpen_lt continuous_const Lf.continuous
  have hHconv : Convex ℝ H := convex_halfSpace_gt Lf.toLinearMap.isLinear _
  have hHsub : ∀ q ∈ H, ell < ‖q.2.2‖ := by
    intro q hq
    have h1 : ‖a0‖ ^ 2 < inner ℝ a0 q.2.2 := by simpa [hH, hLf_apply] using hq
    have h2 : inner ℝ a0 q.2.2 ≤ ‖a0‖ * ‖q.2.2‖ := real_inner_le_norm _ _
    have h3 : ‖a0‖ < ‖q.2.2‖ := by nlinarith
    exact hzl.trans_lt h3
  set v : ℝ × ℝ × R2 := ((0 : ℝ), (0 : ℝ), a0)
  have hzH : z ∈ closure H := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ z + (1 / ((n : ℝ) + 1)) • v, fun n ↦ ?_, ?_⟩
    · change ‖a0‖ ^ 2 < Lf (z + (1 / ((n : ℝ) + 1)) • v)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [map_add, map_smul, hLf_apply, hLf_apply, ← ha0, smul_eq_mul]
      simp only [real_inner_self_eq_norm_sq]
      nlinarith [mul_pos hpos (pow_pos ha0pos 2)]
    · have : Filter.Tendsto (fun n : ℕ ↦ z + (1 / ((n : ℝ) + 1)) • v) Filter.atTop
          (𝓝 (z + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v)
      simpa using this
  have hHint : (interior H).Nonempty := by
    rw [hHopen.interior_eq]
    refine ⟨z + v, ?_⟩
    change ‖a0‖ ^ 2 < Lf (z + v)
    rw [map_add, hLf_apply, hLf_apply, ← ha0]
    simp only [real_inner_self_eq_norm_sq]
    nlinarith [pow_pos ha0pos 2]
  have huniq : UniqueDiffWithinAt ℝ H z := uniqueDiffWithinAt_convex hHconv hHint hzH
  have h1 : HasFDerivWithinAt φ (fderiv ℝ φ z) H z := hd.hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt φ (0 : ℝ × ℝ × R2 →L[ℝ] F) H z :=
    (hasFDerivWithinAt_const (0 : F) z H).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq ↦ h0 q (hHsub q hq))) hz0
  exact huniq.eq h1 h2

end AffineCore.Construction.Cascade.CascIOwnedVanishAux
