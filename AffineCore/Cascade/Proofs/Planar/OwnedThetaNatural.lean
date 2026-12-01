/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Proofs.TwoScale.MaterialDerivLift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

import AffineCore.Cascade.Proofs.TwoScale.BracketLift
import AffineCore.Cascade.Proofs.TwoScale.VelocityLift
import PDE.FDeriv.PartialDeriv
public import AffineCore.Design.Statement.Planar

/-!
# Proposition 2.7, temperature part: the owned temperature residual of a layer

On an affine background with temperature `⟪G, y⟫` and velocity `Dp y` (`OwnedData`), the part of the
temperature residual that a lifted layer owns, `ownedTheta`, equals `Etheta` at the natural point:
`∂_T V`, the advection of the background gradient by the layer, `N ⟪ζ^⊥, G⟫ ∂_S Ψ` plus an envelope
term in `Mᵀ G`, and the self-advection bracket `brN N p Ψ V` (`OwnedThetaNaturalStatement.proof`).
The background flow drops out because the time derivative of Lemma 2.3 (I1) already contains it.
-/

public section

noncomputable section

open Real Set InnerProductSpace Filter Topology
open BoussinesqBlowup

namespace AffineCore.Planar

open TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace OwnedThetaNaturalStatement

/-- Expansion of the owned advection: `∇^⊥(F + f) · ∇(Gb + g) - ∇^⊥F · ∇Gb` is the background
velocity on `∇g`, plus the layer velocity on `∇Gb`, plus the layer velocity on `∇g`, written in
coordinates. -/
private theorem advect_expand (F f Gb g : R2 → ℝ) (x : R2)
    (hF : DifferentiableAt ℝ F x)
    (hf : DifferentiableAt ℝ f x) (hGb : DifferentiableAt ℝ Gb x)
    (hg : DifferentiableAt ℝ g x) :
    advect (perpGrad (fun y ↦ F y + f y)) (fun y ↦ Gb y + g y) x - advect (perpGrad F) Gb x
      = ((perpGrad F x) 0 * pd 0 g x + (perpGrad F x) 1 * pd 1 g x)
        + (-(pd 1 f x) * pd 0 Gb x + pd 0 f x * pd 1 Gb x)
        + (-(pd 1 f x) * pd 0 g x + pd 0 f x * pd 1 g x) := by
  unfold advect perpGrad
  rw [pd_add hF hf 0, pd_add hF hf 1, pd_add hGb hg 0,
    pd_add hGb hg 1]
  simp only [(BoussinesqBlowup.e_comb_apply _ _).1, (BoussinesqBlowup.e_comb_apply _ _).2]
  ring

/-- A function equal to `⟪g, y⟫` near `x` has `∂_i` equal to `g_i` at `x`. -/
private theorem pd_of_eventuallyEq_inner (F : R2 → ℝ) (g x : R2) (i : Fin 2)
    (h : ∀ᶠ y in 𝓝 x, F y = inner ℝ g y) : pd i F x = g i := by
  have hd : HasFDerivAt (fun y : R2 ↦ inner ℝ g y) (innerSL ℝ g) x := (innerSL ℝ g).hasFDerivAt
  have he : F =ᶠ[𝓝 x] fun y ↦ inner ℝ g y := h
  unfold pd
  rw [he.fderiv_eq, hd.fderiv]
  simp [e, EuclideanSpace.inner_single_right]

/-- A lift with `C^1` profile on an open set containing the natural point is differentiable at `x`.
-/
private theorem differentiableAt_natural (N : ℝ) (p : R2) (Minv : ℝ → Mat2)
    (U : Set (ℝ × ℝ × R2))
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) (hU : IsOpen U)
    (hz : (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U) (hΦ : ContDiffOn ℝ 1 Φ U) :
    DifferentiableAt ℝ (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (t, y)) x := by
  have hd : DifferentiableAt ℝ Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) :=
    (hΦ.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hfun : (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (t, y))
      = Φ ∘ (fun y : R2 ↦ ((t, N * inner ℝ (covec (Minv t) p) y, Minv t y) : ℝ × ℝ × R2)) :=
    rfl
  rw [hfun]
  exact (hd.hasFDerivAt.comp x
      (TwoScale.MaterialDerivLiftStatement.hasFDerivAt_lift N
        (covec (Minv t) p) (Minv t) t x)).differentiableAt

/-- At a time `t > 0`, the derivative within `[0, ∞)` agrees with the ordinary derivative. -/
private theorem derivWithin_Ici_eq (f : ℝ → ℝ) (c t : ℝ) (ht : 0 < t)
    (h : HasDerivAt f c t) :
    derivWithin f (Ici 0) t = c :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

end OwnedThetaNaturalStatement

open Planar.OwnedThetaNaturalStatement in
/-- Proposition 2.7, temperature part, by Lemma 2.3 (I1), (I2) and (I5)
(`MaterialDerivLiftStatement.proof`, `BracketLiftStatement.proof`,
`VelocityLiftStatement.proof`). Under `OwnedData`, the owned temperature residual of the lifted
layer at `x` equals `Etheta N M M⁻¹ p G V Ψ` at the natural point. -/
theorem OwnedThetaNaturalStatement.proof : OwnedThetaNaturalStatement := by
  intro J Dp M Minv G N p Θb Ψb V Ψ U O t x hD
  obtain ⟨hJ, hJpos, ht, hinv, hdet, htr, hM, hMinv, hG, hO, hx, haff, -, hreg, -, hU, hz, hV,
    hΨ⟩ := hD
  have ht0 : 0 < t := hJpos ht
  have hV1 : ContDiffOn ℝ 1 V U := hV.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ U := hΨ.of_le (by norm_num)
  have hT : TransferData (M t) (Minv t) p N U t x := ⟨hinv t ht, hdet t ht, hU, hz⟩
  have h2 : inner ℝ (perpGrad (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Ψ (t, y)) x)
      (∑ i : Fin 2, pd i (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv V (t, y)) x • e i)
      = brN N p Ψ V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) :=
    BracketLiftStatement.proof (M t) (Minv t) p N U Ψ V t x hT hΨ1 hV1
  have h5 : inner ℝ (perpGrad (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Ψ (t, y)) x)
      (G t)
      = N * inner ℝ (Mat2.perp (covec (Minv t) p)) (G t)
          * dS Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + (-(dA 1 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) * (gTilde (M t) (G t)) 0
            + dA 0 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) * (gTilde (M t) (G t)) 1) :=
    VelocityLiftStatement.proof (M t) (Minv t) p N U (G t) Ψ t x hT hΨ1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ t ht
  have h1 := (MaterialDerivLiftStatement.proof (Metric.ball t ε) M Minv (Dp t) p N U V t x
    (convex_ball t ε) (Metric.mem_ball_self hε) (fun τ hτ ↦ hinv τ (hball hτ)) htr
    hM.hasDerivWithinAt hMinv.hasDerivWithinAt hU hz hV1).hasDerivAt (Metric.ball_mem_nhds t hε)
  have hΘb : DifferentiableAt ℝ (fun τ ↦ Θb τ x) t := by
    have hGi : DifferentiableAt ℝ (fun τ ↦ inner ℝ (G τ) x) t :=
      hG.inner ℝ (differentiableAt_const x)
    refine hGi.congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds ht] with τ hτ
    exact (haff τ hτ x hx).1
  have hF : DifferentiableAt ℝ (Ψb t) x :=
    ((hreg t ht).1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hGb : DifferentiableAt ℝ (Θb t) x := (hreg t ht).2.differentiableAt (hO.mem_nhds hx)
  have hf := differentiableAt_natural N p Minv U Ψ t x hU hz hΨ1
  have hg := differentiableAt_natural N p Minv U V t x hU hz hV1
  have hGrad : ∀ i : Fin 2, pd i (Θb t) x = G t i := by
    intro i
    refine pd_of_eventuallyEq_inner (Θb t) (G t) x i ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    exact (haff t ht y hy).1
  obtain ⟨hu0, hu1⟩ : perpGrad (Ψb t) x 0 = Dp t x 0 ∧ perpGrad (Ψb t) x 1 = Dp t x 1 := by
    rw [(haff t ht x hx).2]
    exact ⟨rfl, rfl⟩
  simp only [ownedTheta, Rtheta, pdt]
  rw [derivWithin_Ici_eq
      (fun τ ↦ Θb τ x + natural N (fun τ' ↦ covec (Minv τ') p) Minv V (τ, x)) _ t ht0
      (hΘb.hasDerivAt.add h1),
    derivWithin_Ici_eq _ _ t ht0 hΘb.hasDerivAt]
  rw [add_sub_add_comm]
  rw [advect_expand (Ψb t) (fun y ↦
      natural N (fun τ' ↦ covec (Minv τ') p) Minv Ψ (t, y))
    (Θb t) (fun y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv V (t, y)) x hF hf hGb hg]
  have hnat : natural N (fun τ' ↦ covec (Minv τ') p) Minv (dT V) (t, x)
      = dT V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := rfl
  have hE : Etheta N M Minv p G V Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
      = dT V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + N * inner ℝ (Mat2.perp (covec (Minv t) p)) (G t)
          * dS Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + (-(dA 1 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) * (gTilde (M t) (G t)) 0
            + dA 0 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) * (gTilde (M t) (G t)) 1)
        + brN N p Ψ V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := rfl
  rw [inner_coord] at h2 h5
  unfold perpGrad at h2 h5
  simp only [Fin.sum_univ_two, (BoussinesqBlowup.e_comb_apply _ _).1,
      (BoussinesqBlowup.e_comb_apply _ _).2] at h2 h5
  rw [hnat, hE]
  simp only [advect]
  rw [hGrad 0, hGrad 1, hu0, hu1]
  linear_combination h2 + h5

end AffineCore.Planar
