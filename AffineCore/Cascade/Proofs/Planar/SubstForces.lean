/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Geometry.Manifold.IsManifold.Basic
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import BoussinesqBlowup.CurlInversion.Basic
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds

/-!
# Proposition 3.3 (b): the residuals and the velocity force

Under `SubstData`, the temperature residual `Rtheta Θ Ψ` is odd, smooth and vanishes outside radius
`R`. The vorticity residual `Romega Θ Ψ` is even, smooth, vanishes outside radius `R` and has mean
zero. So the velocity force `substFu = Rc φ₀ (Romega Θ Ψ)` of Lemma 3.1 (d) is odd, smooth, vanishes
outside radius `R`, has curl `Romega`, and its time derivatives are `Rc` of the time derivatives of
`Romega` (`SubstForcesStatement.proof`).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale Slab PDE

namespace SubstForcesStatement

/-- The advection `u · ∇g` of a smooth family by a smooth velocity family is smooth on the slab. -/
private theorem b33_contDiffOn_advect_family {S : Set ℝ} (hS : IsTimeSlab S) {u : ℝ → R2 → R2}
    {g : ℝ → R2 → ℝ} (hu : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (u z.1 z.2) j) (S ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (u z.1) (g z.1) z.2) (S ×ˢ univ) := by
  change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
    (u z.1 z.2) 0 * pd 0 (g z.1) z.2 + (u z.1 z.2) 1 * pd 1 (g z.1) z.2) (S ×ˢ univ)
  exact ((hu 0).mul (Planar.SubstPressureStatement.contDiffOn_pd hS hg 0)).add
      ((hu 1).mul (Planar.SubstPressureStatement.contDiffOn_pd hS hg 1))

/-- Each coordinate of a smooth vector field is smooth. -/
private theorem b33_apply_contDiff {u : R2 → R2} (hu : ContDiff ℝ ∞ u) (j : Fin 2) :
    ContDiff ℝ ∞ (fun y ↦ (u y) j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu

/-- For a smooth divergence-free `u` and smooth compactly supported `g`, the integral of `u · ∇g`
vanishes. This gives the vorticity residual mean zero. -/
private theorem b33_integral_advect_eq_zero {u : R2 → R2} {g : R2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hdiv : ∀ x, div2 u x = 0) :
    ∫ x, advect u g x = 0 := by
  have hs : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y ↦ (u y) j * g y) :=
    fun j ↦ (b33_apply_contDiff hu j).mul hg
  have hcs : ∀ j : Fin 2, HasCompactSupport (fun y ↦ (u y) j * g y) := fun j ↦ hc.mul_left
  have key : ∀ x, advect u g x
      = pd 0 (fun y ↦ (u y) 0 * g y) x + pd 1 (fun y ↦ (u y) 1 * g y) x := by
    intro x
    rw [pd_mul ((b33_apply_contDiff hu 0).differentiable (by simp) x)
        (hg.differentiable (by simp) x),
      pd_mul ((b33_apply_contDiff hu 1).differentiable (by simp) x) (hg.differentiable (by simp) x)]
    have hd : pd 0 (fun y ↦ (u y) 0) x + pd 1 (fun y ↦ (u y) 1) x = 0 := hdiv x
    unfold advect
    linear_combination (-(g x)) * hd
  have hint : ∀ j : Fin 2, Integrable (fun x ↦ pd j (fun y ↦ (u y) j * g y) x) :=
    fun j ↦ (contDiff_top_partialDeriv (i := j) (hs j)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hcs j) j)
  rw [show (fun x ↦ advect u g x) = fun x ↦
      pd 0 (fun y ↦ (u y) 0 * g y) x + pd 1 (fun y ↦ (u y) 1 * g y) x from funext key,
    integral_add (hint 0) (hint 1), integral_pd_eq_zero (hs 0) (by simp) (hcs 0) 0,
    integral_pd_eq_zero (hs 1) (by simp) (hcs 1) 1, add_zero]

/-- From Lemma 3.1 (e): every iterated time derivative of `Rc φ₀ E` is `Rc φ₀` of the same time
derivative of `E`, for `E` smooth on the slab and vanishing outside radius `R`. -/
private theorem b33_iterate_pdt_Rc (h31e : RotatedBogovskiiTimeStatement) {φ₀ : R2 → ℝ}
    (hφ : IsUnitBump φ₀) {S : Set ℝ}
    (hS : IsTimeSlab S) {R : ℝ} (hR : 0 < R) {E : ℝ → R2 → ℝ}
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ))
    (hE0 : ∀ τ ∈ S, ∀ y : R2, R ≤ ‖y‖ → E τ y = 0) (i : Fin 2) :
    ∀ a : ℕ, ∀ t ∈ S, ∀ x : R2,
      (pdt^[a]) (fun τ y ↦ (Rc φ₀ (E τ) y) i) t x = (Rc φ₀ ((pdt^[a]) E t) x) i := by
  intro a
  induction a with
  | zero => intro t _ x; simp only [Function.iterate_zero, id_eq]
  | succ a ih =>
    intro t ht x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦ (Rc φ₀ ((pdt^[a]) E τ) y) i)
        (fun τ hτ ↦ ih τ hτ x) ht]
    have hEa : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ (pdt^[a]) E z.1 z.2) (S ×ˢ univ) :=
      (Planar.SubstNormBoundsStatement.e33_pdt_iterate_contDiffOn hS hE a).of_le
        (by exact_mod_cast le_top)
    have hEa0 : ∀ τ ∈ S, ∀ y : R2, R < ‖y‖ → (pdt^[a]) E τ y = 0 :=
      fun τ hτ y hy ↦ Planar.SubstNormBoundsStatement.e33_pdt_iterate_vanish hS
        (fun σ hσ ↦ hE0 σ hσ y hy.le) a τ hτ
    exact (h31e φ₀ hφ S 1 R ((pdt^[a]) E) hS hR hEa hEa0).2.1 le_rfl t ht x i

end SubstForcesStatement

/-- Proposition 3.3 (b), from Lemma 3.1 (d) and (e). Under `SubstData`, the residuals `Rtheta` and
`Romega` have the parity, smoothness and support of the data, `Romega` has mean zero, and the
velocity force `substFu φ₀ Θ Ψ` is odd, smooth, zero outside radius `R`, has curl `Romega`, and
commutes with time derivatives. -/
theorem SubstForcesStatement.proof (h31d : RotatedBogovskiiStatement)
    (h31e : RotatedBogovskiiTimeStatement) : SubstForcesStatement := by
  intro S φ₀ Θ Ψ R hD
  obtain ⟨hS, hφ, hΘ, hΨ, hΘodd, hΨev, hR, hsupp⟩ := hD
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  have hΘt : ∀ t ∈ S, ContDiff ℝ ∞ (Θ t) := fun t ht ↦ slice_contDiff hΘ ht
  have hΨt : ∀ t ∈ S, ContDiff ℝ ∞ (Ψ t) := fun t ht ↦ slice_contDiff hΨ ht
  have hpdΘ : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd j (Θ z.1) z.2) (S ×ˢ univ) :=
    fun j ↦ Planar.SubstPressureStatement.contDiffOn_pd hS hΘ j
  have hU : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (perpGrad (Ψ z.1) z.2) j) (S ×ˢ univ) :=
    fun j ↦ perpGrad_slice_contDiffOn_apply_of_le hS hΨ le_rfl j
  have hω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Δ (Ψ z.1) z.2) (S ×ˢ univ) :=
    laplacian_slice_contDiffOn hS hΨ
  have hωt : ∀ t ∈ S, ContDiff ℝ ∞ (fun y ↦ Δ (Ψ t) y) :=
    fun t ht ↦ slice_contDiff (g := fun τ y ↦ Δ (Ψ τ) y) hω ht
  have hpdtΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt Θ z.1 z.2) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.contDiffOn_pdt hS hΘ
  have hpdtΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt Ψ z.1 z.2) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.contDiffOn_pdt hS hΨ
  have hpdtω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ Δ (Ψ τ) y) z.1 z.2) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.contDiffOn_pdt hS (g := fun τ y ↦ Δ (Ψ τ) y) hω
  have hRθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Rtheta Θ Ψ z.1 z.2) (S ×ˢ univ) := by
    change ContDiffOn ℝ ∞
      (fun z : ℝ × R2 ↦ pdt Θ z.1 z.2 + advect (perpGrad (Ψ z.1)) (Θ z.1) z.2) (S ×ˢ univ)
    exact hpdtΘ.add (Planar.SubstForcesStatement.b33_contDiffOn_advect_family hS
      (u := fun τ y ↦ perpGrad (Ψ τ) y) hU hΘ)
  have hE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Romega Θ Ψ z.1 z.2) (S ×ˢ univ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ Δ (Ψ τ) y) z.1 z.2
      + advect (perpGrad (Ψ z.1)) (fun y ↦ Δ (Ψ z.1) y) z.2 - pd 0 (Θ z.1) z.2) (S ×ˢ univ)
    exact (hpdtω.add (Planar.SubstForcesStatement.b33_contDiffOn_advect_family hS
      (u := fun τ y ↦ perpGrad (Ψ τ) y) (g := fun τ y ↦ Δ (Ψ τ) y) hU hω)).sub (hpdΘ 0)
  have hEt : ∀ t ∈ S, ContDiff ℝ ∞ (Romega Θ Ψ t) :=
    fun t ht ↦ slice_contDiff (g := Romega Θ Ψ) hE ht
  have hpdΨodd : ∀ t ∈ S, ∀ (j : Fin 2) (x : R2), pd j (Ψ t) (-x) = -pd j (Ψ t) x :=
    fun t ht j x ↦ CurlInversion.pd_neg_of_even (hΨev t ht) j x
  have hpdΘev : ∀ t ∈ S, ∀ (j : Fin 2) (x : R2), pd j (Θ t) (-x) = pd j (Θ t) x :=
    fun t ht j x ↦ CurlInversion.pd_neg_of_odd (hΘodd t ht) j x
  have hUodd : ∀ t ∈ S, ∀ x : R2, perpGrad (Ψ t) (-x) = -perpGrad (Ψ t) x := by
    intro t ht x
    simp only [perpGrad, hpdΨodd t ht]
    module
  have hωev : EvenOn S (fun τ y ↦ Δ (Ψ τ) y) :=
    fun t ht x ↦ laplacian_even (hΨt t ht) ENat.LEInfty.out (hΨev t ht) x
  have hpdωodd : ∀ t ∈ S, ∀ (j : Fin 2) (x : R2),
      pd j (fun y ↦ Δ (Ψ t) y) (-x) = -pd j (fun y ↦ Δ (Ψ t) y) x :=
    fun t ht j x ↦ CurlInversion.pd_neg_of_even (hωev t ht) j x
  have hRθodd : OddOn S (Rtheta Θ Ψ) := by
    intro t ht x
    change pdt Θ t (-x) + advect (perpGrad (Ψ t)) (Θ t) (-x)
      = -(pdt Θ t x + advect (perpGrad (Ψ t)) (Θ t) x)
    rw [pdt_of_oddOn hS hΘodd ht x, advect, advect, hUodd t ht x,
      hpdΘev t ht 0 x, hpdΘev t ht 1 x]
    simp only [PiLp.neg_apply]
    ring
  have hEev : EvenOn S (Romega Θ Ψ) := by
    intro t ht x
    change pdt (fun τ y ↦ Δ (Ψ τ) y) t (-x) + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) (-x)
        - pd 0 (Θ t) (-x)
      = pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x
        - pd 0 (Θ t) x
    rw [pdt_of_evenOn hS hωev ht x, advect, advect, hUodd t ht x,
      hpdωodd t ht 0 x, hpdωodd t ht 1 x, hpdΘev t ht 0 x]
    simp only [PiLp.neg_apply]
    ring
  have hΘ0 : ∀ t ∈ S, ∀ y : R2, R ≤ ‖y‖ → Θ t y = 0 := fun t ht y hy ↦ (hsupp t ht y hy).1
  have hΨ0 : ∀ t ∈ S, ∀ y : R2, R ≤ ‖y‖ → Ψ t y = 0 := fun t ht y hy ↦ (hsupp t ht y hy).2
  have hpdΨ0 : ∀ t ∈ S, ∀ (j : Fin 2) (y : R2), R ≤ ‖y‖ → pd j (Ψ t) y = 0 :=
    fun t ht j y hy ↦ pd_vanish (hΨt t ht) (by simp) hR0 (hΨ0 t ht) j y hy
  have hpdΘ0 : ∀ t ∈ S, ∀ (j : Fin 2) (y : R2), R ≤ ‖y‖ → pd j (Θ t) y = 0 :=
    fun t ht j y hy ↦ pd_vanish (hΘt t ht) (by simp) hR0 (hΘ0 t ht) j y hy
  have hω0 : ∀ t ∈ S, ∀ y : R2, R ≤ ‖y‖ → Δ (Ψ t) y = 0 := by
    intro t ht y hy
    rw [biotSavart_curl_aux _ (hΨt t ht) y,
      pd_vanish (g := pd 0 (Ψ t)) (contDiff_top_partialDeriv (hΨt t ht)) (by simp) hR0
        (hpdΨ0 t ht 0) 0 y hy,
      pd_vanish (g := pd 1 (Ψ t)) (contDiff_top_partialDeriv (hΨt t ht)) (by simp) hR0
        (hpdΨ0 t ht 1) 1 y hy,
      add_zero]
  have hU0 : ∀ t ∈ S, ∀ y : R2, R ≤ ‖y‖ → perpGrad (Ψ t) y = 0 := by
    intro t ht y hy
    simp only [perpGrad, hpdΨ0 t ht 0 y hy, hpdΨ0 t ht 1 y hy]
    simp
  have hRθ0 : ∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Rtheta Θ Ψ t x = 0 := by
    intro t ht x hx
    change pdt Θ t x + advect (perpGrad (Ψ t)) (Θ t) x = 0
    rw [Planar.SubstPressureStatement.pdt_eq_zero hS (fun τ hτ ↦ hΘ0 τ hτ x hx) ht,
        advect, hU0 t ht x hx]
    simp
  have hE0 : ∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Romega Θ Ψ t x = 0 := by
    intro t ht x hx
    change pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x
      - pd 0 (Θ t) x = 0
    rw [Planar.SubstPressureStatement.pdt_eq_zero hS (fun τ hτ ↦ hω0 τ hτ x hx) ht,
        advect, hU0 t ht x hx,
      hpdΘ0 t ht 0 x hx]
    simp
  have hE0' : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → Romega Θ Ψ t x = 0 :=
    fun t ht x hx ↦ hE0 t ht x hx.le
  have hEint : ∀ t ∈ S, ∫ x, Romega Θ Ψ t x = 0 := by
    intro t ht
    have hA : ∀ x, pdt (fun τ y ↦ Δ (Ψ τ) y) t x = Δ (pdt Ψ t) x :=
      fun x ↦ pdt_laplacian_comm hS hΨ (WithTop.coe_le_coe.mpr le_top) ht x
    have hAfun : pdt (fun τ y ↦ Δ (Ψ τ) y) t = fun x ↦ Δ (pdt Ψ t) x := funext hA
    have hpdtΨt : ContDiff ℝ ∞ (pdt Ψ t) := slice_contDiff (g := pdt Ψ) hpdtΨ ht
    have hpdtΨc : HasCompactSupport (pdt Ψ t) :=
      hasCompactSupport_of_vanish (R := R)
        (fun y hy ↦ Planar.SubstPressureStatement.pdt_eq_zero hS (fun τ hτ ↦ hΨ0 τ hτ y hy) ht)
    have hΔpdt : ContDiff ℝ ∞ (fun y ↦ Δ (pdt Ψ t) y) :=
      slice_contDiff (g := fun τ y ↦ Δ (pdt Ψ τ) y)
        (laplacian_slice_contDiffOn hS hpdtΨ) ht
    have hIA : Integrable (fun x ↦ pdt (fun τ y ↦ Δ (Ψ τ) y) t x) := by
      rw [show (fun x ↦ pdt (fun τ y ↦ Δ (Ψ τ) y) t x) = fun x ↦ Δ (pdt Ψ t) x from funext hA]
      exact hΔpdt.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (R := R) (fun y hy ↦ by
          rw [← hA]
          exact Planar.SubstPressureStatement.pdt_eq_zero hS (fun τ hτ ↦ hω0 τ hτ y hy) ht))
    have hadv : ContDiff ℝ ∞ (advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y)) :=
      slice_contDiff
        (g := fun τ y ↦ advect (perpGrad (Ψ τ)) (fun y ↦ Δ (Ψ τ) y) y)
        (Planar.SubstForcesStatement.b33_contDiffOn_advect_family hS
          (u := fun τ y ↦ perpGrad (Ψ τ) y)
          (g := fun τ y ↦ Δ (Ψ τ) y) hU hω) ht
    have hIB : Integrable (fun x ↦ advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x) :=
      hadv.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (R := R) (fun y hy ↦ by
          rw [advect, hU0 t ht y hy]; simp))
    have hIC : Integrable (fun x ↦ pd 0 (Θ t) x) :=
      (contDiff_top_partialDeriv (i := 0) (hΘt t ht)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.partialDeriv (hasCompactSupport_of_vanish (hΘ0 t ht)) 0)
    have hIAB : Integrable (fun x ↦ pdt (fun τ y ↦ Δ (Ψ τ) y) t x
        + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x) := hIA.add hIB
    change ∫ x, (pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x
      - pd 0 (Θ t) x) = 0
    rw [integral_sub hIAB hIC, integral_add hIA hIB, hAfun,
      integral_laplacian_eq_zero hpdtΨt ENat.LEInfty.out hpdtΨc,
      Planar.SubstForcesStatement.b33_integral_advect_eq_zero (contDiff_perpGrad (hΨt t ht))
        (hωt t ht) (hasCompactSupport_of_vanish (hω0 t ht))
        (div2_perpGrad (hΨt t ht) ENat.LEInfty.out),
      integral_pd_eq_zero (hΘt t ht) (by simp)
        (hasCompactSupport_of_vanish (hΘ0 t ht)) 0]
    simp
  have hD : ∀ t ∈ S, (∀ x : R2, Rc φ₀ (Romega Θ Ψ t) (-x) = -Rc φ₀ (Romega Θ Ψ t) x) ∧
      (1 ≤ 1 → ∀ x : R2, curl2 (Rc φ₀ (Romega Θ Ψ t)) x = Romega Θ Ψ t x) ∧
      (∀ x : R2, max R (1 / 2) < ‖x‖ → Rc φ₀ (Romega Θ Ψ t) x = 0) ∧
      (∀ j : Fin 2, cnorm 1 (fun x ↦ (Rc φ₀ (Romega Θ Ψ t) x) j)
        ≤ CkR φ₀ 1 R * cnorm 1 (Romega Θ Ψ t)) :=
    fun t ht ↦ h31d φ₀ hφ 1 R (Romega Θ Ψ t) hR0 ((hEt t ht).of_le (by exact_mod_cast le_top))
      (hE0' t ht) (hEev t ht) (hEint t ht)
  refine ⟨hRθodd, hRθ, hRθ0, hEev, hE, hE0, hEint, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (hD t ht).1 x
  · intro i
    rw [contDiffOn_infty]
    intro k
    exact (h31e φ₀ hφ S k R (Romega Θ Ψ) hS hR0 (hE.of_le (by exact_mod_cast le_top)) hE0').1 i
  · intro t ht x hx
    exact (hD t ht).2.2.1 x (by rwa [max_eq_left hR])
  · intro t ht x
    exact (hD t ht).2.1 le_rfl x
  · intro a i t ht x
    exact Planar.SubstForcesStatement.b33_iterate_pdt_Rc h31e hφ hS hR0 hE hE0 i a t ht x

end AffineCore.Planar
