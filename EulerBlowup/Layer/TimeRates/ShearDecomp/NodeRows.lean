/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.NodePieces

public import EulerBlowup.Layer.TimeRates.NodeColumnA
import CAS.CEGA

/-!
# Node rows of the shear decomposition

`shearDecomp_node_rows_ring` gives the node rows of the shear decomposition on the ring. Column `b`
of the gradient at the node of the local velocity `vKRing` of a harmonic, minus the plane wave
shear `g(0) cos ϑ shear(N ∇X(0))`, is written in real form with `cos ϑ` and `sin ϑ`
(`shearDecomp_node_rows_ring_s_pot_3_aux_entries`, `shearDecomp_node_rows_ring_s_pot_3_aux_entry`),
and the bounds on its terms add into one constant
(`shearDecomp_node_rows_ring_s_pot_3_aux_absorb`). At an admissible node the distance to the axis
is at least `r₀ / 2`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- At an admissible node the distance to the axis is at least `r₀ / 2`. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_rc (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) :
    rg.r₀ / 2 ≤ rg.radN xc 0 := by
  have hr := rg.r₀_pos
  have hRr := rg.R₀_le
  have h2 : |xc 1| ≤ ‖xc‖ := by
    have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
  have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have hxc1 := abs_le.mp (h2.trans h3)
  have e1 : rg.radN xc 0 = (rg.r₀ + xc 1) + 0 := by
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    simp
  rw [e1]
  linarith

/-- Column `b` of the gradient at the node of the local velocity `vKRing` of a harmonic, minus the
plane wave shear `g(0) cos ϑ shear(N ∇X(0))`, written through the truncated amplitude `ARing` and
its first and second derivatives at the node, the phase Hessian, and the curvature term
`r⁻¹ vKRing(0)`. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_entries (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ)
    (ϑ : ℝ) (b : Fin 2) :
    fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 (e b) -
      ((g 0 * Real.cos ϑ) • Layer.shearCLM (N • Layer.gradV X 0)) (e b) =
      -((rg.radN xc 0)⁻¹ •
        (Layer.perp (∑ a : Fin 2, (Complex.exp (Complex.I * ϑ) *
            (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
              Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
                (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ) +
                (((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ)) : ℂ) *
                Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
              Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
                (ARing rg xc N (Layer.phiL l X) g K) 0 -
              ((ARing rg xc N (Layer.phiL l X) g K) 0 - (aRing rg xc N (Layer.phiL l X) g 0) 0) *
                (((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ)) : ℂ) *
                (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ))).re • e a) +
          ((e 1 : R2) b) • vKRing rg xc N (Layer.phiL l X) ϑ g K 0)) := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing _ _ _ _ _ h.hx
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hgradnorm : ‖Layer.gradV X 0‖ = gradSize X 0 := by
    unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξpos : 0 < ‖Layer.gradV X 0‖ := hc0.trans_le (by rw [hgradnorm]; exact h.hx.grad_lower)
  have hηn : ‖((l : ℝ) • (N • Layer.gradV X 0))‖ = l * N * ‖Layer.gradV X 0‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
        abs_of_pos hN0, mul_assoc]
  have hηsq : N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 =
      ‖((l : ℝ) • (N • Layer.gradV X 0))‖ ^ 2 := by
    have hpdφ : ∀ i, pd i (Layer.phiL l X) 0 = l * pd i X 0 := by
      intro i; unfold pd Layer.phiL; rw [fderiv_const_mul (hXd 0)]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Layer.smul_smul_gradV_apply,
        Layer.smul_smul_gradV_apply]
    unfold Layer.gradSq; rw [hpdφ, hpdφ]; ring
  have ha0 : (aRing rg xc N (Layer.phiL l X) g 0) 0 =
      (((rg.radN xc 0 * g 0 / ‖((l : ℝ) • (N • Layer.gradV X 0))‖ ^ 2 : ℝ)) : ℂ) := by
    change ((rg.radN xc 0 * g 0 : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ) = _
    rw [hηsq]; push_cast; ring
  have hηa : ∀ a, ((l : ℝ) • (N • Layer.gradV X 0)) a = l * (N * Layer.gradV X 0 a) := fun a ↦ by
    simp [PiLp.smul_apply, smul_eq_mul]
  have hH : ∀ a : Fin 2, pd a (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 =
      (Complex.exp (Complex.I * ϑ) *
          (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
            Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
              (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ) +
              (((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ)) : ℂ) *
              Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
            Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
              (ARing rg xc N (Layer.phiL l X) g K) 0 -
            ((ARing rg xc N (Layer.phiL l X) g K) 0 - (aRing rg xc N (Layer.phiL l X) g 0) 0) *
              (((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ)) : ℂ) *
              (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ))).re -
        Real.cos ϑ * (rg.radN xc 0 * g 0 / ‖((l : ℝ) • (N • Layer.gradV X 0))‖ ^ 2 *
          (((l : ℝ) • (N • Layer.gradV X 0)) a * ((l : ℝ) • (N • Layer.gradV X 0)) b)) := by
    intro a
    rw [pd_pd_PsiK_ring_zero rg xc hxc X M γ CX ℓ' h N hN l g hg hsupp K ϑ a b,
      ← Layer.re_exp_I_mul_ofReal, ← Complex.sub_re, ← mul_sub, ha0]
    congr 2
    push_cast
    ring
  rw [fderiv_vK_ring_zero_apply rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ b]
  have hrc0 : rg.radN xc 0 ≠ 0 := by
    have h1 := shearDecomp_node_rows_ring_s_pot_3_aux_rc rg xc hxc
    have h2 := rg.r₀_pos
    exact (show (0 : ℝ) < rg.radN xc 0 by linarith).ne'
  have hG0 : ‖Layer.gradV X 0‖ ≠ 0 := hξpos.ne'
  generalize hW0 :
      (Complex.exp (Complex.I * ϑ) *
        (Layer.pdC 0 (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
      Complex.I * (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 *
        (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ) +
        (((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ)) : ℂ) *
        Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
      Complex.I * ((((l : ℝ) * N * pd 0 (pd b X) 0 : ℝ)) : ℂ) *
        (ARing rg xc N (Layer.phiL l X) g K) 0 -
      ((ARing rg xc N (Layer.phiL l X) g K) 0 - (aRing rg xc N (Layer.phiL l X) g 0) 0) *
        (((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ)) : ℂ) *
        (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ))).re = W0 at hH ⊢
  generalize hW1 :
      (Complex.exp (Complex.I * ϑ) *
        (Layer.pdC 1 (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
      Complex.I * (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0 *
        (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ) +
        (((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ)) : ℂ) *
        Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
      Complex.I * ((((l : ℝ) * N * pd 1 (pd b X) 0 : ℝ)) : ℂ) *
        (ARing rg xc N (Layer.phiL l X) g K) 0 -
      ((ARing rg xc N (Layer.phiL l X) g K) 0 - (aRing rg xc N (Layer.phiL l X) g 0) 0) *
        (((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ)) : ℂ) *
        (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ))).re = W1 at hH ⊢
  generalize hV : vKRing rg xc N (Layer.phiL l X) ϑ g K 0 = V
  rw [hηn] at hH
  ext i
  fin_cases b <;> fin_cases i <;>
  · simp only [Fin.sum_univ_two, Fin.isValue, hH, hηa, Layer.perp, Layer.shearCLM, e,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        PiLp.single_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos hN0, show ((0 : Fin 2) = 1) = False by decide,
        show ((1 : Fin 2) = 0) = False by decide,
      ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
    field_simp
    ring

/-- The real part of `e^{iϑ}` times the combination of complex numbers met in
`shearDecomp_node_rows_ring_s_pot_3_aux_entries`, in terms of `cos ϑ`, `sin ϑ` and real and
imaginary parts. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_reW (ϑ : ℝ) (A B C D₀ D : ℂ) (ηa ηb Q : ℝ) :
    (Complex.exp (Complex.I * ϑ) * (A + Complex.I * (B * (ηb : ℂ) + (ηa : ℂ) * C) +
      Complex.I * (Q : ℂ) * D₀ -
        D * (ηa : ℂ) * (ηb : ℂ))).re =
      Real.cos ϑ * (A.re - ηb * B.im - ηa * C.im - Q * D₀.im - ηa * ηb * D.re) -
        Real.sin ϑ * (A.im + ηb * B.re + ηa * C.re + Q * D₀.re - ηa * ηb * D.im) := by
  have hre : (Complex.exp (Complex.I * ϑ)).re = Real.cos ϑ := by rw [Complex.exp_re]; simp
  have him : (Complex.exp (Complex.I * ϑ)).im = Real.sin ϑ := by rw [Complex.exp_im]; simp
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him]
  ring

/-- The real part of `e^{iϑ} (B + i D₀ ηa)` in terms of `cos ϑ`, `sin ϑ` and real and imaginary
parts. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_reU (ϑ : ℝ) (B D₀ : ℂ) (ηa : ℝ) :
    (Complex.exp (Complex.I * ϑ) * (B + Complex.I * D₀ * (ηa : ℂ))).re =
      Real.cos ϑ * (B.re - ηa * D₀.im) - Real.sin ϑ * (B.im + ηa * D₀.re) := by
  have hre : (Complex.exp (Complex.I * ϑ)).re = Real.cos ϑ := by rw [Complex.exp_re]; simp
  have him : (Complex.exp (Complex.I * ϑ)).im = Real.sin ϑ := by rw [Complex.exp_im]; simp
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him]
  ring

/-- The column formula of `shearDecomp_node_rows_ring_s_pot_3_aux_entries` in real form, with
`cos ϑ` and `sin ϑ` against the real and imaginary parts of the amplitude terms. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_entry (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ)
    (ϑ : ℝ) (b : Fin 2) :
    (fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 - (g 0 * Real.cos ϑ) •
      Layer.shearCLM (N • Layer.gradV X 0)) (e b) =
      Layer.perp (∑ a : Fin 2,
        (-(rg.radN xc 0)⁻¹ * (Real.cos ϑ *
          ((Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0).re -
            ((l : ℝ) • (N • Layer.gradV X 0)) b *
              (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0).im -
            ((l : ℝ) • (N • Layer.gradV X 0)) a *
              (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0).im -
            ((l : ℝ) * N * pd a (pd b X) 0) * ((ARing rg xc N (Layer.phiL l X) g K) 0).im -
              ((l : ℝ) • (N • Layer.gradV X 0)) a * ((l : ℝ) • (N • Layer.gradV X 0)) b *
              ((ARing rg xc N (Layer.phiL l X) g K) 0 -
                (aRing rg xc N (Layer.phiL l X) g 0) 0).re) -
          Real.sin ϑ * ((Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0).im +
            ((l : ℝ) • (N • Layer.gradV X 0)) b *
              (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0).re +
            ((l : ℝ) • (N • Layer.gradV X 0)) a *
              (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0).re +
            ((l : ℝ) * N * pd a (pd b X) 0) * ((ARing rg xc N (Layer.phiL l X) g K) 0).re -
              ((l : ℝ) • (N • Layer.gradV X 0)) a * ((l : ℝ) • (N • Layer.gradV X 0)) b *
              ((ARing rg xc N (Layer.phiL l X) g K) 0 -
                (aRing rg xc N (Layer.phiL l X) g 0) 0).im)) +
        (e 1 : R2) b * (rg.radN xc 0)⁻¹ ^ 2 *
          (Real.cos ϑ * ((Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0).re -
            ((l : ℝ) • (N • Layer.gradV X 0)) a * ((ARing rg xc N (Layer.phiL l X) g K) 0).im) -
          Real.sin ϑ * ((Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0).im +
            ((l : ℝ) • (N • Layer.gradV X 0)) a * ((ARing rg xc N (Layer.phiL l X) g K) 0).re))) •
          e a) := by
  rw [sub_apply,
    shearDecomp_node_rows_ring_s_pot_3_aux_entries rg xc hxc X M γ CX ℓ' h N hN l hl g
      hg hsupp K ϑ b,
    vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ]
  simp only [Fin.sum_univ_two, shearDecomp_node_rows_ring_s_pot_3_aux_reW, Fin.isValue]
  rw [show Complex.exp (Complex.I * ϑ) * (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
      Complex.I * (ARing rg xc N (Layer.phiL l X) g K) 0 *
      (((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * ϑ) * (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * (ARing rg xc N (Layer.phiL l X) g K) 0 *
        (((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ)) : ℂ)) from rfl,
    shearDecomp_node_rows_ring_s_pot_3_aux_reU, shearDecomp_node_rows_ring_s_pot_3_aux_reU]
  ext i
  fin_cases i <;>
  · simp only [Layer.perp, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, e,
      PiLp.single_apply,
      show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 0) = False by decide,
      ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
    ring

/-- The arithmetic that adds the bounds on the terms of the column formula into one constant times
`18 c ^ 13 (9 r₀ / 8 + 1) Lc ν env γ ^ 3 MX P G ^ 2 / N`. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_absorb
    {c N γ MX P ν env l G S0 Θ Ssum S' E EQ r0 Lc : ℝ} {K : ℕ}
    (hc : 2 ≤ c) (hN : 1 ≤ N) (hγ : 1 ≤ γ) (hMX : 1 ≤ MX) (hP : 1 ≤ P) (hν : 0 ≤ ν)
    (henv : 0 ≤ env) (hl : 1 ≤ l)
    (hr0 : 0 < r0) (hLc : 0 ≤ Lc) (hG : 1 ≤ G) (hΘ0 : 0 ≤ Θ)
    (hS0 : S0 ≤ 18 * c ^ 13 * (9 * r0 / 8 + 1) * Lc * ν * env / (N ^ 2 * l))
    (hSsum0 : 0 ≤ Ssum) (hSsum : Ssum ≤ ((K : ℝ) + 1) * S0) (hS'0 : 0 ≤ S')
    (hS' : S' ≤ (K : ℝ) * S0 * Θ)
    (hΘ : Θ ≤ 120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l))
    (hE0 : 0 ≤ E) (hE : E ≤ l * N * γ) (hEQ : EQ ≤ l * N * γ * (2 * MX * P)) :
    3 * c ^ 6 * ((r0 / 2)⁻¹ *
      (2 * (Ssum * G ^ 2 + 6 * c ^ 6 * E * Ssum * G + 9 * c ^ 12 * E ^ 2 * S') +
        6 * c ^ 6 * (EQ * Ssum))) +
      3 * c ^ 6 * ((r0 / 2)⁻¹ *
        (3 * c ^ 6 * ((r0 / 2)⁻¹ * (2 * (Ssum * G + 3 * c ^ 6 * (E * Ssum)))))) ≤
      (3 * c ^ 6 * (2 / r0) * (2 * (((K : ℝ) + 1) + 6 * c ^ 6 * ((K : ℝ) + 1) +
        1080 * c ^ 30 * (K : ℝ) * (1 + 3 / r0)) +
          12 * c ^ 6 * ((K : ℝ) + 1)) +
        9 * c ^ 12 * (2 / r0) ^ 2 * (2 * (((K : ℝ) + 1) + 3 * c ^ 6 * ((K : ℝ) + 1)))) *
      ((18 * c ^ 13 * (9 * r0 / 8 + 1) * Lc * ν * env) * γ ^ 3 * MX * P * G ^ 2 / N) := by
  set A : ℝ := 18 * c ^ 13 * (9 * r0 / 8 + 1) * Lc * ν * env with hA
  set X : ℝ := A * γ ^ 3 * MX * P * G ^ 2 / N with hX
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hG0 : 0 ≤ G := by linarith
  have hγMP : 1 ≤ γ ^ 3 * MX * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hγ) hMX) hP
  have hG2sq : G ≤ G ^ 2 := by
    calc G = G * 1 := (mul_one G).symm
      _ ≤ G * G := mul_le_mul_of_nonneg_left hG hG0
      _ = G ^ 2 := (pow_two G).symm
  have hinv : 1 / (N ^ 2 * l) ≤ 1 / N := by
    apply one_div_le_one_div_of_le hN0
    calc N = N * 1 * 1 := by ring
      _ ≤ N * N * l := mul_le_mul (mul_le_mul_of_nonneg_left hN hN0.le) hl zero_le_one
          (by positivity)
      _ = N ^ 2 * l := by ring
  have key0 : A / (N ^ 2 * l) * G ^ 2 ≤ X := by
    rw [hX]
    have h1 : A / (N ^ 2 * l) ≤ A * (γ ^ 3 * MX * P) / N := by
      calc A / (N ^ 2 * l) = A * (1 / (N ^ 2 * l)) := by ring
        _ ≤ A * (1 / N) := mul_le_mul_of_nonneg_left hinv hA0
        _ ≤ A * (γ ^ 3 * MX * P / N) := by
            apply mul_le_mul_of_nonneg_left _ hA0
            exact div_le_div_of_nonneg_right (by simpa using hγMP) hN0.le
        _ = _ := by ring
    calc A / (N ^ 2 * l) * G ^ 2 ≤ (A * (γ ^ 3 * MX * P) / N) * G ^ 2 := mul_le_mul_of_nonneg_right
          h1 (by positivity)
      _ = _ := by ring
  have key1 : (l * N * γ) * (A / (N ^ 2 * l)) * G ≤ X := by
    rw [hX]
    have e : (l * N * γ) * (A / (N ^ 2 * l)) * G = A * γ * G / N := by grind
    rw [e]
    apply div_le_div_of_nonneg_right _ hN0.le
    have h1 : γ * G ≤ γ ^ 3 * MX * P * G ^ 2 := by
      have hγ3 : γ ≤ γ ^ 3 := by
        calc γ = γ ^ 1 := (pow_one γ).symm
          _ ≤ γ ^ 3 := pow_le_pow_right₀ hγ (by norm_num)
      calc γ * G = γ * 1 * 1 * G := by ring
        _ ≤ γ ^ 3 * MX * P * G ^ 2 := by gcongr
    calc A * γ * G = A * (γ * G) := by ring
      _ ≤ A * (γ ^ 3 * MX * P * G ^ 2) := mul_le_mul_of_nonneg_left h1 hA0
      _ = _ := by ring
  have key2 : (l * N * γ) ^ 2 * (A / (N ^ 2 * l)) *
      (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l)) ≤
      120 * c ^ 18 * (1 + 3 / r0) * X := by
    rw [hX]
    have e : (l * N * γ) ^ 2 * (A / (N ^ 2 * l)) *
        (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l)) =
        120 * c ^ 18 * (1 + 3 / r0) * (A * γ ^ 3 * G ^ 2 / N) := by grind
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hN0.le
    have : A * γ ^ 3 * G ^ 2 * 1 ≤ A * γ ^ 3 * G ^ 2 * (MX * P) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hMX hP) (by positivity)
    calc A * γ ^ 3 * G ^ 2 = A * γ ^ 3 * G ^ 2 * 1 := (mul_one _).symm
      _ ≤ A * γ ^ 3 * G ^ 2 * (MX * P) := this
      _ = _ := by ring
  have key3 : (l * N * γ * (2 * MX * P)) * (A / (N ^ 2 * l)) ≤ 2 * X := by
    rw [hX]
    have e : (l * N * γ * (2 * MX * P)) * (A / (N ^ 2 * l)) = 2 * (A * γ * MX * P / N) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ hN0.le
    have hγ3 : γ ≤ γ ^ 3 := by
      calc γ = γ ^ 1 := (pow_one γ).symm
        _ ≤ γ ^ 3 := pow_le_pow_right₀ hγ (by norm_num)
    have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
    calc A * γ * MX * P = A * γ * MX * P * 1 := (mul_one _).symm
      _ ≤ A * γ ^ 3 * MX * P * G ^ 2 := by gcongr
  have hSs : Ssum ≤ ((K : ℝ) + 1) * (A / (N ^ 2 * l)) :=
    hSsum.trans (mul_le_mul_of_nonneg_left hS0 (by positivity))
  have T1 : Ssum * G ^ 2 ≤ ((K : ℝ) + 1) * X := by
    calc Ssum * G ^ 2 ≤ ((K : ℝ) + 1) * (A / (N ^ 2 * l)) * G ^ 2 := mul_le_mul_of_nonneg_right hSs
          (by positivity)
      _ = ((K : ℝ) + 1) * (A / (N ^ 2 * l) * G ^ 2) := by ring
      _ ≤ ((K : ℝ) + 1) * X := mul_le_mul_of_nonneg_left key0 (by positivity)
  have T2 : 6 * c ^ 6 * E * Ssum * G ≤ 6 * c ^ 6 * ((K : ℝ) + 1) * X := by
    calc 6 * c ^ 6 * E * Ssum * G ≤
          6 * c ^ 6 * (l * N * γ) * (((K : ℝ) + 1) * (A / (N ^ 2 * l))) * G := by
          gcongr
      _ = 6 * c ^ 6 * ((K : ℝ) + 1) * ((l * N * γ) * (A / (N ^ 2 * l)) * G) := by ring
      _ ≤ 6 * c ^ 6 * ((K : ℝ) + 1) * X := mul_le_mul_of_nonneg_left key1 (by positivity)
  have T3 : 9 * c ^ 12 * E ^ 2 * S' ≤ 9 * c ^ 12 * (K : ℝ) * (120 * c ^ 18 * (1 + 3 / r0)) * X := by
    have hS'' : S' ≤ (K : ℝ) * (A / (N ^ 2 * l)) *
        (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l)) := by
      calc S' ≤ (K : ℝ) * S0 * Θ := hS'
        _ ≤ (K : ℝ) * (A / (N ^ 2 * l)) *
            (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l)) := by gcongr
    calc 9 * c ^ 12 * E ^ 2 * S'
        ≤ 9 * c ^ 12 * (l * N * γ) ^ 2 *
          ((K : ℝ) * (A / (N ^ 2 * l)) * (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l))) := by
          gcongr
      _ = 9 * c ^ 12 * (K : ℝ) *
          ((l * N * γ) ^ 2 * (A / (N ^ 2 * l)) *
            (120 * c ^ 18 * (1 + 3 / r0) * γ * G ^ 2 / (N * l))) := by
          linarith
      _ ≤ 9 * c ^ 12 * (K : ℝ) * (120 * c ^ 18 * (1 + 3 / r0) * X) :=
        mul_le_mul_of_nonneg_left key2 (by positivity)
      _ = _ := by ring
  have T4 : 6 * c ^ 6 * (EQ * Ssum) ≤ 12 * c ^ 6 * ((K : ℝ) + 1) * X := by
    calc 6 * c ^ 6 * (EQ * Ssum) ≤
          6 * c ^ 6 * ((l * N * γ * (2 * MX * P)) * (((K : ℝ) + 1) * (A / (N ^ 2 * l)))) := by
          gcongr
      _ = 6 * c ^ 6 * ((K : ℝ) + 1) * ((l * N * γ * (2 * MX * P)) * (A / (N ^ 2 * l))) := by ring
      _ ≤ 6 * c ^ 6 * ((K : ℝ) + 1) * (2 * X) := mul_le_mul_of_nonneg_left key3 (by positivity)
      _ = _ := by ring
  have T5 : Ssum * G ≤ ((K : ℝ) + 1) * X := by
    calc Ssum * G ≤ Ssum * G ^ 2 := mul_le_mul_of_nonneg_left hG2sq hSsum0
      _ ≤ _ := T1
  have T6 : 3 * c ^ 6 * (E * Ssum) ≤ 3 * c ^ 6 * ((K : ℝ) + 1) * X := by
    have h : E * Ssum ≤ ((K : ℝ) + 1) * X := by
      calc E * Ssum ≤ (l * N * γ) * (((K : ℝ) + 1) * (A / (N ^ 2 * l))) := by gcongr
        _ = ((K : ℝ) + 1) * ((l * N * γ) * (A / (N ^ 2 * l)) * 1) := by ring
        _ ≤ ((K : ℝ) + 1) * ((l * N * γ) * (A / (N ^ 2 * l)) * G) := by gcongr
        _ ≤ ((K : ℝ) + 1) * X := mul_le_mul_of_nonneg_left key1 (by positivity)
    calc 3 * c ^ 6 * (E * Ssum) ≤ 3 * c ^ 6 * (((K : ℝ) + 1) * X) := mul_le_mul_of_nonneg_left h
          (by positivity)
      _ = _ := by ring
  have hr2 : (r0 / 2)⁻¹ = 2 / r0 := by rw [inv_div]
  rw [hr2]
  have hW : 2 * (Ssum * G ^ 2 + 6 * c ^ 6 * E * Ssum * G + 9 * c ^ 12 * E ^ 2 * S') +
      6 * c ^ 6 * (EQ * Ssum) ≤
      (2 * (((K : ℝ) + 1) + 6 * c ^ 6 * ((K : ℝ) + 1) + 1080 * c ^ 30 * (K : ℝ) * (1 + 3 / r0)) +
        12 * c ^ 6 * ((K : ℝ) + 1)) * X := by
    linarith
  have hU : 2 * (Ssum * G + 3 * c ^ 6 * (E * Ssum)) ≤
      2 * (((K : ℝ) + 1) + 3 * c ^ 6 * ((K : ℝ) + 1)) * X := by
    linarith
  calc 3 * c ^ 6 * (2 / r0 *
        (2 * (Ssum * G ^ 2 + 6 * c ^ 6 * E * Ssum * G + 9 * c ^ 12 * E ^ 2 * S') +
          6 * c ^ 6 * (EQ * Ssum))) +
        3 * c ^ 6 * (2 / r0 * (3 * c ^ 6 * (2 / r0 * (2 * (Ssum * G + 3 * c ^ 6 * (E * Ssum))))))
      ≤ 3 * c ^ 6 *
        (2 / r0 *
          ((2 * (((K : ℝ) + 1) + 6 * c ^ 6 * ((K : ℝ) + 1) +
            1080 * c ^ 30 * (K : ℝ) * (1 + 3 / r0)) +
          12 * c ^ 6 * ((K : ℝ) + 1)) * X)) +
        3 * c ^ 6 *
          (2 / r0 *
            (3 * c ^ 6 * (2 / r0 * (2 * (((K : ℝ) + 1) + 3 * c ^ 6 * ((K : ℝ) + 1)) * X)))) := by
          gcongr
    _ = _ := by rw [hX]; ring

set_option maxHeartbeats 800000 in
-- 253625 heartbeats: 55 `positivity`, 33 `simp`, 17 `linarith`; 728-line proof, 57-line statement
/-- The core of `shearDecomp_node_rows_ring`, with the phase facts taken as hypotheses: smoothness
and time rows of the frequency `ξ`, node rows of `∇X` and of `1 / (N ^ 2 |∇(l X)| ^ 2)`, the node
values of `X`, the phase regime, and node time rows of the vorticity envelope of piece `n` up to
space order `2 M + 3`. -/
private theorem shearDecomp_node_rows_ring_s_pot_3_aux_cell (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (K : ℕ) (c : ℝ) (hc : 2 ≤ c) :
    ∃ Cn : ℕ → ℝ, (∀ n, 0 ≤ Cn n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      2 * K + 2 ≤ 2 * p.M + 3 →
      ∀ (MX : ℝ),
      (ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧ ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧ 1 ≤ MX ∧
        (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
            Layer.rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
        ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ)
          (fun t x ↦ pd d (R.X t) x) (i + 1) mt
          (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j))) →
      MX ≤ p.gauge Cg ^ 2 →
      ((∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
        (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
          Layer.gradSq (R.X t) x ≠ 0) ∧
        ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
          Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
            (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
            (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
              (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
              (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j))) →
      (∀ s ∈ Icc B.tIn B.τ,
        R.X s 0 = 0 ∧ Layer.gradV (R.X s) 0 = R.xiN s ∧ p.N • Layer.gradV (R.X s) 0 = R.xi p.N s ∧
        ContDiff ℝ ∞ (R.X s) ∧
        PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧ 1 ≤ p.N ∧
        ∀ n, 1 ≤ n → ∀ (l : ℕ) (q : Fin 2),
          ContDiff ℝ ∞ ((piece Pr p R Nprev n).om.g l q s) ∧
          tsupport ((piece Pr p R Nprev n).om.g l q s) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      (∀ mt ≤ 2 * p.M + 3,
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) mt
          (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) →
        ContDiffOn ℝ ∞ (fun s ↦
          fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((piece Pr p R Nprev n).om.g l q s) K) 0 -
            ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
              Layer.shearCLM (R.xi p.N s)) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦
              fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((piece Pr p R Nprev n).om.g l q s) K) 0 -
                ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
                  Layer.shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
            Cn j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ p.N * envScale p R n t) := by
  have hc0 : 0 ≤ c := by linarith
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd (And.intro (hpβ ▸ p.β_pos) (hpβ ▸ p.β_le)) hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Nθ, hNθ⟩ := shearDecomp_node_rows_ring_s_for_3_aux_Theta_small g (Cg := Cg) hc hβ0 hβ1 K
  obtain ⟨Nab, hNab⟩ := shearDecomp_node_rows_ring_s_for_3_aux_Gsq_absorb g (Cg := Cg) hc hβ0 hβ1 K
  set kw : ℝ := (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) with hkw
  obtain ⟨Cabs, hCabs⟩ : ∃ Cabs : ℝ, Cabs =
      (4 * 8 ^ K * (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))) ^ 2 := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, CB =
      3 * c ^ 6 * (2 / g.r₀) * (2 * (((K : ℝ) + 1) + 6 * c ^ 6 * ((K : ℝ) + 1) +
        1080 * c ^ 30 * (K : ℝ) * (1 + 3 / g.r₀)) +
          12 * c ^ 6 * ((K : ℝ) + 1)) + 9 * c ^ 12 * (2 / g.r₀) ^ 2 * (2 *
            (((K : ℝ) + 1) + 3 * c ^ 6 * ((K : ℝ) + 1))) := ⟨_, rfl⟩
  have hr0 := g.r₀_pos
  have hCabs0 : 0 ≤ Cabs := by rw [hCabs]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = CB * (18 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * Cabs := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  refine ⟨fun j ↦ 4 * (Cst * Layer.rowG c j * (36 * c ^ 13 * kw) ^ j), fun j ↦ by
      have : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
      positivity, max Nθ Nab, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK MX hX hMXle hGr hXi n hn
      hnM l hl q hPiece
  have hNθp : Nθ ≤ p.N := (le_max_left _ _).trans hN
  have hNabp : Nab ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨Λc, hΛc⟩ : ∃ Λc : ℝ, Λc =
      ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
        (432 * c ^ 18 * 4 ^ (2 + 2 * K) * (2 * MX * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K) * 1)) := ⟨_, rfl⟩
  obtain ⟨Rc, hRc⟩ : ∃ Rc : ℝ, Rc =
      (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) := ⟨_, rfl⟩
  obtain ⟨ag, hag'⟩ : ∃ ag : ℝ → ℝ, ag = fun t ↦
      |B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R n t)) := ⟨_, rfl⟩
  obtain ⟨aφ, haφ'⟩ : ∃ aφ : ℝ → ℝ, aφ = fun t ↦ (l : ℝ) * ‖R.xiN t‖ := ⟨_, rfl⟩
  obtain ⟨ρr, hρr'⟩ : ∃ ρr : ℝ → ℝ, ρr = fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨ρw, hρw'⟩ : ∃ ρw : ℝ → ℝ, ρw = fun _ ↦ (g.r₀ / 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ρrad, hρrad'⟩ : ∃ ρrad : ℝ → ℝ, ρrad = fun _ ↦ 9 * g.r₀ / 8 + 1 := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ → ℝ, A₀ = fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t) :=
    ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → ℝ, Θ = fun t ↦ ρr t * (4 * 8 ^ K * Λc + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ K * Λc) + 9 * c ^ 12 * ρw t) := ⟨_, rfl⟩
  obtain ⟨hΛ1, hRc0, _, haφ, _, hA00, hΘ0, hak, hAK⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_AKpkgMT g Pr Cg c hc K p R K'
    Nprev hH i L hbg hPL t₁ bbar ht₁ ht₁τ hamp 2 (by omega) MX hX hGr hXi n hn l hl q hPiece Λc Rc
      hΛc hRc ag aφ ρr ρw ρrad A₀ Θ
    hag' haφ' hρr' hρw' hρrad' hA₀ hΘ
  have hΛc2 :
      Λc = (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K))) *
      (Real.log p.N ^ c * Layer.lamPow p 1 * MX * K'.P) := by rw [hΛc]; ring
  have hGa := hH.gauge
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hGa.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hab : t₁ < B.τ := ht₁τ
  have hNp1 : 1 ≤ Nprev := hGa.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hP2L : K'.P ^ 2 ≤ L := hbg.planar.P2_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n t := fun t ht ↦ by
    unfold envScale; exact mul_nonneg (mul_nonneg (hA t (hJsub ht)).1 hth.le)
        (Real.rpow_nonneg hNpos.le _)
  have hlog : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hLc0 : 0 ≤ Real.log p.N ^ c := by positivity
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hGa.psi0_pos; have h2 := hGa.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨_, hξs, hMX1, hξrows, hXrows⟩ := hX
  obtain ⟨-, -, hRP2, -, hRL, hRw⟩ :=
    shearDecomp_node_rows_ring_s_for_3_aux_rates g hc hL1 hP2L hbbar hσ0
  rw [← hRc] at hRP2 hRL hRw
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 4 * 8 ^ K * Λc := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    rw [hGdef]; exact (shearDecomp_node_rows_ring_s_for_3_aux_grade_one hΛ1 K).1
  simp only [← hGdef] at hΘ hak hAK
  have hG0 : 0 ≤ G := by linarith
  have hρw : ∀ t : ℝ, 0 ≤ ρw t := fun t ↦ by rw [hρw']; positivity
  set Sf : ℕ → ℝ → ℝ := fun k t ↦ A₀ t * Θ t ^ k with hSf
  have hSf0 : ∀ k t, 0 ≤ Sf k t := fun k t ↦ mul_nonneg (hA00 t) (pow_nonneg (hΘ0 t) k)
  obtain ⟨Ssum, hSsum⟩ : ∃ Ssum : ℝ → ℝ, Ssum = fun t ↦ ∑ k ∈ Finset.range (K + 1),
      Sf k t := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ → ℝ, S' = fun t ↦ ∑ k ∈ Finset.range K, Sf (k + 1) t := ⟨_, rfl⟩
  have hSsum0 : ∀ t, 0 ≤ Ssum t := fun t ↦ by rw [hSsum]; exact Finset.sum_nonneg fun k _ ↦ hSf0 k t
  have hS'0 : ∀ t, 0 ≤ S' t := fun t ↦ by rw [hS']; exact Finset.sum_nonneg fun k _ ↦ hSf0 (k + 1) t
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t ↦ (l : ℝ) * p.N * ‖R.xiN t‖ := ⟨_, rfl⟩
  have hE0 : ∀ t, 0 ≤ E t := fun t ↦ by rw [hE]; positivity
  obtain ⟨EQ, hEQ⟩ : ∃ EQ : ℝ → ℝ, EQ = fun t ↦ (l : ℝ) * p.N * (‖R.xiN t‖ * (2 * MX * K'.P)) :=
    ⟨_, rfl⟩
  have hEQ0 : ∀ t, 0 ≤ EQ t := fun t ↦ by rw [hEQ]; have := hMX1; have := hP1; positivity
  have hnode : ∀ s ∈ Icc t₁ B.τ, g.NodeOK (B.xc s) ∧ R.X s 0 = 0 ∧ Layer.gradV (R.X s) 0 = R.xiN s ∧
      p.N • Layer.gradV (R.X s) 0 = R.xi p.N s ∧
      PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧
      ContDiff ℝ ∞ ((piece Pr p R Nprev n).om.g l q s) ∧
      tsupport ((piece Pr p R Nprev n).om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro s hs
    obtain ⟨h0, h1, h2, -, h3, -, h4⟩ := hXi s (hJsub hs)
    obtain ⟨h5, h6⟩ := h4 n hn l q
    exact ⟨hwf.node_ok s (hJsub hs), h0, h1, h2, h3, h5, h6⟩
  obtain ⟨Qpl, hQpl⟩ : ∃ Qpl : ℝ → ℝ, Qpl = fun t ↦ Ssum t * G ^ 2 + 6 * c ^ 6 * E t * Ssum t * G +
      9 * c ^ 12 * E t ^ 2 * S' t := ⟨_, rfl⟩
  obtain ⟨QW, hQW⟩ : ∃ QW : ℝ → ℝ, QW = fun t ↦ 2 * Qpl t + 6 * c ^ 6 * (EQ t * Ssum t) := ⟨_, rfl⟩
  obtain ⟨QU, hQU⟩ : ∃ QU : ℝ → ℝ, QU = fun t ↦ 2 * (Ssum t * G + 3 * c ^ 6 * (E t * Ssum t)) :=
    ⟨_, rfl⟩
  obtain ⟨BIG, hBIG⟩ : ∃ BIG : ℝ → ℝ, BIG = fun t ↦ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * QW t) +
      3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * QU t))) := ⟨_, rfl⟩
  have hQpl0 : ∀ t, 0 ≤ Qpl t := fun t ↦ by
    have := hSsum0 t; have := hS'0 t; have := hE0 t; simp only [hQpl]; positivity
  have hQW0 : ∀ t, 0 ≤ QW t := fun t ↦ by
    have := hQpl0 t; have := hEQ0 t; have := hSsum0 t; simp only [hQW]; positivity
  have hQU0 : ∀ t, 0 ≤ QU t := fun t ↦ by
    have := hE0 t; have := hSsum0 t; simp only [hQU]; positivity
  have hρj0 : ∀ j, 0 ≤ Layer.rowG c j * Rc ^ j := fun j ↦ by unfold Layer.rowG; positivity
  have hξ : ∀ t ∈ Icc t₁ B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ p.gammaStar := by
    intro t ht
    obtain ⟨-, -, hgx, -, hph, -, -⟩ := hnode t ht
    have hgn : ‖Layer.gradV (R.X t) 0‖ = gradSize (R.X t) 0 := by
      unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
    rw [← hgx, hgn]
    exact ⟨hph.hx.grad_lower, hph.hx.grad_upper⟩
  have hhalf : (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hS0t : ∀ t ∈ Icc t₁ B.τ, Sf 0 t ≤ 18 * c ^ 13 * (9 * g.r₀ / 8 + 1) * Real.log p.N ^ c *
      B.nu κ p.N * envScale p R n t / (p.N ^ 2 * l) := by
    intro t ht
    obtain ⟨hξlo, -⟩ := hξ t ht
    have hξ2 : 1 / 2 ≤ ‖R.xiN t‖ ^ 2 := hhalf.trans (pow_le_pow_left₀ (by positivity) hξlo 2)
    have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (by positivity) hξlo
    have hρ : (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ ≤ 2 / (p.N ^ 2 * (l : ℝ) ^ 2) := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      calc p.N ^ 2 * (l : ℝ) ^ 2 / 2 = p.N ^ 2 * (l : ℝ) ^ 2 * (1 / 2) := by ring
        _ ≤ p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2 := mul_le_mul_of_nonneg_left hξ2 (by positivity)
    have hνl : |B.nu κ p.N * l| = B.nu κ p.N * l := abs_of_nonneg (by positivity)
    have hmax : max 0 (envScale p R n t) = envScale p R n t := max_eq_right (henv t ht)
    have e : Sf 0 t = 3 * c ^ 6 *
        (3 * c ^ 6 * ((9 * g.r₀ / 8 + 1) * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c *
        max 0 (envScale p R n t)))) * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) := by cas
    rw [e, hνl, hmax]
    have hX0 : 0 ≤ 3 * c ^ 6 *
        (3 * c ^ 6 * ((9 * g.r₀ / 8 + 1) *
          (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R n t)))) := by
      have := henv t ht; positivity
    calc 3 * c ^ 6 * (3 * c ^ 6 *
        ((9 * g.r₀ / 8 + 1) * (B.nu κ p.N * ↑l * (c * Real.log p.N ^ c * envScale p R n t))) *
          (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)
        = (3 * c ^ 6 * (3 * c ^ 6 *
          ((9 * g.r₀ / 8 + 1) * (B.nu κ p.N * ↑l * (c * Real.log p.N ^ c * envScale p R n t))))) *
          (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := by ring
      _ ≤ (3 * c ^ 6 * (3 * c ^ 6 *
          ((9 * g.r₀ / 8 + 1) * (B.nu κ p.N * ↑l * (c * Real.log p.N ^ c * envScale p R n t))))) *
          (2 / (p.N ^ 2 * (l : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hρ hX0
      _ = 18 * c ^ 13 * (9 * g.r₀ / 8 + 1) * Real.log p.N ^ c * B.nu κ p.N * envScale p R n t /
          (p.N ^ 2 * l) := by
          field_simp
          ring
  have hΘt : ∀ t ∈ Icc t₁ B.τ, Θ t ≤ 120 * c ^ 18 * (1 + 3 / g.r₀) * p.gammaStar * G ^ 2 /
      (p.N * l) := by
    intro t ht
    rw [hΘ]
    change ρr t * (G + 9 * c ^ 6 * p.N * aφ t) * (6 * c ^ 6 * G + 9 * c ^ 12 * ρw t) ≤ _
    obtain ⟨hξlo, hξhi⟩ := hξ t ht
    have hξ2 : 1 / 2 ≤ ‖R.xiN t‖ ^ 2 := hhalf.trans (pow_le_pow_left₀ (by positivity) hξlo 2)
    have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (by positivity) hξlo
    have hρ : ρr t ≤ 2 / (p.N ^ 2 * (l : ℝ) ^ 2) := by
      rw [hρr']
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      calc p.N ^ 2 * (l : ℝ) ^ 2 / 2 = p.N ^ 2 * (l : ℝ) ^ 2 * (1 / 2) := by ring
        _ ≤ p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2 := mul_le_mul_of_nonneg_left hξ2 (by positivity)
    have hc6 : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1
    have hNlγ : 1 ≤ c ^ 6 * p.N * l * p.gammaStar :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc6 hN1) hl1) hγ1
    have h1 : G + 9 * c ^ 6 * p.N * aφ t ≤ 10 * c ^ 6 * p.N * l * p.gammaStar * G := by
      rw [haφ']
      have ha : 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖) ≤
          9 * c ^ 6 * p.N * l * p.gammaStar * G := by
        calc 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖) =
              9 * c ^ 6 * p.N * l * ‖R.xiN t‖ * 1 := by ring
          _ ≤ 9 * c ^ 6 * p.N * l * p.gammaStar * G := by gcongr
      have hb : G ≤ c ^ 6 * p.N * l * p.gammaStar * G := le_mul_of_one_le_left hG0 hNlγ
      linarith only [ha, hb]
    have h2 : 6 * c ^ 6 * G + 9 * c ^ 12 * ρw t ≤ 6 * c ^ 12 * (1 + 3 / g.r₀) * G := by
      rw [hρw']
      have ha : 6 * c ^ 6 * G ≤ 6 * c ^ 12 * G := by
        have : c ^ 6 ≤ c ^ 12 := pow_le_pow_right₀ hc1 (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hG0
      have hb : 9 * c ^ 12 * (g.r₀ / 2)⁻¹ ≤ 18 * c ^ 12 / g.r₀ * G := by
        rw [inv_div]
        calc 9 * c ^ 12 * (2 / g.r₀) = 18 * c ^ 12 / g.r₀ * 1 := by ring
          _ ≤ 18 * c ^ 12 / g.r₀ * G := mul_le_mul_of_nonneg_left hG1 (by positivity)
      calc 6 * c ^ 6 * G + 9 * c ^ 12 * (g.r₀ / 2)⁻¹ ≤
            6 * c ^ 12 * G + 18 * c ^ 12 / g.r₀ * G := add_le_add ha hb
        _ = 6 * c ^ 12 * (1 + 3 / g.r₀) * G := by ring
    have hpos1 : 0 ≤ G + 9 * c ^ 6 * p.N * aφ t := by have := haφ t; positivity
    have hpos2 : 0 ≤ 6 * c ^ 6 * G + 9 * c ^ 12 * ρw t := by have := hρw t; positivity
    calc ρr t * (G + 9 * c ^ 6 * p.N * aφ t) * (6 * c ^ 6 * G + 9 * c ^ 12 * ρw t)
        ≤ (2 / (p.N ^ 2 * (l : ℝ) ^ 2)) * (10 * c ^ 6 * p.N * l * p.gammaStar * G) *
          (6 * c ^ 12 * (1 + 3 / g.r₀) * G) := by
          apply mul_le_mul (mul_le_mul hρ h1 hpos1 (by positivity)) h2 hpos2 (by positivity)
      _ = 120 * c ^ 18 * (1 + 3 / g.r₀) * p.gammaStar * G ^ 2 / (p.N * l) := by
          field_simp
          ring
  have hPg : K'.P ≤ p.gauge Cg := hGa.P
  have hγg : p.gammaStar ≤ p.gauge Cg := hGa.gammaStar
  have hΘ1 : ∀ t ∈ Icc t₁ B.τ,
      Θ t ≤ 1 := fun t ht ↦
    (hΘt t ht).trans (by
      have h := hNθ p hpβ hNθp MX K'.P (by linarith) hPg (by linarith) hγg (by linarith)
          hMXle Λc hΛc2 l hl1
      rw [← hGdef] at h; exact h)
  have hSk : ∀ t ∈ Icc t₁ B.τ, ∀ k ≤ K, Sf k t ≤ Sf 0 t := by
    intro t ht k _
    change A₀ t * Θ t ^ k ≤ A₀ t * Θ t ^ 0
    rw [pow_zero, mul_one]
    exact mul_le_of_le_one_right (hA00 t) (pow_le_one₀ (hΘ0 t) (hΘ1 t ht))
  have hSsumle : ∀ t ∈ Icc t₁ B.τ, Ssum t ≤ ((K : ℝ) + 1) * Sf 0 t := by
    intro t ht
    rw [hSsum]
    calc ∑ k ∈ Finset.range (K + 1), Sf k t ≤ ∑ _ ∈ Finset.range (K + 1), Sf 0 t :=
          Finset.sum_le_sum fun k hk ↦ hSk t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ((K : ℝ) + 1) * Sf 0 t := by simp
  have hS'le : ∀ t ∈ Icc t₁ B.τ, S' t ≤ (K : ℝ) * Sf 0 t *
      (Θ t) := by
    intro t ht
    rw [hS']
    have hk : ∀ k ∈ Finset.range K, Sf (k + 1) t ≤ Sf 0 t *
        (Θ t) := by
      intro k hk
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      change A₀ t * Θ t ^ (k + 1) ≤ A₀ t * Θ t ^ 0 * Θ t
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hA00 t) (pow_le_one₀ (hΘ0 t) (hΘ1 t ht))) (hΘ0 t)
    calc ∑ k ∈ Finset.range K, Sf (k + 1) t ≤ ∑ _ ∈ Finset.range K, Sf 0 t *
          (Θ t) :=
          Finset.sum_le_sum hk
      _ = _ := by simp; ring
  have hM : ∀ j, ∀ t ∈ Icc t₁ B.τ, BIG t * (Layer.rowG c j * Rc ^ j) ≤
      (Cst * Layer.rowG c j * (36 * c ^ 13 * kw) ^ j) * (L + bbar * B.sigma κ) ^ j * p.N ^
        (-(4 * p.β + p.β / 2)) *
        (B.nu κ p.N * envScale p R n t) := by
    intro j t ht
    obtain ⟨_, hξhi⟩ := hξ t ht
    have hEle : E t ≤ l * p.N * p.gammaStar := by
      rw [hE]; exact mul_le_mul_of_nonneg_left hξhi (by positivity)
    have hEQle : EQ t ≤ l * p.N * p.gammaStar * (2 * MX * K'.P) := by
      rw [hEQ]
      have : 0 ≤ 2 * MX * K'.P := by have := hMX1; have := hP1; positivity
      calc (l : ℝ) * p.N * (‖R.xiN t‖ * (2 * MX * K'.P)) =
            (l : ℝ) * p.N * ‖R.xiN t‖ * (2 * MX * K'.P) := by ring
        _ ≤ (l : ℝ) * p.N * p.gammaStar * (2 * MX * K'.P) := by gcongr
    have habs := shearDecomp_node_rows_ring_s_pot_3_aux_absorb (K := K) hc hN1 hγ1 hMX1 hP1 hν0
        (henv t ht) hl1 hr0 hLc0 hG1
      (hΘ0 t) (hS0t t ht) (hSsum0 t) (hSsumle t ht) (hS'0 t) ((hS'le t ht).trans le_rfl)
      (hΘt t ht) (hE0 t) hEle hEQle
    have hB :
        BIG t ≤
        CB *
        ((18 * c ^ 13 * (9 * g.r₀ / 8 + 1) * Real.log p.N ^ c * B.nu κ p.N * envScale p R n t) *
        p.gammaStar ^ 3 * MX * K'.P * G ^ 2 / p.N) := by
      rw [hBIG, hQW, hQU, hQpl, hCB]; exact habs
    have hGa' := hNab p hpβ hNabp MX K'.P (by linarith) hPg (by linarith) hγg
        (by linarith) hMXle Λc hΛc2
    rw [← hGdef, ← hCabs] at hGa'
    have hB2 : BIG t ≤ Cst * p.N ^ (-(4 * p.β + p.β / 2)) * (B.nu κ p.N * envScale p R n t) := by
      refine hB.trans ?_
      have e :
          CB *
          ((18 * c ^ 13 * (9 * g.r₀ / 8 + 1) * Real.log p.N ^ c * B.nu κ p.N * envScale p R n t) *
          p.gammaStar ^ 3 * MX * K'.P * G ^ 2 / p.N) =
          CB * (18 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * (B.nu κ p.N * envScale p R n t) *
            (Real.log p.N ^ c * p.gammaStar ^ 3 * MX * K'.P * G ^ 2 / p.N) := by ring
      rw [e, hCst]
      have h0 : 0 ≤ CB * (18 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * (B.nu κ p.N * envScale p R n t) := by
        have := henv t ht; positivity
      calc CB * (18 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * (B.nu κ p.N * envScale p R n t) *
            (Real.log p.N ^ c * p.gammaStar ^ 3 * MX * K'.P * G ^ 2 / p.N)
          ≤ CB * (18 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * (B.nu κ p.N * envScale p R n t) *
            (Cabs * p.N ^ (-(4 * p.β + p.β / 2))) := mul_le_mul_of_nonneg_left hGa' h0
        _ = _ := by ring
    have hRcj : Rc ^ j = (36 * c ^ 13 * kw) ^ j * (L + bbar * B.sigma κ) ^ j := by cas
    rw [hRcj]
    have hρ0 : 0 ≤ Layer.rowG c j * ((36 * c ^ 13 * kw) ^ j * (L + bbar * B.sigma κ) ^ j) := by
      unfold Layer.rowG
      have : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
      positivity
    calc BIG t * (Layer.rowG c j * ((36 * c ^ 13 * kw) ^ j * (L + bbar * B.sigma κ) ^ j))
        ≤ (Cst * p.N ^ (-(4 * p.β + p.β / 2)) * (B.nu κ p.N * envScale p R n t)) *
          (Layer.rowG c j * ((36 * c ^ 13 * kw) ^ j * (L + bbar * B.sigma κ) ^ j)) :=
            mul_le_mul_of_nonneg_right hB2 hρ0
      _ = _ := by ring
  clear hS0t hΘt hΘ1 hSk hSsumle hS'le hξ hhalf hNθ hNab
  obtain ⟨H, hHdef⟩ : ∃ H : Fin 2 → Fin 2 → ℝ → ℝ, H = fun a b s ↦
    -(g.radN (B.xc s) 0)⁻¹ * (Real.cos (Analysis.slotPhase q) *
      ((Layer.pdC a
        (Layer.pdC b (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
          ((piece Pr p R Nprev n).om.g l q s) K))
        0).re - ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) b *
      (Layer.pdC a (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
        ((piece Pr p R Nprev n).om.g l q s) K)
        0).im - ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
      (Layer.pdC b (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
        ((piece Pr p R Nprev n).om.g l q s) K) 0).im -
            ((l : ℝ) * p.N * pd a (pd b (R.X s)) 0) *
              ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)
                0).im - ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
              ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) b *
              ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
                ((piece Pr p R Nprev n).om.g l q s) K) 0 -
                (aRing g (B.xc s) p.N (Layer.phiL l (R.X s))
                  ((piece Pr p R Nprev n).om.g l q s) 0) 0).re) -
          Real.sin (Analysis.slotPhase q) *
            ((Layer.pdC a
              (Layer.pdC b (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
                ((piece Pr p R Nprev n).om.g l q s) K)) 0).im +
            ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) b *
            (Layer.pdC a (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
              ((piece Pr p R Nprev n).om.g l q s) K) 0).re +
            ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
            (Layer.pdC b (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
              ((piece Pr p R Nprev n).om.g l q s) K) 0).re +
            ((l : ℝ) * p.N * pd a (pd b (R.X s)) 0) *
              ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)
                0).re - ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
              ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) b *
              ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
                ((piece Pr p R Nprev n).om.g l q s) K) 0 -
                (aRing g (B.xc s) p.N (Layer.phiL l (R.X s))
                  ((piece Pr p R Nprev n).om.g l q s) 0) 0).im)) +
      (e 1 : R2) b * (g.radN (B.xc s) 0)⁻¹ ^ 2 *
        (Real.cos (Analysis.slotPhase q) *
          ((Layer.pdC a (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
            ((piece Pr p R Nprev n).om.g l q s) K) 0).re -
        ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
        ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
          ((piece Pr p R Nprev n).om.g l q s) K) 0).im) -
          Real.sin (Analysis.slotPhase q) *
          ((Layer.pdC a (ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
            ((piece Pr p R Nprev n).om.g l q s) K) 0).im +
        ((l : ℝ) • (p.N • Layer.gradV (R.X s) 0)) a *
        ((ARing g (B.xc s) p.N (Layer.phiL l (R.X s))
          ((piece Pr p R Nprev n).om.g l q s) K) 0).re)) :=
        ⟨_, rfl⟩
  have hF : ∀ s ∈ Icc t₁ B.τ, ∀ b : Fin 2,
      (fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
        ((piece Pr p R Nprev n).om.g l q s) K) 0 -
          ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
            Layer.shearCLM (R.xi p.N s)) (e b) =
        Layer.perp (∑ a : Fin 2, H a b s • e a) := by
    intro s hs b
    obtain ⟨hxc, -, -, hNxi, hph, hgs, hsup⟩ := hnode s hs
    rw [← hNxi, hHdef]
    exact shearDecomp_node_rows_ring_s_pot_3_aux_entry g (B.xc s) hxc (R.X s) p.M p.gammaStar K'.CX
        _ hph p.N hN1 l hl
      _ hgs hsup K (Analysis.slotPhase q) b
  have hAKre : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) x).re)
      (i + 1) 2
      (fun j m t ↦ Ssum t * G ^ m * (Layer.rowG c j * Rc ^ j)) :=
    Layer.nodeRows_mono hAK.1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by simp only [hSsum, hSf])
  have hAKim : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) x).im)
      (i + 1) 2
      (fun j m t ↦ Ssum t * G ^ m * (Layer.rowG c j * Rc ^ j)) :=
    Layer.nodeRows_mono hAK.2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by simp only [hSsum, hSf])
  have hjet : ∀ w : List (Fin 2), w.length ≤ 2 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
        iteratedPartialDeriv w (fun x ↦
          ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
            ((piece Pr p R Nprev n).om.g l q t) K) x).re)
        0) (i + 1) 0
        (fun j m t ↦ (Ssum t * G ^ w.length) * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
        iteratedPartialDeriv w (fun x ↦
          ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
            ((piece Pr p R Nprev n).om.g l q t) K) x).im)
        0) (i + 1) 0
        (fun j m t ↦ (Ssum t * G ^ w.length) * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) :=
          fun w hw ↦
    ⟨Layer.shearDecomp_node_rows_aux_jet hab hSsum0 hc0 hG0 hRc0 hAKre w hw,
      Layer.shearDecomp_node_rows_aux_jet hab hSsum0 hc0 hG0 hRc0 hAKim w hw⟩
  have hDsum : ∀ (t : ℝ) (x : R2),
      (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) x -
      (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) 0) x =
      ∑ k ∈ Finset.range K, aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
        ((piece Pr p R Nprev n).om.g l q t) (k + 1) x := by
    intro t x
    change (∑ k ∈ Finset.range (K + 1),
        aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) k x) - _ = _
    rw [Finset.sum_range_succ']; ring
  have hDre : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
      ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) 0 -
        (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) 0) 0).re)
      (i + 1) 0
      (fun j m t ↦ S' t * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    have hk : ∀ k ∈ Finset.range K, Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun t _ ↦ iteratedPartialDeriv [] (fun x ↦
          (aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
            ((piece Pr p R Nprev n).om.g l q t) (k + 1) x).re) 0)
        (i + 1) 0 (fun j m t ↦
          (Sf (k + 1) t * (4 * 8 ^ (k + 1) * Λc) ^ ([] : List (Fin 2)).length) * (1 : ℝ) ^ m *
          (Layer.rowG c j * Rc ^ j)) := by
      intro k hk
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      exact Layer.shearDecomp_node_rows_aux_jet hab (hSf0 (k + 1)) hc0
        (le_trans zero_le_one (shearDecomp_node_rows_ring_s_for_3_aux_grade_one hΛ1 (k + 1)).1) hRc0
          (hak (k + 1) hkK).1 [] (by simp)
    have hs := Layer.nodeRows_sum hab (Finset.range K) hk
    refine Layer.nodeRows_sum_aux_congr
        (Layer.nodeRows_mono hs le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) fun t _ ↦ ?_
    · rw [hS', Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    · simp only [iteratedPartialDeriv_word]
      rw [hDsum t 0, Complex.re_sum]
  have hDim : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
      ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) 0 -
        (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) 0) 0).im)
      (i + 1) 0
      (fun j m t ↦ S' t * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    have hk : ∀ k ∈ Finset.range K, Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun t _ ↦ iteratedPartialDeriv [] (fun x ↦
          (aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
            ((piece Pr p R Nprev n).om.g l q t) (k + 1) x).im) 0)
        (i + 1) 0 (fun j m t ↦
          (Sf (k + 1) t * (4 * 8 ^ (k + 1) * Λc) ^ ([] : List (Fin 2)).length) * (1 : ℝ) ^ m *
          (Layer.rowG c j * Rc ^ j)) := by
      intro k hk
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      exact Layer.shearDecomp_node_rows_aux_jet hab (hSf0 (k + 1)) hc0
        (le_trans zero_le_one (shearDecomp_node_rows_ring_s_for_3_aux_grade_one hΛ1 (k + 1)).1) hRc0
          (hak (k + 1) hkK).2 [] (by simp)
    have hs := Layer.nodeRows_sum hab (Finset.range K) hk
    refine Layer.nodeRows_sum_aux_congr
        (Layer.nodeRows_mono hs le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) fun t _ ↦ ?_
    · rw [hS', Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    · simp only [iteratedPartialDeriv_word]
      rw [hDsum t 0, Complex.im_sum]
  have hD0 := hjet [] (by simp)
  have hetaR : ∀ a : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
      (l : ℝ) * (p.N * R.xiN t a)) (i + 1) 0
      (fun j m t ↦ E t * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro a
    have hcomp := fun j t (ht : t ∈ Icc t₁ B.τ) ↦
        Layer.xiShear_timeRows_aux_comp hab (fun s ↦ R.xiN s) hξs a j t ht
    have hsm : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s a) (Icc t₁ B.τ) :=
      (hcomp 0 t₁ (left_mem_Icc.2 hab.le)).1
    have hrow : ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j (fun s ↦ R.xiN s a) (Icc t₁ B.τ) t| ≤
        ‖R.xiN t‖ * (Layer.rowG c j * Rc ^ j) := by
      intro j hj t ht
      rw [(hcomp j t ht).2.2.1]
      calc |(iteratedDerivWithin j (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) a|
          ≤ ‖iteratedDerivWithin j (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ a
        _ ≤ Layer.rowG c j * L ^ j * ‖R.xiN t‖ := hξrows j hj t ht
        _ ≤ Layer.rowG c j * Rc ^ j * ‖R.xiN t‖ := by
            have : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
            gcongr
        _ = _ := by ring
    have h0 := Layer.shearDecomp_node_rows_aux_tfam hsm (fun t ↦
        norm_nonneg (R.xiN t)) hc0 hRc0 hrow
    have h1 := Layer.nodeRows_const_mul hab h0 ((l : ℝ) * p.N)
    refine Layer.nodeRows_sum_aux_congr
        (Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) fun t _ ↦ by ring
    simp only [hE]; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) * p.N)]; ring
  have hQ : ∀ a b : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
      (l : ℝ) * p.N * pd a (pd b (R.X t)) 0) (i + 1) 0
      (fun j m t ↦ EQ t * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro a b
    have h0 := Layer.shearDecomp_node_rows_aux_jet hab (fun t ↦ norm_nonneg (R.xiN t)) hc0
      (by have := hMX1; have := hP1; positivity : (0 : ℝ) ≤ 2 * MX * K'.P)
        (by positivity : (0 : ℝ) ≤ L + K'.P ^ 2) (hXrows 1 b) [a] (by simp)
    have h1 := Layer.nodeRows_const_mul hab h0 ((l : ℝ) * p.N)
    have h2 := Layer.shearDecomp_node_rows_aux_regrade hc le_rfl (af := fun t ↦
        |(l : ℝ) * p.N| * (‖R.xiN t‖ * (2 * MX * K'.P) ^ ([a] : List (Fin 2)).length))
      (af' := EQ) (fun t ↦ by have := hMX1; have := hP1; positivity) (fun t _ ↦ le_of_eq ?_)
        zero_le_one le_rfl (by positivity) hRP2
      (Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
    · exact Layer.nodeRows_sum_aux_congr h2 fun t _ ↦ by rfl
    · simp only [hEQ]; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) * p.N)]; simp
  have hrinv : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (g.radN (B.xc t) 0)⁻¹) (i + 1) 0
      (fun j m _ ↦ (g.r₀ / 2)⁻¹ * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    have hw := shearDecomp_node_rows_ring_s_for_3_aux_weightRows hbg hwf hPL hc htIn ht₁τ 0
    have h0 := Layer.shearDecomp_node_rows_aux_jet hab (fun _ ↦ by positivity) hc0 (by positivity)
        (by positivity) hw [] (by simp)
    have h2 := Layer.shearDecomp_node_rows_aux_regrade hc le_rfl
      (af := fun t ↦ (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^
        ([] : List (Fin 2)).length)
      (af' := fun _ ↦ (g.r₀ / 2)⁻¹) (fun _ ↦ by positivity) (fun t _ ↦ le_of_eq (by simp))
        zero_le_one le_rfl (by positivity)
      hRw h0
    exact Layer.nodeRows_sum_aux_congr h2 fun t _ ↦ by rfl
  have hAKs : ∀ t ∈ Icc t₁ B.τ,
      ContDiffOn ℝ ∞ (fun x ↦
        (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) x)
      univ := by
    intro t ht
    obtain ⟨hxc, -, -, -, hph, hgs, hsup⟩ := hnode t ht
    exact (contDiff_ARing g (B.xc t) hxc (R.X t) p.M p.gammaStar K'.CX _
        hph p.N hN1 l hl
      _ hgs hsup K).contDiffOn
  have hjid : ∀ t ∈ Icc t₁ B.τ, ∀ a b : Fin 2,
      (Layer.pdC a
        (Layer.pdC b (ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((piece Pr p R Nprev n).om.g l q t) K))
        0).re = iteratedPartialDeriv [a, b] (fun x ↦
        ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0 ∧
      (Layer.pdC a
        (Layer.pdC b (ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((piece Pr p R Nprev n).om.g l q t) K))
        0).im = iteratedPartialDeriv [a, b] (fun x ↦
        ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((piece Pr p R Nprev n).om.g l q t) K) x).im) 0 ∧
      (Layer.pdC a (ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
        ((piece Pr p R Nprev n).om.g l q t) K)
        0).re = iteratedPartialDeriv [a] (fun x ↦
        ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0 ∧
      (Layer.pdC a (ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
        ((piece Pr p R Nprev n).om.g l q t) K)
        0).im = iteratedPartialDeriv [a] (fun x ↦
        ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) x).im)
        0 :=
    fun t ht a b ↦ Layer.shearDecomp_node_rows_aux_pdC isOpen_univ (mem_univ _) (hAKs t ht) a b
  have hηeq : ∀ t ∈ Icc t₁ B.τ, ∀ a : Fin 2, ((l : ℝ) • (p.N • Layer.gradV (R.X t) 0)) a =
      (l : ℝ) * (p.N * R.xiN t a) := by
    intro t ht a
    obtain ⟨-, -, hgx, -, -, -, -⟩ := hnode t ht
    rw [hgx]; simp [PiLp.smul_apply, smul_eq_mul]
  have hHrows : ∀ a b : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ H a b t) (i + 1) 0
      (fun j m t ↦ BIG t * (8 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro a b
    have jA := hjet [a, b] (by simp)
    have jBa := hjet [a] (by simp)
    have jBb := hjet [b] (by simp)
    have resh : ∀ {f : ℝ → R2 → ℝ} (w : List (Fin 2)), Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0
        (fun j m t ↦ (Ssum t * G ^ w.length) * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) →
        Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0 (fun j m t ↦
          (Ssum t * G ^ w.length) * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) :=
      fun _ h ↦ h
    have h2 : ([a, b] : List (Fin 2)).length = 2 := rfl
    have h1a : ([a] : List (Fin 2)).length = 1 := rfl
    have h1b : ([b] : List (Fin 2)).length = 1 := rfl
    have h0l : ([] : List (Fin 2)).length = 0 := rfl
    rw [h2] at jA; rw [h1a] at jBa; rw [h1b] at jBb
    have jD := hD0; rw [h0l] at jD
    have hpl := Layer.shearDecomp_node_rows_aux_H hab hc (jm := i + 1) hG0 hRc0
        (Real.abs_cos_le_one (Analysis.slotPhase q))
      (Real.abs_sin_le_one (Analysis.slotPhase q)) Ssum S' E _ _ _ _ _ _ _ _ _ _ hSsum0 hS'0 hE0
      jA.1 jA.2 jBa.1 jBa.2 jBb.1 jBb.2 hDre hDim (hetaR a) (hetaR b)
    have hSG0 : ∀ t, 0 ≤ Ssum t * G ^ 0 := fun t ↦ by rw [pow_zero, mul_one]; exact hSsum0 t
    have hX1 := Layer.nodeRows_shp_mul hab hc hEQ0 hSG0 zero_le_one le_rfl zero_le_one le_rfl hRc0
        le_rfl hRc0 le_rfl (hQ a b) jD.2
    have hX2 := Layer.nodeRows_shp_mul hab hc hEQ0 hSG0 zero_le_one le_rfl zero_le_one le_rfl hRc0
        le_rfl hRc0 le_rfl (hQ a b) jD.1
    have hX :=
      Layer.nodeRows_add hab (Layer.nodeRows_const_mul hab hX1 (-Real.cos (Analysis.slotPhase q)))
      (Layer.nodeRows_const_mul hab hX2 (-Real.sin (Analysis.slotPhase q)))
    have hWsum := Layer.nodeRows_add hab hpl hX
    have hW : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
        (Real.cos (Analysis.slotPhase q) *
            (iteratedPartialDeriv [a, b] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)
                x).re) 0 - (l : ℝ) * (p.N * R.xiN t b) * iteratedPartialDeriv [a] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                ((piece Pr p R Nprev n).om.g l q t) K) x).im) 0 -
              (l : ℝ) * (p.N * R.xiN t a) * iteratedPartialDeriv [b] (fun x ↦
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) x).im) 0 -
              ((l : ℝ) * p.N * pd a (pd b (R.X t)) 0) * iteratedPartialDeriv [] (fun x ↦
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) x).im) 0 -
              (l : ℝ) * (p.N * R.xiN t a) * ((l : ℝ) * (p.N * R.xiN t b)) *
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) 0
                  - (aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
                    ((piece Pr p R Nprev n).om.g l q t) 0) 0).re) -
          Real.sin (Analysis.slotPhase q) *
            (iteratedPartialDeriv [a, b] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)
                x).im) 0 + (l : ℝ) * (p.N * R.xiN t b) * iteratedPartialDeriv [a] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0 +
              (l : ℝ) * (p.N * R.xiN t a) * iteratedPartialDeriv [b] (fun x ↦
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0 +
              ((l : ℝ) * p.N * pd a (pd b (R.X t)) 0) * iteratedPartialDeriv [] (fun x ↦
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0 -
              (l : ℝ) * (p.N * R.xiN t a) * ((l : ℝ) * (p.N * R.xiN t b)) *
                ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                  ((piece Pr p R Nprev n).om.g l q t) K) 0
                  - (aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
                    ((piece Pr p R Nprev n).om.g l q t) 0) 0).im)))
        (i + 1) 0 (fun j m t ↦ QW t * (4 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
      refine Layer.nodeRows_sum_aux_congr
          (Layer.nodeRows_mono hWsum le_rfl le_rfl fun j _ m hm t _ ↦ ?_)
          fun t _ ↦ by ring
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have hcs : |-Real.cos (Analysis.slotPhase q)| ≤ 1 := by
        rw [abs_neg]; exact Real.abs_cos_le_one _
      have hsn : |-Real.sin (Analysis.slotPhase q)| ≤ 1 := by
        rw [abs_neg]; exact Real.abs_sin_le_one _
      have hP : 0 ≤ 3 * c ^ 6 * (EQ t * (Ssum t * G ^ 0)) * (2 * 1 : ℝ) ^ 0 *
          (Layer.rowG c j * Rc ^ j) := by
        have := hEQ0 t; have := hSG0 t; have := hρj0 j; positivity
      have h1 := mul_le_of_le_one_left hP hcs
      have h2 := mul_le_of_le_one_left hP hsn
      simp only [hQW, hQpl, pow_zero, mul_one] at hP h1 h2 ⊢
      linarith
    have hP7 := Layer.nodeRows_shp_mul hab hc hE0 hSG0 zero_le_one le_rfl zero_le_one le_rfl hRc0
        le_rfl hRc0 le_rfl (hetaR a) jD.2
    have hP8 := Layer.nodeRows_shp_mul hab hc hE0 hSG0 zero_le_one le_rfl zero_le_one le_rfl hRc0
        le_rfl hRc0 le_rfl (hetaR a) jD.1
    have hUsum := Layer.nodeRows_add hab
      (Layer.nodeRows_const_mul hab (Layer.nodeRows_sum_aux_sub hab jBa.1 hP7)
        (Real.cos (Analysis.slotPhase q)))
      (Layer.nodeRows_sum_aux_neg hab
        (Layer.nodeRows_const_mul hab (Layer.nodeRows_add hab jBa.2 hP8)
          (Real.sin (Analysis.slotPhase q))))
    have hU : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
        Real.cos (Analysis.slotPhase q) *
          (iteratedPartialDeriv [a] (fun x ↦
            ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
              ((piece Pr p R Nprev n).om.g l q t) K) x).re)
          0 - (l : ℝ) * (p.N * R.xiN t a) * iteratedPartialDeriv [] (fun x ↦
            ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
              ((piece Pr p R Nprev n).om.g l q t) K) x).im) 0) -
          Real.sin (Analysis.slotPhase q) *
            (iteratedPartialDeriv [a] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)
                x).im) 0 + (l : ℝ) * (p.N * R.xiN t a) * iteratedPartialDeriv [] (fun x ↦
              ((ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
                ((piece Pr p R Nprev n).om.g l q t) K) x).re) 0))
        (i + 1) 0 (fun j m t ↦ QU t * (2 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
      refine Layer.nodeRows_sum_aux_congr
          (Layer.nodeRows_mono hUsum le_rfl le_rfl fun j _ m hm t _ ↦ ?_)
          fun t _ ↦ by ring
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have hcs := Real.abs_cos_le_one (Analysis.slotPhase q)
      have hsn := Real.abs_sin_le_one (Analysis.slotPhase q)
      have hP : 0 ≤ Ssum t * G ^ 1 * (1 : ℝ) ^ 0 * (Layer.rowG c j * Rc ^ j) +
          3 * c ^ 6 * (E t * (Ssum t * G ^ 0)) * (2 * 1 : ℝ) ^ 0 * (Layer.rowG c j * Rc ^ j) := by
        have := hE0 t; have := hSG0 t; have := hρj0 j; have := hSsum0 t; positivity
      have h1 := mul_le_of_le_one_left hP hcs
      have h2 := mul_le_of_le_one_left hP hsn
      simp only [hQU, pow_zero, pow_one, mul_one] at hP h1 h2 ⊢
      linarith
    have hrW := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) hQW0 zero_le_one
        (by norm_num : (1 : ℝ) ≤ 4) (by norm_num) le_rfl
      hRc0 le_rfl hRc0 le_rfl hrinv hW
    have hrU := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) hQU0 zero_le_one
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) le_rfl
      hRc0 le_rfl hRc0 le_rfl hrinv hU
    have hrrU := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun t ↦ by
      have := hQU0 t; positivity) zero_le_one
      (by norm_num : (1 : ℝ) ≤ 2 * 2) (by norm_num) le_rfl hRc0 le_rfl hRc0 le_rfl hrinv hrU
    have hHsum := Layer.nodeRows_add hab (Layer.nodeRows_sum_aux_neg hab hrW)
        (Layer.nodeRows_const_mul hab hrrU ((e 1 : R2) b))
    refine Layer.shearDecomp_node_rows_aux_congr
        (Layer.nodeRows_mono hHsum le_rfl le_rfl fun j _ m hm t _ ↦ ?_) ?_
    · have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have he1 : |(e 1 : R2) b| ≤ 1 := by
        have h := PiLp.norm_apply_le (e 1 : R2) b
        rw [Real.norm_eq_abs] at h
        refine h.trans (le_of_eq ?_)
        simp [e]
      have hr2 : 0 ≤ (g.r₀ / 2)⁻¹ := by positivity
      have hc6 : (0 : ℝ) ≤ 3 * c ^ 6 := by positivity
      have hP : 0 ≤ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * QU t))) *
          (2 * (2 * 2) : ℝ) ^ 0 * (Layer.rowG c j * Rc ^ j) :=
        mul_nonneg
          (mul_nonneg (mul_nonneg hc6 (mul_nonneg hr2 (mul_nonneg hc6 (mul_nonneg hr2 (hQU0 t)))))
          (pow_nonneg (by norm_num) 0)) (hρj0 j)
      have h1 := mul_le_of_le_one_left hP he1
      simp only [hBIG, pow_zero, mul_one] at hP h1 ⊢
      linarith
    · intro t ht _
      obtain ⟨e1, e2, e3, e4⟩ := hjid t ht a b
      obtain ⟨-, -, e5, e6⟩ := hjid t ht b a
      simp only [hHdef, e1, e2, e3, e4, e5, e6, hηeq t ht a, hηeq t ht b, iteratedPartialDeriv_word]
      ring
  have hH2 : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (H a b) (Icc t₁ B.τ) ∧ ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j (H a b) (Icc t₁ B.τ) t| ≤ BIG t * (Layer.rowG c j * Rc ^ j) := by
    intro a b
    refine ⟨by simpa [iteratedPartialDeriv_word] using Layer.nodeRows_smooth hab (hHrows a b) [],
        fun j hj t ht ↦ ?_⟩
    have h := (hHrows a b).2 [] (by simp) j hj t ht
    simpa [iteratedPartialDeriv_word] using h
  have hclm := Layer.shearDecomp_node_rows_aux_clm hab
    (fun s ↦
      fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
        ((piece Pr p R Nprev n).om.g l q s) K) 0 -
      ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
        Layer.shearCLM (R.xi p.N s))
    H hF (fun a b ↦ (hH2 a b).1) (i + 1)
    (fun j t ↦ (Cst * Layer.rowG c j * (36 * c ^ 13 * kw) ^ j) * (L + bbar * B.sigma κ) ^ j * p.N ^
      (-(4 * p.β + p.β / 2)) *
      (B.nu κ p.N * envScale p R n t))
    (fun a b j hj t ht ↦ ((hH2 a b).2 j hj t ht).trans (hM j t ht))
  refine ⟨hclm.1, fun j' hj' t ht ↦ (hclm.2 j' hj' t ht).trans (le_of_eq ?_)⟩
  ring

/-- Node rows of the shear decomposition on the ring. Above a frequency threshold, under the recipe
hypotheses, background time data with `P ≤ L`, a start time `t₁` after the ramp and time rows
`bbar L ^ a` of the amplitude generator, and `2 K + 2 ≤ 2 M + 3`, take piece `n` with `1 ≤ n ≤ M`,
harmonic `l ≥ 1` and slot `q`.

The gradient at the node of the local velocity `vKRing` of its vorticity packet, minus the plane
wave shear `g(0) cos ϑ_q shear(ξ)`, is smooth on `[t₁, τ]`, and its `j'`-th time derivative for
`j' ≤ i + 1` is at most `Cn j' (L + bbar σ) ^ j' N ^ (-(4β + β/2)) ν envScale n t`. -/
theorem shearDecomp_node_rows_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (K : ℕ) :
    ∃ Cn : ℕ → ℝ, (∀ n, 0 ≤ Cn n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      2 * K + 2 ≤ 2 * p.M + 3 →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((piece Pr p R Nprev n).om.g l q s) K) 0 -
            ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
              Layer.shearCLM (R.xi p.N s)) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦
              fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((piece Pr p R Nprev n).om.g l q s) K) 0 -
                ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
                  Layer.shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
            Cn j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ p.N * envScale p R n t) := by
  classical
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨c₁, hc₁, N₁, hdX⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hgs⟩ := nodeRows_gradSqInv_recipe_split_ring g β Cg
  obtain ⟨c₄, hc₄, N₄, -, hjet⟩ := timeRows_nodeJets_ring g Pr β Cg hCg
  set c : ℝ := max (max c₁ c₂) (max c₄ 2)
  have hc2 : 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc4c : c₄ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨Cn, hCn, N₅, hcell⟩ := shearDecomp_node_rows_ring_s_pot_3_aux_cell g Pr β Cg K c hc2
  refine ⟨Cn, hCn, max (max N₁ N₂) (max N₄ N₅), ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl q
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN5 : N₅ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hg1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hMXb : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Xt_le_gauge_ring g Cg p R K' Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans hP1) hPL
  have hX := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX p R K' (by linarith : (1 : ℝ) ≤ c₁)
      hc1c hMX1 hP1 hL0
    (hdX p hpβ hN1 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hGr := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad p R K' (by linarith : (1 : ℝ) ≤ c₂)
      hc2c hMX1 hP1 hL0
    (hgs p hpβ hN2 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hXi := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hpβ R K' Nprev hH
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K' Nprev Cg hG).1
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n t := by
    intro t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  have hJ := (piece_jointSmooth_ring Pr β Cg p hpβ R K' Nprev hH n hn l q).2.1
  have hPiece := shearDecomp_node_rows_ring_s_pot_3_aux_bridgePiece Pr p R Nprev htIn hc₄ hc4c hlog
      hN1' hLb henv hJ
    (fun w hw j' hj' t ht ↦
      ((hjet p hpβ hN4 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM
        l q w hw j' hj' t ht).1).2)
  exact hcell p hpβ hN5 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK _ hX le_rfl hGr hXi n
      hn hnM l hl q hPiece

end Layer
end Ring
end EulerBlowup
