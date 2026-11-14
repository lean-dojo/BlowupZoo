/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.NodeJets

public import EulerBlowup.Layer.Velocity.Packet
import CAS.CEGA
public import BoussinesqBlowup.Layer.Velocity.Expansion

/-!
# Values of the packet velocity at the node

Values at the node of the fields of Lemma 4.2: the explicit packet velocity `vKRing` at the node,
written through the truncated amplitude and its first derivatives (`vK_ring_apply_zero`), the second
derivatives of the truncated stream function (`pd_pd_PsiK_ring_zero`), and the derivative of
`vKRing` at the node in each direction (`fderiv_vK_ring_zero_apply`). We also define the size
`hessSize` of the Hessian of the phase at the node, and `radN_zero_pos_inv_le` gives `r > 0` and
`1 / r ≤ 2 / r₀` at an admissible node.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring

namespace Layer

open PDE

/-- Size of the Hessian of the phase at the node, the sum of the absolute values of its four
entries. -/
@[expose] def hessSize (X : R2 → ℝ) : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, |pd a (pd b X) 0|

/-- Partial derivative of a wave `Re (A e^{i(Nφ + ϑ)})`: `Re (e^{i(Nφ + ϑ)} (∂_b A + i N ∂_b φ A))`.
-/
private theorem lemma42ringv_node_value_aux_grad (N ϑ : ℝ) {φ : R2 → ℝ} {A : R2 → ℂ}
    (hφ : Differentiable ℝ φ)
    (hA : Differentiable ℝ A) (b : Fin 2) (x : R2) :
    pd b (fun y ↦ (A y * Complex.exp (Complex.I * ((N * φ y + ϑ : ℝ) : ℂ))).re) x =
      (Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ)) *
        (Layer.pdC b A x + Complex.I * A x * ((N * pd b φ x : ℝ) : ℂ))).re := by
  set E : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))
  set c : ℂ := Complex.exp (Complex.I * (ϑ : ℂ))
  have hsplit : ∀ y, Complex.exp (Complex.I * ((N * φ y + ϑ : ℝ) : ℂ)) = E y * c := by
    intro y
    rw [show ((N * φ y + ϑ : ℝ) : ℂ) = ((N * φ y : ℝ) : ℂ) + (ϑ : ℂ) by push_cast; ring, mul_add,
      Complex.exp_add]
  have hF : (fun y ↦ (A y * Complex.exp (Complex.I * ((N * φ y + ϑ : ℝ) : ℂ))).re) =
      fun y ↦ ((fun z ↦ A z * E z) y * c).re := by grind
  have hEd : ∀ y, DifferentiableAt ℝ E y := fun y ↦ (Layer.pdC_exp_I_mul b N (hφ y)).1
  have hGd : Differentiable ℝ (fun y ↦ (fun z ↦ A z * E z) y * c) := fun y ↦
    ((hA y).mul (hEd y)).mul (differentiableAt_const _)
  rw [hF, Layer.pd_re_eq_re_pdC hGd b]
  simp only
  rw [Layer.pdC_mul_apply b ((hA x).fun_mul (hEd x)) (differentiableAt_const _),
    Layer.pdC_mul_apply b (hA x) (hEd x), (Layer.pdC_exp_I_mul b N (hφ x)).2]
  have hc0 : Layer.pdC b (fun _ ↦ c) x = 0 := by unfold Layer.pdC; simp
  rw [hc0, hsplit x]
  congr 1
  ring

/-- Value at the node of the explicit packet velocity `vKRing`, written through the truncated
amplitude and its first derivatives at 0. -/
theorem vK_ring_apply_zero (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ) :
    vKRing rg xc N (Layer.phiL l X) ϑ g K 0 =
      -((rg.radN xc 0)⁻¹ •
        Layer.perp
          ((Complex.exp (Complex.I * ϑ) *
              (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
                Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
                ((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ) : ℂ))).re • e 0 +
           (Complex.exp (Complex.I * ϑ) *
              (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0 +
                Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
                ((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ) : ℂ))).re • e 1)) := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing _ _ _ _ _ h.hx
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hφfun : Layer.phiL l X = fun y ↦ (l : ℝ) * X y := rfl
  have hφd : Differentiable ℝ (Layer.phiL l X) := by
    rw [hφfun]; exact (differentiable_const _).mul hXd
  have hA : ContDiff ℝ ∞ (ARing rg xc N (Layer.phiL l X) g K) :=
    contDiff_ARing rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hAd : Differentiable ℝ (ARing rg xc N (Layer.phiL l X) g K) := hA.differentiable (by simp)
  have hX0 : X 0 = 0 := h.hx.zero
  have hφ0 : Layer.phiL l X 0 = 0 := by rw [hφfun]; simp [hX0]
  have hpdφ : ∀ i, pd i (Layer.phiL l X) 0 = (l : ℝ) * pd i X 0 := by
    intro i; rw [hφfun]; unfold pd
    rw [fderiv_const_mul (hXd 0)]; simp
  have hη : ∀ i, (((l : ℝ)) • (N • Layer.gradV X 0)) i = (l : ℝ) * (N * pd i X 0) := by
    intro i; fin_cases i <;> simp [Layer.gradV, e]
  have hgrad : ∀ b, pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) 0 =
      (Complex.exp (Complex.I * ϑ) *
        (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 +
          Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
            ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ))).re := by
    intro b
    have hΨ : PsiK_ring rg xc N (Layer.phiL l X) ϑ g K =
        fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y *
          Complex.exp (Complex.I * ((N * Layer.phiL l X y + ϑ : ℝ) : ℂ))).re := rfl
    rw [hΨ, lemma42ringv_node_value_aux_grad N ϑ hφd hAd b 0, hφ0, hpdφ b, hη b]
    congr 2
    · push_cast; ring_nf
    · push_cast; ring
  unfold vKRing perpGrad
  rw [hgrad 0, hgrad 1, Layer.perp_smul_e_add_smul_e]

/-- Second derivatives at the node of the truncated stream function, written through the amplitude,
its derivatives, the wave vector `l N ∇X(0)` and the Hessian of the phase. -/
theorem pd_pd_PsiK_ring_zero (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ)
    (ϑ : ℝ) (a b : Fin 2) :
    pd a (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 =
      (Complex.exp (Complex.I * ϑ) *
        (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
          Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
            ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ) +
            ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
              Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
          Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
            ARing rg xc N (Layer.phiL l X) g K 0 -
          ARing rg xc N (Layer.phiL l X) g K 0 * ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
            ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ))).re :=
  Layer.pd_pd_re_mul_exp_phase_zero N ϑ l
    (contDiff_of_phaseHypRing _ _ _ _ _ h.hx) h.hx.zero (by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · -- The phase `φ_0 = 0` has zero gradient, so every amplitude term divides by `0`.
        have hφ : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by
          funext y; unfold Layer.phiL; simp
        have hgs : ∀ y : R2, Layer.gradSq (Layer.phiL 0 X) y = 0 := fun y ↦ by
          simp [Layer.gradSq, hφ, pd]
        have hA : ∀ k : ℕ, aRing rg xc N (Layer.phiL 0 X) g k = fun _ ↦ 0 := by
          intro k
          cases k <;> funext y <;> simp [aRing, hgs y]
        have hAK : ARing rg xc N (Layer.phiL 0 X) g K = fun _ ↦ 0 := by
          funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
        rw [hAK]
        exact contDiff_const
      · exact contDiff_ARing rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K) a b

/-- The node of an admissible configuration is at positive distance from the axis. -/
private theorem lemma42ringv_node_aux_rc_pos (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    0 < rg.radN xc 0 := by
  have h1 : |xc 1| ≤ ‖xc‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le xc 1
  have h2 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have h3 := rg.R₀_le
  have h4 := rg.r₀_pos
  have h5 := (abs_le.mp h1).1
  change 0 < rg.r₀ + (xc + 0) 1
  rw [add_zero]
  linarith

/-- The node radius has derivative the projection onto slot 1. -/
private theorem lemma42ringv_node_aux_radN_hasFDerivAt (rg : RingGeom) (xc x : R2) :
    HasFDerivAt (fun y ↦ rg.radN xc y) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x := by
  have hf : (fun y ↦ rg.radN xc y) = fun y ↦
      (rg.r₀ + xc 1) + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) y := by
    cas
  rw [hf]
  exact ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add _

/-- The Kronecker symbol is symmetric: `e b` in slot 1 equals `e 1` in slot `b`. -/
private theorem lemma42ringv_node_aux_delta (b : Fin 2) : (e b : R2) 1 = (e 1 : R2) b := by
  fin_cases b <;> simp [e]

/-- Derivative of the explicit packet velocity at the node in direction `e b`:
`-r⁻¹ (∇^⊥ ∂_b Ψ_K + δ_{b1} vK)`, where the second term comes from differentiating the weight
`1 / r`. -/
theorem fderiv_vK_ring_zero_apply (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ)
    (ϑ : ℝ) (b : Fin 2) :
    fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 (e b) =
      -((rg.radN xc 0)⁻¹ •
        (Layer.perp ((pd 0 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0) • e 0 +
          (pd 1 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0) • e 1) +
          ((e 1 : R2) b) • vKRing rg xc N (Layer.phiL l X) ϑ g K 0)) := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing _ _ _ _ _ h.hx
  set φ := Layer.phiL l X
  have hφ : ContDiff ℝ ∞ φ := by
    rw [show φ = fun y ↦ (l : ℝ) * X y from rfl]; exact contDiff_const.mul hXs
  have hA : ContDiff ℝ ∞ (ARing rg xc N φ g K) :=
    contDiff_ARing rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  set ψ := PsiK_ring rg xc N φ ϑ g K
  have hψC : ContDiff ℝ ∞ ψ := by
    have hF : ContDiff ℝ ∞ (fun x ↦
        ARing rg xc N φ g K x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))) :=
      hA.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul hφ).add contDiff_const))))
    have : ψ = fun x ↦
        (ARing rg xc N φ g K x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))).re := rfl
    rw [this]; exact Complex.reCLM.contDiff.comp hF
  have hψ2 : ContDiff ℝ (2 : ℕ) ψ := hψC.of_le (by norm_cast)
  have hpd : ∀ i, Differentiable ℝ (fun y ↦ pd i ψ y) := fun i ↦ by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (e i)) :=
      (hψC.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  have hsym : ∀ i, pd b (pd i ψ) 0 = pd i (pd b ψ) 0 := by
    intro i
    have h1 : iteratedPartialDeriv [b, i] ψ = iteratedPartialDeriv [i, b] ψ := by
      rw [Analysis.iterPartial_eq_mixedPartial hψ2 [b, i] (by simp),
          Analysis.iterPartial_eq_mixedPartial hψ2 [i, b] (by simp)]
      congr 1 <;> simp [List.count_cons] <;> omega
    exact congrFun h1 0
  have h1 : HasFDerivAt (fun y ↦ pd 1 ψ y) (fderiv ℝ (fun y ↦ pd 1 ψ y) 0) 0 :=
    (hpd 1 0).hasFDerivAt
  have h0 : HasFDerivAt (fun y ↦ pd 0 ψ y) (fderiv ℝ (fun y ↦ pd 0 ψ y) 0) 0 :=
    (hpd 0 0).hasFDerivAt
  have hP : HasFDerivAt (perpGrad ψ)
      ((-(fderiv ℝ (fun y ↦ pd 1 ψ y) 0)).smulRight (e 0) +
        (fderiv ℝ (fun y ↦ pd 0 ψ y) 0).smulRight (e 1)) 0 := by
    have hpg : perpGrad ψ = fun x ↦ -(pd 1 ψ x) • (e 0 : R2) + (pd 0 ψ x) • (e 1 : R2) := rfl
    rw [hpg]
    exact (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))
  have hPb : ((-(fderiv ℝ (fun y ↦ pd 1 ψ y) 0)).smulRight (e 0) +
      (fderiv ℝ (fun y ↦ pd 0 ψ y) 0).smulRight (e 1)) (e b) =
      Layer.perp ((pd 0 (pd b ψ) 0) • e 0 + (pd 1 (pd b ψ) 0) • e 1) := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply]
    rw [show fderiv ℝ (fun y ↦ pd 1 ψ y) 0 (e b) = pd b (pd 1 ψ) 0 from rfl,
      show fderiv ℝ (fun y ↦ pd 0 ψ y) 0 (e b) = pd b (pd 0 ψ) 0 from rfl, hsym 1, hsym 0,
      Layer.perp_smul_e_add_smul_e]
  have hrc : rg.radN xc 0 ≠ 0 := (lemma42ringv_node_aux_rc_pos rg xc hxc).ne'
  have hf : HasFDerivAt (fun y ↦ (rg.radN xc y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((rg.radN xc 0) ^ 2)⁻¹)).comp
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 :=
    (hasFDerivAt_inv hrc).comp (0 : R2) (lemma42ringv_node_aux_radN_hasFDerivAt rg xc 0)
  have hV := (hf.smul hP).neg
  have hvK : vKRing rg xc N φ ϑ g K = -((fun y ↦ (rg.radN xc y)⁻¹) • perpGrad ψ) := rfl
  rw [hvK, hV.fderiv]
  simp only [Pi.neg_apply, Pi.smul_apply', neg_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, hPb]
  rw [show (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e b) =
      (e 1 : R2) b from lemma42ringv_node_aux_delta b]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp

/-- At an admissible node `r > 0` and `1 / r ≤ 2 / r₀`. -/
theorem radN_zero_pos_inv_le (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    0 < rg.radN xc 0 ∧ (rg.radN xc 0)⁻¹ ≤ 2 * rg.r₀⁻¹ := by
  have h1 : |xc 1| ≤ ‖xc‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le xc 1
  have h2 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have h3 := rg.R₀_le
  have h4 := rg.r₀_pos
  have h5 := (abs_le.mp h1).1
  have hr : rg.radN xc 0 = rg.r₀ + xc 1 := by change rg.r₀ + (xc + 0) 1 = _; rw [add_zero]
  have hlo : rg.r₀ / 2 ≤ rg.radN xc 0 := by rw [hr]; linarith
  have hpos : 0 < rg.radN xc 0 := by linarith
  refine ⟨hpos, ?_⟩
  have : (rg.r₀ / 2)⁻¹ = 2 * rg.r₀⁻¹ := by rw [inv_div]; ring
  rw [← this]
  exact inv_anti₀ (by positivity) hlo

end Layer
end Ring
end EulerBlowup
