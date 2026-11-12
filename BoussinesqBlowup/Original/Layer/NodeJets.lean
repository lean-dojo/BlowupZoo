/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Kit.ParamConvolution
import BoussinesqBlowup.Kit.SmoothODE

public import BoussinesqBlowup.Original.Layer.Stage.LayerSizes
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.Strain
import PDE.FDeriv.PartialDeriv.Energy
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Jets of the layer velocity at the node

Facts about the velocity of a layer at the node, the origin, used for the shear of a layer at the
site and for its time rates. The second derivatives at the origin of the approximate stream function
`psiK` are computed from the jets of its envelope and the wave vector (`pd_pd_psiK_zero`), and they
give the gradient at the origin of the approximate velocity `uK` (`fderiv_uK_zero_apply`), the node
form of the expansion of Lemma 4.2.

For a vorticity that is jointly smooth in time and space and supported in a fixed ball, the
Biot-Savart law commutes with time derivatives (`biotSavart_iteratedDerivWithin_comm`), also for the
velocity gradient at the origin (`biotSavart_fderiv_param`), and the velocity gradient is bounded by
`16 ρ` times the `C^1` norm (`biotSavart_fderiv_node_le`). We also prove two graded estimates on
balls (`cnormOn_mul_le_graded`, `cnormOn_graded_of_nodeVanishing`). The time rates of the shear and
the ring construction use these results.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Graded product estimate on an open set: if `‖f‖_{C^i} ≤ A λ^i` and `‖g‖_{C^i} ≤ B λ^i` on `S`
for `i ≤ n`, with `λ ≥ 1`, then `‖f g‖_{C^n} ≤ 2^n A B λ^n` on `S`. -/
theorem cnormOn_mul_le_graded {S : Set R2} (hS : IsOpen S) {n : ℕ} {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) {A B lam : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 1 ≤ lam)
    (hfa : ∀ i ≤ n, Analysis.cnormOn S i f ≤ ENNReal.ofReal (A * lam ^ i))
    (hgb : ∀ i ≤ n, Analysis.cnormOn S i g ≤ ENNReal.ofReal (B * lam ^ i)) :
    Analysis.cnormOn S n (fun x ↦ f x * g x) ≤ ENNReal.ofReal (2 ^ n * A * B * lam ^ n) := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have key := Evolution.abs_iterPartial_mul_le_graded hS (lam := lam) w f g A B hf hg
    (fun v hv y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn (by positivity)
      (hfa v.length (hv.trans hw)) v le_rfl y hy)
    (fun v hv y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn (by positivity)
      (hgb v.length (hv.trans hw)) v le_rfl y hy) x hx
  refine key.trans ?_
  have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hw
  have h3 : lam ^ w.length ≤ lam ^ n := pow_le_pow_right₀ hlam hw
  have := mul_le_mul h2 h3 (by positivity) (by positivity)
  nlinarith [mul_nonneg hA hB]

/-- A function that vanishes to first order at the node gains a factor `ℓ'`: if `|h(y)| ≤ K |y|` on
the ball of radius `ℓ'` and its `C^i` norms there are at most `K` for `1 ≤ i ≤ imax`, then its `C^i`
norm on that ball is at most `K ℓ' λ^i` for `i ≤ imax`, whenever `λ ≥ 1` and `λ ℓ' ≥ 1`. -/
theorem cnormOn_graded_of_nodeVanishing {h : R2 → ℝ} {ℓ' lam K : ℝ} {imax : ℕ} (hℓ : 0 < ℓ')
    (hlam : 1 ≤ lam)
    (hlamℓ : 1 ≤ lam * ℓ') (hK : 0 ≤ K)
    (h0 : ∀ y ∈ Metric.ball (0 : R2) ℓ', |h y| ≤ K * ‖y‖)
    (hi : ∀ i, 1 ≤ i → i ≤ imax →
      Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i h ≤ ENNReal.ofReal K) :
    ∀ i ≤ imax, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i h ≤
      ENNReal.ofReal (K * ℓ' * lam ^ i) := by
  intro i hile
  have hli : 1 ≤ lam ^ i := one_le_pow₀ hlam
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rcases w with _ | ⟨j, w⟩
  · change |h x| ≤ K * ℓ' * lam ^ i
    have hxn : ‖x‖ ≤ ℓ' := (mem_ball_zero_iff.mp hx).le
    calc |h x| ≤ K * ‖x‖ := h0 x hx
      _ ≤ K * ℓ' := mul_le_mul_of_nonneg_left hxn hK
      _ = K * ℓ' * 1 := (mul_one _).symm
      _ ≤ K * ℓ' * lam ^ i := mul_le_mul_of_nonneg_left hli (by positivity)
  · have hlen : 1 ≤ (j :: w).length := by simp
    have hlen' : (j :: w).length ≤ imax := hw.trans hile
    have h1 := Evolution.abs_iterPartial_le_of_cnormOn hK (hi _ hlen hlen') (j :: w) le_rfl x hx
    refine h1.trans ?_
    have hi1 : 1 ≤ i := hlen.trans hw
    have hℓi : 1 ≤ ℓ' * lam ^ i := by
      calc (1 : ℝ) ≤ lam * ℓ' := hlamℓ
        _ = ℓ' * lam ^ 1 := by ring
        _ ≤ ℓ' * lam ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam hi1) hℓ.le
    calc K = K * 1 := (mul_one _).symm
      _ ≤ K * (ℓ' * lam ^ i) := mul_le_mul_of_nonneg_left hℓi hK
      _ = K * ℓ' * lam ^ i := by ring

/-- The mixed second derivative of a wave: `∂ₐ∂_b (A e^(iNφ))` is `e^(iNφ)` times
`∂ₐ∂_b A + iN (∂_bφ ∂ₐA + ∂ₐφ ∂_bA) + iN A ∂ₐ∂_bφ - N^2 ∂ₐφ ∂_bφ A`. Used in
`pd_pd_re_mul_exp_phase_zero`. -/
private theorem lemma42v_node_hessian_aux_mixed (N : ℝ) (φ : R2 → ℝ) (A : R2 → ℂ)
    (hφ : ContDiff ℝ 2 φ)
    (hA : ContDiff ℝ 2 A) (a b : Fin 2) (x : R2) :
    pdC a (pdC b (fun y ↦ A y * Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ)))) x =
      Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) *
        (pdC a (pdC b A) x + Complex.I * N *
          ((pd b φ x : ℂ) * pdC a A x + (pd a φ x : ℂ) * pdC b A x)
          + Complex.I * N * A x * (pd a (pd b φ) x : ℂ) -
            ((N ^ 2 * (pd a φ x * pd b φ x) : ℝ) : ℂ) * A x) := by
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hφd : Differentiable ℝ φ := hφ.differentiable h2
  have hAd : Differentiable ℝ A := hA.differentiable h2
  have hpdφ : Differentiable ℝ (fun y ↦ pd b φ y) := by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y (e b)) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  have hpdA : Differentiable ℝ (fun y ↦ pdC b A y) := by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ A y (e b)) :=
      (hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  set E : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))
  set c : R2 → ℂ := fun y ↦ Complex.I * ((N * pd b φ y : ℝ) : ℂ) with hc
  have hEd : ∀ y, DifferentiableAt ℝ E y := fun y ↦ (pdC_exp_I_mul b N (hφd y)).1
  have hEpb : ∀ y, pdC b E y = E y * c y := fun y ↦ (pdC_exp_I_mul b N (hφd y)).2
  have hEpa : pdC a E x = E x * (Complex.I * ((N * pd a φ x : ℝ) : ℂ)) :=
    (pdC_exp_I_mul a N (hφd x)).2
  have hcd : DifferentiableAt ℝ c x := (pdC_const_mul_ofReal a Complex.I N (hpdφ x)).1
  have hcp : pdC a c x = Complex.I * ((N * pd a (fun y ↦ pd b φ y) x : ℝ) : ℂ) :=
    (pdC_const_mul_ofReal a Complex.I N (hpdφ x)).2
  have step1 : pdC b (fun y ↦ A y * E y) = fun y ↦ pdC b A y * E y + A y * (E y * c y) := by
    funext y; rw [pdC_mul_apply b (hAd y) (hEd y), hEpb y]
  have hEc : DifferentiableAt ℝ (fun y ↦ E y * c y) x := (hEd x).fun_mul hcd
  rw [step1, pdC_add_apply a ((hpdA x).fun_mul (hEd x)) ((hAd x).fun_mul hEc),
    pdC_mul_apply a (hpdA x) (hEd x), pdC_mul_apply a (hAd x) hEc,
    pdC_mul_apply a (hEd x) hcd, hEpa, hcp]
  have hpd : pd a (fun y ↦ pd b φ y) x = pd a (pd b φ) x := rfl
  rw [hpd, show Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) = E x from rfl]
  simp only [hc]
  push_cast
  linear_combination (E x * A x * (N : ℂ) ^ 2 * (pd a φ x : ℂ) * (pd b φ x : ℂ)) * Complex.I_mul_I

/-- The Hessian at the origin of the wave `Re (A x * exp (i (N * l * X x + ϑ)))`, with a smooth
amplitude `A` and a smooth phase `X` vanishing at the origin, in terms of the jets of `A` and `X`
there. -/
theorem pd_pd_re_mul_exp_phase_zero {X : R2 → ℝ} {A : R2 → ℂ} (N ϑ : ℝ) (l : ℕ)
    (hXs : ContDiff ℝ ∞ X)
    (hX0 : X 0 = 0) (hA : ContDiff ℝ ∞ A) (a b : Fin 2) :
    pd a (pd b (fun x ↦ (A x * Complex.exp (Complex.I * ((N * phiL l X x + ϑ : ℝ) : ℂ))).re)) 0 =
      (Complex.exp (Complex.I * ϑ) *
        (pdC a (pdC b A) 0 +
          Complex.I * (pdC a A 0 * ((((l : ℝ) • (N • gradV X 0)) b : ℝ) : ℂ) +
            ((((l : ℝ) • (N • gradV X 0)) a : ℝ) : ℂ) * pdC b A 0) +
          Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) * A 0 -
          A 0 * ((((l : ℝ) • (N • gradV X 0)) a : ℝ) : ℂ) *
            ((((l : ℝ) • (N • gradV X 0)) b : ℝ) : ℂ))).re := by
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  set φ := phiL l X
  have hφfun : φ = fun y ↦ (l : ℝ) * X y := rfl
  have hφ : ContDiff ℝ ∞ φ := by rw [hφfun]; exact contDiff_const.mul hXs
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_cast)
  have hA2 : ContDiff ℝ 2 A := hA.of_le (by norm_cast)
  set E : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ)) with hEdef
  have hE : ContDiff ℝ ∞ E := by
    rw [hEdef]
    exact Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)))
  set cϑ : ℂ := Complex.exp (Complex.I * (ϑ : ℂ))
  set G : R2 → ℂ := fun y ↦ A y * E y with hGdef
  have hG : ContDiff ℝ ∞ G := hA.mul hE
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hψ : (fun x ↦ (A x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))).re) = fun x ↦
      (G x * cϑ).re := by
    funext x
    rw [show ((N * φ x + ϑ : ℝ) : ℂ) = ((N * φ x : ℝ) : ℂ) + (ϑ : ℂ) by push_cast; ring, mul_add,
      Complex.exp_add, ← mul_assoc]
  set F : R2 → ℂ := fun y ↦ G y * cϑ with hFdef
  have hF : ContDiff ℝ ∞ F := hG.mul contDiff_const
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hpdF : ∀ i, pdC i F = fun y ↦ pdC i G y * cϑ := by
    intro i; funext y
    rw [hFdef, pdC_mul_apply i (hGd y) (differentiableAt_const _)]
    unfold pdC; simp
  have hpdGd : ∀ i, Differentiable ℝ (fun y ↦ pdC i G y) := fun i ↦ by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ G y (e i)) :=
      (hG.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  have hpdFd : ∀ i, Differentiable ℝ (pdC i F) := fun i ↦ by
    rw [hpdF i]; exact (hpdGd i).mul (differentiable_const _)
  have step : pd a (pd b (fun x ↦ (A x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))).re)) 0 =
      (pdC a (pdC b G) 0 * cϑ).re := by
    rw [hψ, show (fun x ↦ (G x * cϑ).re) = fun x ↦
        (F x).re from rfl, pd_re_eq_re_pdC hFd b,
      pd_re_eq_re_pdC (hpdFd b) a, hpdF b]
    simp only
    rw [pdC_mul_apply a (hpdGd b 0) (differentiableAt_const _)]
    unfold pdC; simp
  rw [step, hGdef, lemma42v_node_hessian_aux_mixed N φ A hφ2 hA2 a b 0]
  have hφ0 : φ 0 = 0 := by rw [hφfun]; simp [hX0]
  have hE0 : Complex.exp (Complex.I * ((N * φ 0 : ℝ) : ℂ)) = 1 := by rw [hφ0]; simp
  have hpdφ : ∀ i, pd i φ 0 = (l : ℝ) * pd i X 0 := by
    intro i; rw [hφfun]; unfold pd
    rw [fderiv_const_mul (hXd 0)]; simp
  have hpdφfun : ∀ i, (fun y ↦ pd i φ y) = fun y ↦ (l : ℝ) * pd i X y := by
    intro i; funext y; rw [hφfun]; unfold pd; rw [fderiv_const_mul (hXd y)]; simp
  have hpdXd : ∀ i, Differentiable ℝ (fun y ↦ pd i X y) := fun i ↦ by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ X y (e i)) :=
      (hXs.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  have hφab : pd a (pd b φ) 0 = (l : ℝ) * pd a (pd b X) 0 := by
    rw [show pd b φ = fun y ↦ pd b φ y from rfl, hpdφfun b]
    change fderiv ℝ (fun y ↦ (l : ℝ) * pd b X y) 0 (e a) = (l : ℝ) * pd a (pd b X) 0
    rw [fderiv_const_mul ((hpdXd b) 0)]
    simp only [smul_apply, smul_eq_mul]
    rfl
  have hη : ∀ i, (((l : ℝ)) • (N • gradV X 0)) i = (l : ℝ) * (N * pd i X 0) := by
    intro i; fin_cases i <;> simp [gradV, e]
  rw [hE0, hφab, hη a, hη b, hpdφ a, hpdφ b]
  congr 1
  push_cast
  ring


/-- The second derivatives at the origin of the approximate stream function `psiK` of a packet of
harmonic `l`, under `PhaseHyp`, in terms of the jets at the origin of the partial sum `parAK` and
the wave vector `l N ∇X(0)`. The curvature term drops out because the phase is odd. -/
theorem pd_pd_psiK_zero (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (a b : Fin 2) :
    pd a (pd b (psiK N (phiL l X) ϑ g K)) 0 =
      (Complex.exp (Complex.I * ϑ) *
        (pdC a (pdC b (parAK N (phiL l X) g K)) 0 +
          Complex.I * (pdC a (parAK N (phiL l X) g K) 0 *
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ) +
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ) * pdC b (parAK N (phiL l X) g K) 0) -
          parAK N (phiL l X) g K 0 * ((((l : ℕ) : ℝ) • (N • gradV X 0)) a : ℝ) *
            ((((l : ℕ) : ℝ) • (N • gradV X 0)) b : ℝ))).re := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hA : ContDiff ℝ ∞ (parAK N (phiL l X) g K) := by
    have hk : ∀ k, ContDiff ℝ ∞ (parA N (phiL l X) g k) := fun k ↦ by
      obtain ⟨h1, h2, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
      exact contDiff_of_re_im h1 h2
    have : parAK N (phiL l X) g K = fun x ↦ ∑ k ∈ Finset.range (K + 1),
        parA N (phiL l X) g k x := rfl
    rw [this]; exact ContDiff.sum fun k _ ↦ hk k
  have hXab : pd a (pd b X) 0 = 0 := by
    have hX2 : ContDiff ℝ (2 : ℕ) X := hXs.of_le (by norm_cast)
    have h1 : Analysis.IsOdd (iteratedPartialDeriv [a, b] X) :=
      (Analysis.iterPartial_parity hX2 h.hx.odd [a, b] (by simp)).1 (by simp)
    exact Analysis.IsOdd.apply_zero h1
  have := pd_pd_re_mul_exp_phase_zero N ϑ l hXs (Analysis.IsOdd.apply_zero h.hx.odd) hA a b
  simp only [hXab, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at this
  exact this

/-- The derivative at the origin of the approximate velocity `uK` in the direction `e_b` is `perp`
of the column `(∂₀∂_b ψ, ∂₁∂_b ψ)` of the Hessian of `psiK` at the origin. -/
theorem fderiv_uK_zero_apply (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (b : Fin 2) :
    fderiv ℝ (uK N (phiL l X) ϑ g K) 0 (e b) =
      perp ((pd 0 (pd b (psiK N (phiL l X) ϑ g K)) 0) • e 0 +
        (pd 1 (pd b (psiK N (phiL l X) ϑ g K)) 0) • e 1) := by
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  set φ := phiL l X
  have hφ : ContDiff ℝ ∞ φ := by
    rw [show φ = fun y ↦ (l : ℝ) * X y from rfl]; exact contDiff_const.mul hXs
  have hA : ContDiff ℝ ∞ (parAK N φ g K) := by
    have hk : ∀ k, ContDiff ℝ ∞ (parA N φ g k) := fun k ↦ by
      obtain ⟨h1, h2, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
      exact contDiff_of_re_im h1 h2
    have : parAK N φ g K = fun x ↦ ∑ k ∈ Finset.range (K + 1), parA N φ g k x := rfl
    rw [this]; exact ContDiff.sum fun k _ ↦ hk k
  set ψ := psiK N φ ϑ g K
  have hψC : ContDiff ℝ ∞ ψ := by
    have hF : ContDiff ℝ ∞ (fun x ↦
        parAK N φ g K x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))) :=
      hA.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul hφ).add contDiff_const))))
    have : ψ = fun x ↦
        (parAK N φ g K x * Complex.exp (Complex.I * ((N * φ x + ϑ : ℝ) : ℂ))).re := rfl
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
  have huK : uK N φ ϑ g K = fun x ↦ -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1 := rfl
  rw [huK]
  have h1 : HasFDerivAt (fun y ↦ pd 1 ψ y) (fderiv ℝ (fun y ↦ pd 1 ψ y) 0) 0 :=
    (hpd 1 0).hasFDerivAt
  have h0 : HasFDerivAt (fun y ↦ pd 0 ψ y) (fderiv ℝ (fun y ↦ pd 0 ψ y) 0) 0 :=
    (hpd 0 0).hasFDerivAt
  have hD : HasFDerivAt (fun x ↦ -(pd 1 ψ x) • (e 0 : R2) + (pd 0 ψ x) • (e 1 : R2))
      ((-(fderiv ℝ (fun y ↦ pd 1 ψ y) 0)).smulRight (e 0) +
        (fderiv ℝ (fun y ↦ pd 0 ψ y) 0).smulRight (e 1)) 0 :=
    (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))
  rw [hD.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply]
  rw [show fderiv ℝ (fun y ↦ pd 1 ψ y) 0 (e b) = pd b (pd 1 ψ) 0 from rfl,
    show fderiv ℝ (fun y ↦ pd 0 ψ y) 0 (e b) = pd b (pd 0 ψ) 0 from rfl, hsym 1, hsym 0]
  unfold perp
  simp [e]

/-- Under `PhaseHyp`, for a smooth envelope supported in the ball of radius `ℓ'`, every term `parA`
of the expansion is smooth. -/
theorem contDiff_parA (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (k : ℕ) :
    ContDiff ℝ ∞ (parA N (phiL l X) g k) := by
  obtain ⟨hre, him, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
  exact contDiff_of_re_im hre him

/-- The partial derivative `∂ᵢ` of a finite sum of differentiable complex functions is the sum of
the partial derivatives. -/
theorem pdC_finset_sum {s : Finset ℕ} {f : ℕ → R2 → ℂ}
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin 2) :
    pdC i (fun x ↦ ∑ k ∈ s, f k x) = fun x ↦ ∑ k ∈ s, pdC i (f k) x := by
  funext x
  unfold pdC
  rw [fderiv_fun_sum fun k hk ↦ hf k hk x, _root_.sum_apply]

/-- Jets at the origin from `C^k` norms on a set containing it: if the `C^0`, `C^1` or `C^2` norm of
a smooth complex function is at most `b`, then its value, first or second partial derivatives at the
origin have modulus at most `2b`. -/
theorem norm_jets_zero_le_of_cnormOnC_le {a : R2 → ℂ} (ha : ContDiff ℝ ∞ a) {S : Set R2}
    (h0 : (0 : R2) ∈ S)
    {b : ℝ} (hb : 0 ≤ b) :
    (cnormOnC S 0 a ≤ ENNReal.ofReal b → ‖a 0‖ ≤ 2 * b) ∧
    (cnormOnC S 1 a ≤ ENNReal.ofReal b → ∀ i, ‖pdC i a 0‖ ≤ 2 * b) ∧
    (cnormOnC S 2 a ≤ ENNReal.ofReal b → ∀ i j, ‖pdC i (pdC j a) 0‖ ≤ 2 * b) := by
  have had : Differentiable ℝ a := ha.differentiable (by simp)
  have hpd : ∀ j, Differentiable ℝ (pdC j a) := fun j ↦
    (contDiff_pdC_tsupport_subset ha j).1.differentiable (by simp)
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨hr, hi⟩ := max_le_iff.mp h
    have h1 := Evolution.abs_iterPartial_le_of_cnormOn hb hr [] (by simp) 0 h0
    have h2 := Evolution.abs_iterPartial_le_of_cnormOn hb hi [] (by simp) 0 h0
    change |(a 0).re| ≤ b at h1
    change |(a 0).im| ≤ b at h2
    linarith [Complex.norm_le_abs_re_add_abs_im (a 0)]
  · obtain ⟨hr, hi⟩ := max_le_iff.mp h
    have h1 := Evolution.abs_iterPartial_le_of_cnormOn hb hr [i] (by simp) 0 h0
    have h2 := Evolution.abs_iterPartial_le_of_cnormOn hb hi [i] (by simp) 0 h0
    change |pd i (fun x ↦ (a x).re) 0| ≤ b at h1
    change |pd i (fun x ↦ (a x).im) 0| ≤ b at h2
    rw [← (re_im_pdC_eq_pd had i 0).1] at h1
    rw [← (re_im_pdC_eq_pd had i 0).2] at h2
    linarith [Complex.norm_le_abs_re_add_abs_im (pdC i a 0)]
  · obtain ⟨hr, hi⟩ := max_le_iff.mp h
    have h1 := Evolution.abs_iterPartial_le_of_cnormOn hb hr [i, j] (by simp) 0 h0
    have h2 := Evolution.abs_iterPartial_le_of_cnormOn hb hi [i, j] (by simp) 0 h0
    change |pd i (pd j (fun x ↦ (a x).re)) 0| ≤ b at h1
    change |pd i (pd j (fun x ↦ (a x).im)) 0| ≤ b at h2
    have er : pd j (fun x ↦ (a x).re) = fun x ↦ (pdC j a x).re :=
      funext fun y ↦ ((re_im_pdC_eq_pd had j y).1).symm
    have ei : pd j (fun x ↦ (a x).im) = fun x ↦ (pdC j a x).im :=
      funext fun y ↦ ((re_im_pdC_eq_pd had j y).2).symm
    rw [er, ← (re_im_pdC_eq_pd (hpd j) i 0).1] at h1
    rw [ei, ← (re_im_pdC_eq_pd (hpd j) i 0).2] at h2
    linarith [Complex.norm_le_abs_re_add_abs_im (pdC i (pdC j a) 0)]

/-- `perp u - c • perp v = perp (u - c • v)`. -/
theorem perp_sub_smul_perp (u v : R2) (c : ℝ) : perp u - c • perp v =
    perp (u - c • v) := by
  ext j
  fin_cases j
  · simp [perp, e]; ring
  · simp [perp, e]

/-- `|perp v| ≤ |v₀| + |v₁|`. -/
theorem norm_perp_le_abs_add_abs (v : R2) : ‖perp v‖ ≤ |v 0| + |v 1| := by
  rw [Tower.frame2D_facts_aux_norm_perp, eq_smul_e_add_smul_e v]
  refine (norm_smul_e_add_smul_e_le _ _).trans ?_
  simp [e]

/-- The operator norm of a linear map of the plane is at most `|L e₀| + |L e₁|`. -/
theorem opNorm_le_norm_apply_e_add (L : R2 →L[ℝ] R2) : ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ :=
  L.norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- The `a`-th component of the wave vector `l N ∇X(0)` is `l N ∂ₐX(0)`. -/
theorem smul_smul_gradV_apply (l N : ℝ) (X : R2 → ℝ) (a : Fin 2) :
    (l • (N • gradV X 0)) a = l * (N * pd a X 0) := by
  fin_cases a <;> simp [gradV, e]

/-- The shear matrix of `ξ` applied to `e_b`, scaled by `g0 c`, is `(g0 c (lξ)_b / |lξ|^2) perp(lξ)`
for any `l ≠ 0` and `ξ ≠ 0`. -/
theorem smul_shearCLM_apply_e {ξ : R2} (hξ : ξ ≠ 0) {l : ℝ} (hl : l ≠ 0)
    (g0 c : ℝ) (b : Fin 2) :
    (g0 • (c • shearCLM ξ)) (e b) = (g0 * c * (l • ξ) b / ‖l • ξ‖ ^ 2) • perp (l • ξ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  ext j
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  fin_cases b <;> fin_cases j <;> simp [shearCLM, perp, e, EuclideanSpace.inner_single_right] <;>
      field_simp

/-- `Re(e^(iϑ) r) = cos ϑ · r` for real `r`. -/
theorem re_exp_I_mul_ofReal (ϑ r : ℝ) : (Complex.exp (Complex.I * ϑ) * (r : ℂ)).re =
    Real.cos ϑ * r := by
  rw [Complex.re_mul_ofReal, Complex.exp_re]
  simp

/-- For `K` jointly smooth on `[a, b] × ℝ²`, the time derivative of `s ↦ K(s, y)` within `[a, b]` is
the time direction of the derivative of `K`. -/
theorem biotSavart_iteratedDerivWithin_comm_aux_slice_t {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    {a b : ℝ} (K : ℝ → R2 → F') (hK : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K z.1 z.2) (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc a b) (y : R2) :
    HasDerivWithinAt (fun s ↦ K s y)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ K z.1 z.2) (Icc a b ×ˢ univ) (t, y) ((1 : ℝ), (0 : R2)))
        (Icc a b) t := by
  have hmaps : MapsTo (fun s : ℝ ↦ ((s, y) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ K z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ K z.1 z.2) (Icc a b ×ˢ univ) (t, y))
        (Icc a b ×ˢ univ) (t, y) :=
    (hK.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun s : ℝ ↦ ((s, y) : ℝ × R2)) ((1 : ℝ), (0 : R2)) (Icc a b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  exact hd.comp_hasDerivWithinAt t hι hmaps

/-- For `g` jointly smooth on `[a, b] × ℝ²`, the time derivative of the spatial derivative
`∇g(s)(x)` is the spatial derivative of the time derivative of `g`, by symmetry of second
derivatives. -/
theorem biotSavart_iteratedDerivWithin_comm_aux_comm {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    {a b : ℝ} (hab : a < b) (g : ℝ → R2 → F')
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ)) (s : ℝ)
    (hs : s ∈ Icc a b) (x : R2) :
    HasDerivWithinAt (fun s' ↦ fderiv ℝ (g s') x)
      (fderiv ℝ (fun y ↦ derivWithin (fun s' ↦ g s' y) (Icc a b) s) x) (Icc a b) s := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  have hmem : ((s, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨hs, mem_univ _⟩
  obtain ⟨DG, hDG⟩ : ∃ DG : ℝ → R2 → (ℝ × R2 →L[ℝ] F'),
      ∀ p y, DG p y = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ) (p, y) :=
        ⟨_, fun _ _ ↦ rfl⟩
  have hDGs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ DG z.1 z.2) (Icc a b ×ˢ univ) := by
    have h := ((contDiffOn_infty_iff_fderivWithin hT).1 hg).2
    refine h.congr (fun z _ ↦ ?_)
    rw [hDG]
  have hslx : ∀ s' ∈ Icc a b, ∀ y : R2, fderiv ℝ (g s') y =
      (DG s' y).comp (ContinuousLinearMap.inr ℝ ℝ R2) := by
    intro s' hs' y
    rw [hDG]
    exact ((Kit.fderiv_slice_contDiffOn g a b hg).1 s' hs' y).fderiv
  have hslt : ∀ y : R2, derivWithin (fun s' ↦ g s' y) (Icc a b) s = DG s y ((1 : ℝ), (0 : R2)) := by
    intro y
    rw [hDG]
    exact (biotSavart_iteratedDerivWithin_comm_aux_slice_t g hg s hs y).derivWithin (hU s hs)
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ × R2 →L[ℝ] (ℝ × R2 →L[ℝ] F'),
      D2 = fderivWithin ℝ (fun z : ℝ × R2 ↦ DG z.1 z.2) (Icc a b ×ˢ univ) (s, x) := ⟨_, rfl⟩
  have hD2' : D2 = fderivWithin ℝ (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ))
      (Icc a b ×ˢ univ) (s, x) := by cas
  have hsym : ∀ v w : ℝ × R2, D2 v w = D2 w v := by
    have h : IsSymmSndFDerivWithinAt ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ) (s, x) := by
      apply (hg (s, x) hmem).isSymmSndFDerivWithinAt (n := ∞)
        (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) hT _ hmem
      rw [closure_interior_Icc_prod_univ (X := R2) hab]
      exact hmem
    intro v w
    rw [hD2']
    exact h v w
  have hL0 : HasDerivWithinAt (fun s' ↦ DG s' x) (D2 ((1 : ℝ), (0 : R2))) (Icc a b) s := by
    rw [hD2]
    exact biotSavart_iteratedDerivWithin_comm_aux_slice_t DG hDGs s hs x
  have hL1 : HasDerivWithinAt (fun s' ↦ (DG s' x).comp (ContinuousLinearMap.inr ℝ ℝ R2))
      ((D2 ((1 : ℝ), (0 : R2))).comp (ContinuousLinearMap.inr ℝ ℝ R2)) (Icc a b) s := by
    have h := hL0.clm_comp (hasDerivWithinAt_const s (Icc a b) (ContinuousLinearMap.inr ℝ ℝ R2))
    simpa using h
  have hL : HasDerivWithinAt (fun s' ↦ fderiv ℝ (g s') x)
      ((D2 ((1 : ℝ), (0 : R2))).comp (ContinuousLinearMap.inr ℝ ℝ R2)) (Icc a b) s :=
    hL1.congr_of_mem (fun s' hs' ↦ hslx s' hs' x) hs
  have hR : fderiv ℝ (fun y ↦ derivWithin (fun s' ↦ g s' y) (Icc a b) s) x =
      (D2 ((1 : ℝ), (0 : R2))).comp (ContinuousLinearMap.inr ℝ ℝ R2) := by
    have hfun : (fun y ↦ derivWithin (fun s' ↦ g s' y) (Icc a b) s) = fun y ↦
        DG s y ((1 : ℝ), (0 : R2)) := by
      cas
    rw [hfun]
    have happ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ DG z.1 z.2 ((1 : ℝ), (0 : R2)))
        (Icc a b ×ˢ univ) :=
      hDGs.clm_apply contDiffOn_const
    have h1 :=
      ((Kit.fderiv_slice_contDiffOn (fun s' y ↦
          DG s' y ((1 : ℝ), (0 : R2))) a b happ).1 s hs x).fderiv
    rw [h1]
    have h2 : fderivWithin ℝ (fun z : ℝ × R2 ↦ DG z.1 z.2 ((1 : ℝ), (0 : R2)))
        (Icc a b ×ˢ univ) (s, x) =
        fun u ↦ D2 u ((1 : ℝ), (0 : R2)) := by
      have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ DG z.1 z.2) (Icc a b ×ˢ univ) (s, x) :=
        hDGs.differentiableOn (by simp) (s, x) hmem
      ext u
      rw [fderivWithin_clm_apply (hT _ hmem) hd (differentiableWithinAt_const _)]
      simp [fderivWithin_const_apply, hD2]
    ext u
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [h2]
    exact hsym _ _
  rw [hR]
  exact hL

/-- The Newton potential commutes with one time derivative, for a vorticity jointly smooth on
`[a, b] × ℝ²` and vanishing outside a fixed closed ball. -/
private theorem biotSavart_iteratedDerivWithin_comm_aux_newton {a b : ℝ} (hab : a < b)
    (om : ℝ → R2 → ℝ)
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ)) (ρ : ℝ)
    (hs0 : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0)
    (s : ℝ) (hs : s ∈ Icc a b) (x : R2) :
    HasDerivWithinAt (fun s' ↦ newtonPotential (om s') x)
      (newtonPotential (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s) x) (Icc a b) s := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  have hrepr : ∀ (f : R2 → ℝ) (x : R2), newtonPotential f x = ∫ y, Gfun y • f (x - y) := by
    intro f x
    rw [biotSavart_contDiff_param_aux1]
    unfold MeasureTheory.convolution
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → R2 → (ℝ × R2 →L[ℝ] ℝ),
      ∀ p y, G p y = fderivWithin ℝ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ) (p, y) :=
        ⟨_, fun _ _ ↦ rfl⟩
  have hGs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ) := by
    have h := ((contDiffOn_infty_iff_fderivWithin hT).1 hom).2
    refine h.congr (fun z _ ↦ ?_)
    rw [hG]
  have hFG : ∀ z ∈ Icc a b ×ˢ (univ : Set R2),
      HasFDerivWithinAt (fun w : ℝ × R2 ↦ om w.1 w.2) (G z.1 z.2) (Icc a b ×ˢ univ) z := by
    intro z hz
    rw [hG]
    exact (hom.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hsG : ∀ p ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) ρ → G p y = 0 := by
    intro p hp y hy
    rw [hG]
    exact Kit.paramKernel_contDiffOn_aux0 (Icc a b) hU om ρ hs0 p hp y hy
  have hder := Kit.paramKernel_contDiffOn_aux1 (Icc a b) (convex_Icc a b) isClosed_Icc Gfun
      Gfun_locallyIntegrable
    om G ρ hom.continuousOn hGs.continuousOn hFG hs0 hsG (s, x) ⟨hs, mem_univ _⟩
  have hι : HasDerivWithinAt (fun s' : ℝ ↦ ((s', x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) (Icc a b) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)).hasDerivWithinAt
  have hmaps : MapsTo (fun s' : ℝ ↦ ((s', x) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s' hs' ↦ ⟨hs', mem_univ _⟩
  have hcomp := hder.comp_hasDerivWithinAt s hι hmaps
  have hGsl : Continuous (G s) := by
    have h := hGs.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y (_ : y ∈ (univ : Set R2)) ↦ (⟨hs, mem_univ y⟩ : (s, y) ∈ Icc a b ×ˢ (univ : Set R2)))
    exact continuousOn_univ.1 h
  have hint : Integrable (fun y ↦ Gfun y • G s (x - y)) volume :=
    Kit.paramKernel_contDiffOn_auxInt Gfun Gfun_locallyIntegrable (G s) hGsl ρ (hsG s hs) x
  have heval : (∫ y, Gfun y • G s (x - y)) ((1 : ℝ), (0 : R2)) =
      newtonPotential (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s) x := by
    rw [ContinuousLinearMap.integral_apply hint, hrepr]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change (Gfun y • G s (x - y)) ((1 : ℝ), (0 : R2)) =
        Gfun y • derivWithin (fun s' ↦ om s' (x - y)) (Icc a b) s
    rw [_root_.smul_apply, hG,
      (biotSavart_iteratedDerivWithin_comm_aux_slice_t om hom s hs (x - y)).derivWithin (hU s hs)]
  have hfun : (fun s' ↦ newtonPotential (om s') x) = fun s' ↦ ∫ y, Gfun y • om s' (x - y) := by
    cas
  rw [hfun, ← heval]
  exact hcomp

/-- The Biot-Savart velocity commutes with one time derivative, for a vorticity jointly smooth on
`[a, b] × ℝ²` and vanishing outside a fixed closed ball. -/
private theorem biotSavart_iteratedDerivWithin_comm_aux_bs {a b : ℝ} (hab : a < b) (om : ℝ → R2 → ℝ)
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ)) (ρ : ℝ)
    (hs0 : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0)
    (s : ℝ) (hs : s ∈ Icc a b) (x : R2) :
    HasDerivWithinAt (fun s' ↦ biotSavart (om s') x)
      (biotSavart (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s) x) (Icc a b) s := by
  have hN : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ newtonPotential (om z.1) z.2) (Icc a b ×ˢ univ) :=
    (Kit.biotSavart_contDiffOn_Icc a b hab om ρ hom hs0).1
  have hC := biotSavart_iteratedDerivWithin_comm_aux_comm hab (fun s' y ↦
      newtonPotential (om s') y) hN s hs x
  have hD : (fun y ↦ derivWithin (fun s' ↦ newtonPotential (om s') y) (Icc a b) s) =
      newtonPotential (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s) := by
    funext y
    exact (biotSavart_iteratedDerivWithin_comm_aux_newton hab om hom ρ hs0 s hs y).derivWithin
        (uniqueDiffOn_Icc hab s hs)
  rw [hD] at hC
  have h0 := hC.clm_apply (hasDerivWithinAt_const s (Icc a b) (e 0))
  have h1 := hC.clm_apply (hasDerivWithinAt_const s (Icc a b) (e 1))
  have h := (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))
  simp only [map_zero, add_zero] at h
  exact h

/-- For a vorticity jointly smooth on `[a, b] × ℝ²` and supported in a fixed closed ball, each
component of its Biot-Savart velocity is jointly smooth, and the `n`-th time derivative of the
velocity at a point is the Biot-Savart velocity of the `n`-th time derivative of the vorticity. -/
theorem biotSavart_iteratedDerivWithin_comm {a b : ℝ} (hab : a < b) (om : ℝ → R2 → ℝ)
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ)) (ρ : ℝ)
    (hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.closedBall 0 ρ) (n : ℕ) :
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ biotSavart (om z.1) z.2 i) (Icc a b ×ˢ univ)) ∧
    ∀ s ∈ Icc a b, ∀ x : R2, ∀ i : Fin 2,
      iteratedDerivWithin n (fun s' ↦ biotSavart (om s') x i) (Icc a b) s =
        biotSavart (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s) x i := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  have hs0 : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0 :=
    fun s hs x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp s hs h))
  refine ⟨(Kit.biotSavart_contDiffOn_Icc a b hab om ρ hom hs0).2.2, ?_⟩
  have key : ∀ m : ℕ, ∀ (om : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0) →
      ∀ s ∈ Icc a b, ∀ x : R2, ∀ i : Fin 2,
        iteratedDerivWithin m (fun s' ↦ biotSavart (om s') x i) (Icc a b) s =
          biotSavart (fun y ↦ iteratedDerivWithin m (fun s' ↦ om s' y) (Icc a b) s) x i := by
    intro m
    induction m with
    | zero =>
      intro om _ _ s _ x i
      simp only [iteratedDerivWithin_zero]
    | succ m ih =>
      intro om hom hs0 s hs x i
      have hom₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s' ↦ om s' z.2) (Icc a b) z.1)
          (Icc a b ×ˢ univ) := by
        have hG1 := (((contDiffOn_infty_iff_fderivWithin hT).1 hom).2).clm_apply
          (contDiffOn_const (c := ((1 : ℝ), (0 : R2))))
        refine hG1.congr ?_
        rintro ⟨s', y⟩ ⟨hs', -⟩
        exact (biotSavart_iteratedDerivWithin_comm_aux_slice_t om hom s' hs' y).derivWithin
            (hU s' hs')
      have hs0₁ : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
          derivWithin (fun s' ↦ om s' x) (Icc a b) s = 0 := by
        intro s hs x hx
        have h : EqOn (fun s' ↦ om s' x) (fun _ ↦ (0 : ℝ)) (Icc a b) := fun s' hs' ↦ hs0 s' hs' x hx
        rw [derivWithin_congr h (h hs), derivWithin_fun_const]
        rfl
      rw [iteratedDerivWithin_succ']
      have hcongr : EqOn (derivWithin (fun s' ↦ biotSavart (om s') x i) (Icc a b))
          (fun s' ↦ biotSavart (fun y ↦ derivWithin (fun s'' ↦ om s'' y) (Icc a b) s') x i)
            (Icc a b) := by
        intro s' hs'
        have h := biotSavart_iteratedDerivWithin_comm_aux_bs hab om hom ρ hs0 s' hs' x
        have hi :=
          ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s' h).derivWithin
          (hU s' hs')
        simpa [Function.comp_def] using hi
      rw [iteratedDerivWithin_congr hcongr hs,
        ih (fun s' y ↦ derivWithin (fun s'' ↦ om s'' y) (Icc a b) s') hom₁ hs0₁ s hs x i]
      simp only [iteratedDerivWithin_succ']
  exact fun s hs x i ↦ key n om hom hs0 s hs x i

/-- One step of `biotSavart_fderiv_param`: the time derivative of the velocity gradient at the
origin is the velocity gradient at the origin of the Biot-Savart velocity of the time derivative of
the vorticity. -/
private theorem biotSavart_fderiv_param_aux_step {a b : ℝ} (hab : a < b) (om : ℝ → R2 → ℝ)
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ)) (ρ : ℝ)
    (hs0 : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0)
    (s : ℝ) (hs : s ∈ Icc a b) :
    derivWithin (fun s' ↦ fderiv ℝ (biotSavart (om s')) 0) (Icc a b) s =
      fderiv ℝ (biotSavart (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s)) 0 := by
  have hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ biotSavart (om z.1) z.2) (Icc a b ×ˢ univ) :=
    (Kit.biotSavart_contDiffOn_Icc a b hab om ρ hom hs0).2.1
  have hC := biotSavart_iteratedDerivWithin_comm_aux_comm hab (fun s' y ↦
      biotSavart (om s') y) hΦ s hs 0
  have hE : (fun y ↦ derivWithin (fun s' ↦ biotSavart (om s') y) (Icc a b) s) =
      biotSavart (fun y ↦ derivWithin (fun s' ↦ om s' y) (Icc a b) s) := by
    funext y
    exact (biotSavart_iteratedDerivWithin_comm_aux_bs hab om hom ρ hs0 s hs y).derivWithin
      (uniqueDiffOn_Icc hab s hs)
  rw [hE] at hC
  exact hC.derivWithin (uniqueDiffOn_Icc hab s hs)

/-- For a vorticity jointly smooth on `[a, b] × ℝ²` and supported in a fixed closed ball, the
velocity gradient at the origin is smooth in time, and its `n`-th time derivative is the velocity
gradient at the origin of the Biot-Savart velocity of the `n`-th time derivative of the
vorticity. -/
theorem biotSavart_fderiv_param {a b : ℝ} (hab : a < b) (om : ℝ → R2 → ℝ)
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ)) (ρ : ℝ)
    (hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.closedBall (0 : R2) ρ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (biotSavart (om s)) 0) (Icc a b) ∧
    ∀ s ∈ Icc a b, iteratedDerivWithin n (fun s' ↦ fderiv ℝ (biotSavart (om s')) 0) (Icc a b) s =
      fderiv ℝ (biotSavart (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s)) 0 := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  have hs0 : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0 :=
    fun s hs x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp s hs h))
  have hsm : ∀ (om : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (biotSavart (om s)) 0) (Icc a b) := by
    intro om hom hs0
    have hΦ := (Kit.biotSavart_contDiffOn_Icc a b hab om ρ hom hs0).2.1
    have hD := (Kit.fderiv_slice_contDiffOn (fun s y ↦ biotSavart (om s) y) a b hΦ).2
    exact hD.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ (0 : R2)⟩)
  refine ⟨hsm om hom hs0, ?_⟩
  have key : ∀ m : ℕ, ∀ (om : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → om s x = 0) →
      ∀ s ∈ Icc a b, iteratedDerivWithin m (fun s' ↦ fderiv ℝ (biotSavart (om s')) 0) (Icc a b) s =
        fderiv ℝ (biotSavart (fun y ↦ iteratedDerivWithin m (fun s' ↦ om s' y) (Icc a b) s)) 0 := by
    intro m
    induction m with
    | zero =>
      intro om _ _ s _
      simp only [iteratedDerivWithin_zero]
    | succ m ih =>
      intro om hom hs0 s hs
      have hom₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s' ↦ om s' z.2) (Icc a b) z.1)
          (Icc a b ×ˢ univ) := by
        have hG1 := (((contDiffOn_infty_iff_fderivWithin hT).1 hom).2).clm_apply
          (contDiffOn_const (c := ((1 : ℝ), (0 : R2))))
        refine hG1.congr ?_
        rintro ⟨s', y⟩ ⟨hs', -⟩
        exact (biotSavart_iteratedDerivWithin_comm_aux_slice_t om hom s' hs' y).derivWithin
            (hU s' hs')
      have hs0₁ : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
          derivWithin (fun s' ↦ om s' x) (Icc a b) s = 0 := by
        intro s hs x hx
        have h : EqOn (fun s' ↦ om s' x) (fun _ ↦ (0 : ℝ)) (Icc a b) := fun s' hs' ↦ hs0 s' hs' x hx
        rw [derivWithin_congr h (h hs), derivWithin_fun_const]
        rfl
      rw [iteratedDerivWithin_succ']
      have hcongr : EqOn (derivWithin (fun s' ↦ fderiv ℝ (biotSavart (om s')) 0) (Icc a b))
          (fun s' ↦ fderiv ℝ (biotSavart (fun y ↦ derivWithin (fun s'' ↦ om s'' y) (Icc a b) s')) 0)
            (Icc a b) :=
        fun s' hs' ↦ biotSavart_fderiv_param_aux_step hab om hom ρ hs0 s' hs'
      rw [iteratedDerivWithin_congr hcongr hs,
        ih (fun s' y ↦ derivWithin (fun s'' ↦ om s'' y) (Icc a b) s') hom₁ hs0₁ s hs]
      simp only [iteratedDerivWithin_succ']
  exact key n om hom hs0

/-- A smooth vorticity supported in the ball of radius `ρ` with `C^1` norm at most `A` has a
Biot-Savart velocity gradient of norm at most `16 ρ A` at every point. -/
theorem biotSavart_fderiv_node_le (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hs : tsupport F ⊆ Metric.ball (0 : R2) ρ) (A : ℝ) (hA : 0 ≤ A)
    (hF1 : Analysis.cnorm 1 F ≤ ENNReal.ofReal A)
    (x : R2) : ‖fderiv ℝ (biotSavart F) x‖ ≤ 16 * ρ * A := by
  have hP := Lit.potential_theory_R2
  have hc : HasCompactSupport F :=
    (isCompact_closedBall (0 : R2) ρ).of_isClosed_subset (isClosed_tsupport F)
      (hs.trans Metric.ball_subset_closedBall)
  have hvel := velCnorm_biotSavart_le F hF ρ hρ hs 1 A hA hF1
  have hV : cnormV 1 (biotSavart F) ≤ ENNReal.ofReal (4 * ρ * A) := by
    have h' : velCnorm 1 (biotSavart F) ≤ ENNReal.ofReal (4 * ρ * A) := hvel.trans_eq (by ring_nf)
    unfold velCnorm at h'
    exact max_le (le_self_add.trans h') (le_add_self.trans h')
  have hpd := (abs_le_of_cnormV_le (v := biotSavart F) (b := 4 * ρ * A) (by positivity)).2 hV x
  have hdiff : DifferentiableAt ℝ (biotSavart F) x :=
    ((biotSavart_contDiff hP F hF hc).differentiable (by simp)).differentiableAt
  exact (norm_fderiv_le_four_mul hdiff (by positivity) (fun i k ↦ hpd i k)).trans_eq (by ring)

end Layer
end BoussinesqBlowup
