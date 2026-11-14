/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Hypotheses
public import BoussinesqBlowup.Original.Layer.Products
import BoussinesqBlowup.Analysis.Kit
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The local expansion of the velocity of a packet

For a packet `g cos (N l X + ϑ)` with an envelope `g` supported in the ball of radius `ℓ'`, the
stream function `psiK` is `Re (A_K e^(i(N l X + ϑ)))`, where the amplitudes `parA k` solve the
Laplacian order by order. Its Laplacian is the packet plus a remainder `rK`
(`lap_psiK_eq_packet_add_rK`, from `lapC_mul_exp_phase`), so the Biot–Savart velocity of the packet
minus the rotated gradient `uK` of `psiK` is minus the Biot–Savart velocity of `rK`
(`biotSavart_packet_sub_uK`). Defines the sine and cosine parts `vS`, `vC` of `uK` and the
difference `wS` of the sine part with the frozen velocity, which has no cosine part. The Leibniz
and reciprocal bounds and the smooth extension `exists_smooth_inv_gradSq` of `1/|∇X|²` prepare the
size estimates.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The gradient `(∂₀X, ∂₁X)` of a function of the plane as a vector. -/
@[expose] def gradV (X : R2 → ℝ) (x : R2) : R2 := (pd 0 X x) • e 0 + (pd 1 X x) • e 1

/-- The part of the sine coefficient of `uK` along the rotated phase gradient,
`-N l Re A_K ∇^⊥X`. -/
@[expose] def vParS (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  (-(N * l * (parAK N (phiL l X) g K x).re)) • perpGrad X x

/-- The part of the cosine coefficient of `uK` along the rotated phase gradient,
`-N l Im A_K ∇^⊥X`. -/
@[expose] def vParC (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  (-(N * l * (parAK N (phiL l X) g K x).im)) • perpGrad X x

/-- The part of the sine coefficient of `uK` that comes from differentiating the amplitude,
`-∇^⊥ Im A_K`. -/
@[expose] def vPerpS (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  -perpGrad (fun y ↦ (parAK N (phiL l X) g K y).im) x

/-- The part of the cosine coefficient of `uK` that comes from differentiating the amplitude,
`∇^⊥ Re A_K`. -/
@[expose] def vPerpC (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  perpGrad (fun y ↦ (parAK N (phiL l X) g K y).re) x

/-- The coefficient of `sin (N l X + ϑ)` in the local velocity `uK`, `vParS + vPerpS`. -/
@[expose] def vS (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  vParS N l X g K x + vPerpS N l X g K x

/-- The coefficient of `cos (N l X + ϑ)` in the local velocity `uK`, `vParC + vPerpC`. -/
@[expose] def vC (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  vParC N l X g K x + vPerpC N l X g K x

/-- The sine coefficient of `uK` minus that of the frozen velocity `uFr`, the plane wave velocity
`g/|lN∇X(0)|² (lN∇X(0))^⊥` at the wave vector of the origin. -/
@[expose] def wS (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  vS N l X g K x - (g x / ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2) • perp ((l : ℝ) • (N • gradV X 0))

/-- The complex partial derivative of a sum of differentiable functions is the sum of the partial
derivatives. -/
theorem pdC_add_apply {f g : R2 → ℂ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdC i (fun y ↦ f y + g y) x = pdC i f x + pdC i g x := by
  unfold pdC; rw [fderiv_fun_add hf hg]; rfl

/-- Product rule for complex partial derivatives. -/
theorem pdC_mul_apply {f g : R2 → ℂ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdC i (fun y ↦ f y * g y) x = pdC i f x * g x + f x * pdC i g x := by
  unfold pdC; rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- The derivative of `c · (N ψ)` as a complex valued function is `c` times the real derivative of
`N ψ`. -/
private theorem lemma42_lap_formula_ofReal_aux {ψ : R2 → ℝ} {x : R2} (c : ℂ) (N : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasFDerivAt (fun y ↦ c * ((N * ψ y : ℝ) : ℂ))
      (c • Complex.ofRealCLM.comp (N • fderiv ℝ ψ x)) x := by
  have h1 : HasFDerivAt (fun y ↦ N * ψ y) (N • fderiv ℝ ψ x) x := hψ.hasFDerivAt.const_mul N
  have h2 : HasFDerivAt (fun y ↦ ((N * ψ y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (N • fderiv ℝ ψ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  exact h2.const_mul c

/-- The complex partial derivative of `c · (N ψ)` is `c · N ∂ᵢψ`. -/
theorem pdC_const_mul_ofReal {ψ : R2 → ℝ} {x : R2} (i : Fin 2) (c : ℂ) (N : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ c * ((N * ψ y : ℝ) : ℂ)) x ∧
    pdC i (fun y ↦ c * ((N * ψ y : ℝ) : ℂ)) x = c * ((N * pd i ψ x : ℝ) : ℂ) := by
  have h := lemma42_lap_formula_ofReal_aux c N hψ
  refine ⟨h.differentiableAt, ?_⟩
  unfold pdC pd; rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

/-- The partial derivative of `e^(i N ψ)` is `e^(i N ψ) · i N ∂ᵢψ`. -/
theorem pdC_exp_I_mul {ψ : R2 → ℝ} {x : R2} (i : Fin 2) (N : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * ((N * ψ y : ℝ) : ℂ))) x ∧
    pdC i (fun y ↦ Complex.exp (Complex.I * ((N * ψ y : ℝ) : ℂ))) x =
      Complex.exp (Complex.I * ((N * ψ x : ℝ) : ℂ)) * (Complex.I * ((N * pd i ψ x : ℝ) : ℂ)) := by
  have h := (lemma42_lap_formula_ofReal_aux Complex.I N hψ).cexp
  refine ⟨h.differentiableAt, ?_⟩
  unfold pdC pd; rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

/-- The second partial derivative `∂ᵢ∂ᵢ (a e^(i N φ))` is `e^(i N φ)` times
`∂ᵢ∂ᵢa + 2 i N ∂ᵢφ ∂ᵢa + i N a ∂ᵢ∂ᵢφ - N² (∂ᵢφ)² a`. -/
private theorem lemma42_lap_formula_dir_aux (N : ℝ) (φ : R2 → ℝ) (a : R2 → ℂ) (hφ : ContDiff ℝ 2 φ)
    (ha : ContDiff ℝ 2 a) (i : Fin 2) (x : R2) :
    pdC i (pdC i (fun y ↦ a y * Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ)))) x =
      Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) *
        (pdC i (pdC i a) x + 2 * Complex.I * N * ((pd i φ x : ℂ) * pdC i a x)
          + Complex.I * N * a x * (pd i (pd i φ) x : ℂ) -
            ((N ^ 2 * pd i φ x ^ 2 : ℝ) : ℂ) * a x) := by
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hφd : Differentiable ℝ φ := hφ.differentiable h2
  have had : Differentiable ℝ a := ha.differentiable h2
  have hpdφ : Differentiable ℝ (fun y ↦ pd i φ y) := by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y (e i)) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  have hpda : Differentiable ℝ (fun y ↦ pdC i a y) := by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ a y (e i)) :=
      (ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact h1.differentiable (by norm_num)
  set E : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))
  set c : R2 → ℂ := fun y ↦ Complex.I * ((N * pd i φ y : ℝ) : ℂ) with hc
  have hEd : ∀ y, DifferentiableAt ℝ E y := fun y ↦ (pdC_exp_I_mul i N (hφd y)).1
  have hEp : ∀ y, pdC i E y = E y * c y := fun y ↦ (pdC_exp_I_mul i N (hφd y)).2
  have hcd : DifferentiableAt ℝ c x := (pdC_const_mul_ofReal i Complex.I N (hpdφ x)).1
  have hcp : pdC i c x = Complex.I * ((N * pd i (fun y ↦ pd i φ y) x : ℝ) : ℂ) :=
    (pdC_const_mul_ofReal i Complex.I N (hpdφ x)).2
  have step1 : pdC i (fun y ↦ a y * E y) = fun y ↦ pdC i a y * E y + a y * (E y * c y) := by
    funext y; rw [pdC_mul_apply i (had y) (hEd y), hEp y]
  have hEc : DifferentiableAt ℝ (fun y ↦ E y * c y) x := (hEd x).fun_mul hcd
  rw [step1, pdC_add_apply i ((hpda x).fun_mul (hEd x)) ((had x).fun_mul hEc),
    pdC_mul_apply i (hpda x) (hEd x), pdC_mul_apply i (had x) hEc,
    pdC_mul_apply i (hEd x) hcd, hEp x, hcp]
  have hpd : pd i (fun y ↦ pd i φ y) x = pd i (pd i φ) x := rfl
  rw [hpd, show Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) = E x from rfl]
  simp only [hc]
  push_cast
  linear_combination (E x * a x * (N : ℂ) ^ 2 * (pd i φ x : ℂ) ^ 2) * Complex.I_mul_I

/-- The Laplacian of a modulated wave: `Δ (a e^(i N φ)) = e^(i N φ) (parT N φ a - N² |∇φ|² a)`, for
`a` and `φ` of class `C²`. -/
theorem lapC_mul_exp_phase (N : ℝ) (φ : R2 → ℝ) (a : R2 → ℂ) (hφ : ContDiff ℝ 2 φ)
    (ha : ContDiff ℝ 2 a) (x : R2) :
    lapC (fun y ↦ a y * Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))) x =
      Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) *
        (parT N φ a x - ((N ^ 2 * gradSq φ x : ℝ) : ℂ) * a x) := by
  unfold lapC
  rw [lemma42_lap_formula_dir_aux N φ a hφ ha 0 x, lemma42_lap_formula_dir_aux N φ a hφ ha 1 x]
  unfold parT lapC lap gradSq
  push_cast
  ring

/-- A complex partial derivative of a smooth function is smooth, with support in the support of the
function. -/
theorem contDiff_pdC_tsupport_subset {a : R2 → ℂ} (ha : ContDiff ℝ ∞ a) (i : Fin 2) :
    ContDiff ℝ ∞ (pdC i a) ∧ tsupport (pdC i a) ⊆ tsupport a := by
  refine ⟨?_, tsupport_fderiv_apply_subset ℝ (e i)⟩
  rw [contDiff_infty] at ha ⊢
  intro n
  exact ((ha (n + 1)).fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

/-- Off the support of `a` its complex partial derivatives vanish. -/
theorem pdC_eq_zero_of_notMem_tsupport {a : R2 → ℂ} {x : R2} (hx : x ∉ tsupport a) (i : Fin 2) :
    pdC i a x = 0 := by
  unfold pdC; rw [fderiv_of_notMem_tsupport ℝ hx]; rfl

/-- `parT N φ a` is smooth and vanishes off the support of `a`, for smooth `φ` and `a`. -/
theorem contDiff_parT (N : ℝ) {φl : R2 → ℝ} (hφ : ContDiff ℝ ∞ φl) {a : R2 → ℂ}
    (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (parT N φl a) ∧ ∀ x, x ∉ tsupport a → parT N φl a x = 0 := by
  have hofR : ∀ {ψ : R2 → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ (fun y ↦ (ψ y : ℂ)) :=
    fun hψ ↦ Complex.ofRealCLM.contDiff.comp hψ
  constructor
  · unfold parT lapC
    have h0 := contDiff_pdC_tsupport_subset ha 0
    have h1 := contDiff_pdC_tsupport_subset ha 1
    have h00 := (contDiff_pdC_tsupport_subset h0.1 0).1
    have h11 := (contDiff_pdC_tsupport_subset h1.1 1).1
    have hp0 := hofR (contDiff_top_partialDeriv (i := 0) hφ)
    have hp1 := hofR (contDiff_top_partialDeriv (i := 1) hφ)
    have hlap : ContDiff ℝ ∞ (fun y ↦ (lap φl y : ℂ)) := by
      unfold lap
      exact hofR ((contDiff_top_partialDeriv (i := 0) (contDiff_top_partialDeriv (i := 0) hφ)).add
        (contDiff_top_partialDeriv (i := 1) (contDiff_top_partialDeriv (i := 1) hφ)))
    exact ((h00.add h11).add ((contDiff_const.mul ((hp0.mul h0.1).add (hp1.mul h1.1))))).add
      (((contDiff_const.mul ha)).mul hlap)
  · intro x hx
    have hx0 : ∀ i, x ∉ tsupport (pdC i a) := fun i h ↦ hx ((contDiff_pdC_tsupport_subset ha i).2 h)
    unfold parT lapC
    rw [pdC_eq_zero_of_notMem_tsupport (hx0 0), pdC_eq_zero_of_notMem_tsupport (hx0 1),
      pdC_eq_zero_of_notMem_tsupport hx 0, pdC_eq_zero_of_notMem_tsupport hx 1,
      image_eq_zero_of_notMem_tsupport hx]
    ring

/-- A function smooth on an open set that contains its support is smooth everywhere. -/
theorem contDiff_of_contDiffOn_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : R2 → F} {U : Set R2}
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hsupp : tsupport a ⊆ U) : ContDiff ℝ ∞ a := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ha.contDiffAt (hU.mem_nhds hx)
  · have hx' : x ∉ tsupport a := fun h ↦ hx (hsupp h)
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hx'

/-- A linear form on the plane that vanishes on `e₀` and `e₁` is zero. -/
theorem clm_eq_zero_of_apply_e (L : R2 →L[ℝ] ℝ) (h0 : L (e 0) = 0) (h1 : L (e 1) = 0) :
    L = 0 := by
  ext v
  have hv : v = (v 0) • e 0 + (v 1) • e 1 := by
    ext j; fin_cases j <;> simp [e]
  rw [hv, map_add, map_smul, map_smul, h0, h1]; simp

/-- Under `PhaseHyp`, the scaled phase `l X` is smooth and its gradient does not vanish on the ball
of radius `2ℓ'`. -/
private theorem lemma42_lap_psiK_den_aux (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ')
    (l : ℕ) (hl : 1 ≤ l) :
    ContDiff ℝ ∞ (phiL l X) ∧ ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), gradSq (phiL l X) y ≠ 0 := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hXs : ContDiff ℝ ∞ X := by
    rw [hXG, hrepr]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  refine ⟨contDiff_const.mul hXs, fun y hy ↦ ?_⟩
  have hband := (hx_grad_band X M γ CX ℓ' h l y hy).1
  have hl3 : (0 : ℝ) < (l : ℝ) / 3 := by positivity
  have hne : fderiv ℝ (phiL l X) y ≠ 0 := by
    intro h0; unfold gradSize at hband; rw [h0, norm_zero] at hband; linarith
  intro h0
  unfold gradSq at h0
  have h00 : pd 0 (phiL l X) y = 0 := by nlinarith
  have h11 : pd 1 (phiL l X) y = 0 := by nlinarith
  exact hne (clm_eq_zero_of_apply_e _ h00 h11)

/-- Under `PhaseHyp`, the denominator `N² |∇(l X)|²` of the amplitudes is smooth and nonzero on the
ball of radius `2ℓ'`. -/
theorem contDiff_amplitude_denominator (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) :
    ContDiff ℝ ∞ (phiL l X) ∧
    ContDiff ℝ ∞ (fun y ↦ (((N ^ 2 * gradSq (phiL l X) y : ℝ)) : ℂ)) ∧
    ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), (((N ^ 2 * gradSq (phiL l X) y : ℝ)) : ℂ) ≠ 0 := by
  obtain ⟨hφ, hne⟩ := lemma42_lap_psiK_den_aux X M γ CX ℓ' h l hl
  have hgs : ContDiff ℝ ∞ (gradSq (phiL l X)) := by
    unfold gradSq
    exact ((contDiff_top_partialDeriv (i := 0) hφ).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hφ).pow 2)
  refine ⟨hφ, Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hgs), fun y hy ↦ ?_⟩
  rw [Complex.ofReal_ne_zero]
  exact mul_ne_zero (pow_ne_zero 2 (by linarith)) (hne y hy)

/-- Every amplitude `parA k` of a smooth envelope supported in the ball of radius `ℓ'` is smooth
with support in that of the envelope. Induction step for `contDiff_parA_re_im`. -/
theorem contDiff_parA_tsupport_subset (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k : ℕ, ContDiff ℝ ∞ (parA N (phiL l X) g k) ∧ tsupport (parA N (phiL l X) g k) ⊆
      tsupport g := by
  obtain ⟨hφ, hD, hDne⟩ := contDiff_amplitude_denominator X M γ CX ℓ' h N hN l hl
  set U : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hUo : IsOpen U := Metric.isOpen_ball
  have hgU : tsupport g ⊆ U := hsupp.trans (Metric.ball_subset_ball (by linarith [h.ℓ'_pos]))
  have hinv : ContDiffOn ℝ ∞ (fun y ↦ ((((N ^ 2 * gradSq (phiL l X) y : ℝ)) : ℂ))⁻¹) U :=
    hD.contDiffOn.inv hDne
  intro k
  induction k with
  | zero =>
      have hsup : tsupport (parA N (phiL l X) g 0) ⊆ tsupport g := by
        apply closure_mono
        intro x hx
        rw [Function.mem_support] at hx ⊢
        contrapose! hx
        change -((g x : ℂ) / ((N ^ 2 * gradSq (phiL l X) x : ℝ) : ℂ)) = 0
        rw [hx]; simp
      refine ⟨contDiff_of_contDiffOn_tsupport_subset hUo ?_ (hsup.trans hgU), hsup⟩
      have hgc : ContDiff ℝ ∞ (fun y ↦ (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
      have := (hgc.contDiffOn.mul hinv).neg
      refine this.congr fun y _ ↦ ?_
      change -((g y : ℂ) / ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ)) = _
      rw [div_eq_mul_inv]
  | succ k ih =>
      obtain ⟨hk, hks⟩ := ih
      obtain ⟨hT, hT0⟩ := contDiff_parT N hφ hk
      have hsup : tsupport (parA N (phiL l X) g (k + 1)) ⊆ tsupport g := by
        refine (closure_mono ?_).trans ((closure_minimal le_rfl (isClosed_tsupport _)).trans hks)
        intro x hx
        rw [Function.mem_support] at hx
        by_contra hx'
        apply hx
        change parT N (phiL l X) (parA N (phiL l X) g k) x /
            ((N ^ 2 * gradSq (phiL l X) x : ℝ) : ℂ) = 0
        rw [hT0 x hx', zero_div]
      refine ⟨contDiff_of_contDiffOn_tsupport_subset hUo ?_ (hsup.trans hgU), hsup⟩
      have := hT.contDiffOn.mul hinv
      refine this.congr fun y _ ↦ ?_
      change parT N (phiL l X) (parA N (phiL l X) g k) y /
          ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]

/-- The real and imaginary parts of a smooth complex function are smooth, with supports in its
support. -/
theorem contDiff_re_im_tsupport_subset (a : R2 → ℂ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x ↦ (a x).re) ∧ ContDiff ℝ ∞ (fun x ↦ (a x).im) ∧
    tsupport (fun x ↦ (a x).re) ⊆ tsupport a ∧ tsupport (fun x ↦ (a x).im) ⊆ tsupport a := by
  refine ⟨Complex.reCLM.contDiff.comp ha, Complex.imCLM.contDiff.comp ha,
    closure_mono fun x hx ↦ ?_, closure_mono fun x hx ↦ ?_⟩
  · rw [Function.mem_support] at hx ⊢; contrapose! hx; simp [hx]
  · rw [Function.mem_support] at hx ⊢; contrapose! hx; simp [hx]

/-- Under `PhaseHyp`, the real and imaginary parts of each amplitude `parA k` of a smooth envelope
`g` supported in the ball of radius `ℓ'` are smooth and supported in the support of `g`. -/
theorem contDiff_parA_re_im (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (k : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ (parA N (phiL l X) g k x).re) ∧
      ContDiff ℝ ∞ (fun x ↦ (parA N (phiL l X) g k x).im) ∧
      tsupport (fun x ↦ (parA N (phiL l X) g k x).re) ⊆ tsupport g ∧
      tsupport (fun x ↦ (parA N (phiL l X) g k x).im) ⊆ tsupport g := by
  obtain ⟨hk, hks⟩ := contDiff_parA_tsupport_subset X M γ CX ℓ' h N hN l hl g hg hsupp k
  obtain ⟨h1, h2, h3, h4⟩ := contDiff_re_im_tsupport_subset _ hk
  exact ⟨h1, h2, h3.trans hks, h4.trans hks⟩

/-- A complex function whose real and imaginary parts are `C^n` is `C^n`. -/
theorem contDiff_of_re_im {a : R2 → ℂ} {n : WithTop ℕ∞}
    (hre : ContDiff ℝ n (fun x ↦ (a x).re)) (him : ContDiff ℝ n (fun x ↦ (a x).im)) :
    ContDiff ℝ n a := by
  have h : ContDiff ℝ n (fun x ↦ ((a x).re : ℂ) + ((a x).im : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hre).add
      ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
  have ha : a = fun x ↦ ((a x).re : ℂ) + ((a x).im : ℂ) * Complex.I :=
    funext fun x ↦ (Complex.re_add_im (a x)).symm
  rw [ha]; exact h

/-- Complex partial derivatives of smooth functions are smooth. -/
theorem contDiff_pdC {a : R2 → ℂ} (ha : ContDiff ℝ ∞ a) (i : Fin 2) :
    ContDiff ℝ ∞ (pdC i a) :=
  (contDiff_pdC_tsupport_subset ha i).1

/-- The partial derivative of the real part of a differentiable complex function is the real part of
its complex partial derivative. -/
theorem pd_re_apply_eq_re_pdC {f : R2 → ℂ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) : pd i (fun y ↦ (f y).re) x = (pdC i f x).re := by
  unfold pd pdC
  rw [show (fun y ↦ (f y).re) = Complex.reCLM ∘ f from rfl,
    fderiv_comp x Complex.reCLM.differentiableAt hf, Complex.reCLM.fderiv]
  rfl

/-- The real partial derivative of the real part of `f` is the real part of the complex partial
derivative. -/
theorem pd_re_eq_re_pdC {f : R2 → ℂ} (hf : Differentiable ℝ f) (i : Fin 2) :
    pd i (fun y ↦ (f y).re) = fun y ↦ (pdC i f y).re :=
  funext fun y ↦ pd_re_apply_eq_re_pdC (hf y) i

/-- The Laplacian of the real part of a smooth complex function is the real part of its complex
Laplacian. -/
private theorem lemma42_lap_psiK_relap_aux {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f) (x : R2) :
    lap (fun y ↦ (f y).re) x = (lapC f x).re := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : Differentiable ℝ f := hf.differentiable hinf
  have hd0 : Differentiable ℝ (pdC 0 f) := (contDiff_pdC hf 0).differentiable hinf
  have hd1 : Differentiable ℝ (pdC 1 f) := (contDiff_pdC hf 1).differentiable hinf
  unfold lap lapC
  rw [pd_re_eq_re_pdC hd 0, pd_re_eq_re_pdC hd 1,
    pd_re_eq_re_pdC hd0 0, pd_re_eq_re_pdC hd1 1]
  simp

/-- Complex partial derivatives are additive on differentiable functions. -/
theorem pdC_add {a b : R2 → ℂ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (i : Fin 2) : pdC i (fun y ↦ a y + b y) = fun y ↦ pdC i a y + pdC i b y := by
  funext y; unfold pdC; rw [fderiv_fun_add (ha y) (hb y)]; rfl

/-- `parT N φ` is additive on smooth amplitudes. -/
theorem parT_add (N : ℝ) (φ : R2 → ℝ) {a b : R2 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (x : R2) :
    parT N φ (fun y ↦ a y + b y) x = parT N φ a x + parT N φ b x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have had : Differentiable ℝ a := ha.differentiable hinf
  have hbd : Differentiable ℝ b := hb.differentiable hinf
  have hpa : ∀ i, Differentiable ℝ (pdC i a) := fun i ↦
    (contDiff_pdC ha i).differentiable hinf
  have hpb : ∀ i, Differentiable ℝ (pdC i b) := fun i ↦
    (contDiff_pdC hb i).differentiable hinf
  unfold parT lapC
  rw [pdC_add had hbd 0, pdC_add had hbd 1,
    pdC_add (hpa 0) (hpb 0) 0, pdC_add (hpa 1) (hpb 1) 1]
  ring

/-- `parT N φ` commutes with finite sums of smooth amplitudes. -/
private theorem lemma42_lap_psiK_parT_sum_aux (N : ℝ) (φ : R2 → ℝ) (a : ℕ → R2 → ℂ)
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (x : R2) : ∀ K : ℕ,
    parT N φ (fun y ↦ ∑ k ∈ Finset.range (K + 1), a k y) x =
      ∑ k ∈ Finset.range (K + 1), parT N φ (a k) x
  | 0 => by norm_num
  | K + 1 => by
      have h : (fun y ↦ ∑ k ∈ Finset.range (K + 1 + 1), a k y) =
          fun y ↦ (∑ k ∈ Finset.range (K + 1), a k y) + a (K + 1) y := by
        funext y; rw [Finset.sum_range_succ]
      have hs : ContDiff ℝ ∞ (fun y ↦ ∑ k ∈ Finset.range (K + 1), a k y) :=
        ContDiff.sum fun k _ ↦ ha k
      rw [h, parT_add N φ hs (ha (K + 1)) x,
        lemma42_lap_psiK_parT_sum_aux N φ a ha x K]
      exact (Finset.sum_range_succ (fun k ↦ parT N φ (a k) x) (K + 1)).symm

/-- A function that vanishes on an open set has vanishing partial derivatives there. -/
theorem pd_eq_zero_of_eqOn_zero {f : R2 → ℝ} {V : Set R2} (hV : IsOpen V)
    (hf : ∀ y ∈ V, f y = 0) (i : Fin 2) : ∀ y ∈ V, pd i f y = 0 := by
  intro y hy
  have hev : f =ᶠ[nhds y] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ hf z hz
  unfold pd
  rw [hev.fderiv_eq]; simp

/-- The Laplacian of the approximate stream function: `Δ psiK = packet + rK`, everywhere, under
`PhaseHyp` and for a smooth envelope supported in the ball of radius `ℓ'`. The amplitudes are built
so that the terms telescope. -/
theorem lap_psiK_eq_packet_add_rK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ∀ x, lap (psiK N (phiL l X) ϑ g K) x = packet N l X ϑ g x + rK N (phiL l X) ϑ g K x := by
  have hN0 : N ≠ 0 := by linarith
  obtain ⟨hφ, hgs⟩ := lemma42_lap_psiK_den_aux X M γ CX ℓ' h l hl
  set φl := phiL l X
  have hA : ∀ k, ContDiff ℝ ∞ (parA N φl g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact contDiff_of_re_im h1 h2
  have hA0 : ∀ k x, x ∉ tsupport g → parA N φl g k x = 0 := fun k x hx ↦ by
    obtain ⟨-, -, h3, h4⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).re)
        fun h' ↦ hx (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).im)
        fun h' ↦ hx (h4 h')
  have hAK : ContDiff ℝ ∞ (parAK N φl g K) := by
    unfold parAK; exact ContDiff.sum fun k _ ↦ hA k
  set φ' : R2 → ℝ := fun y ↦ φl y + ϑ / N with hφ'
  have hφ'eq : ∀ y, N * φ' y = N * φl y + ϑ := by grind
  have hφ's : ContDiff ℝ ∞ φ' := hφ.add contDiff_const
  have hpd : ∀ i, pd i φ' = pd i φl := fun i ↦ by
    funext y; unfold pd; simp only [hφ']; rw [fderiv_add_const]
  have hlap : ∀ y, lap φ' y = lap φl y := fun y ↦ by unfold lap; rw [hpd 0, hpd 1]
  have hgsq : ∀ y, gradSq φ' y = gradSq φl y := fun y ↦ by unfold gradSq; rw [hpd 0, hpd 1]
  have hparT : ∀ (a : R2 → ℂ) y, parT N φ' a y = parT N φl a y := fun a y ↦ by
    unfold parT; rw [hpd 0, hpd 1, hlap]
  have hψ : psiK N φl ϑ g K = fun y ↦
      (parAK N φl g K y * Complex.exp (Complex.I * ((N * φ' y : ℝ) : ℂ))).re := by
    funext y; rw [hφ'eq y]; rfl
  intro x
  set U : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hgU : tsupport g ⊆ U := hsupp.trans (Metric.ball_subset_ball (by linarith [h.ℓ'_pos]))
  by_cases hxU : x ∈ U
  · have hF : ContDiff ℝ ∞ (fun y ↦
        parAK N φl g K y * Complex.exp (Complex.I * ((N * φ' y : ℝ) : ℂ))) :=
      hAK.mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ's))).cexp)
    rw [hψ, lemma42_lap_psiK_relap_aux hF x,
      lapC_mul_exp_phase N φ' (parAK N φl g K) (hφ's.of_le (by norm_cast))
        (hAK.of_le (by norm_cast)) x, hparT, hgsq]
    have hsum : parT N φl (parAK N φl g K) x = ∑ k ∈ Finset.range (K + 1),
        parT N φl (parA N φl g k) x := by
      have := lemma42_lap_psiK_parT_sum_aux N φl (parA N φl g) hA x K
      exact this
    set D : ℝ := N ^ 2 * gradSq φl x with hD
    have hDne : (D : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, hD]
      exact mul_ne_zero (pow_ne_zero 2 hN0) (hgs x hxU)
    have hrec : ∀ k, parT N φl (parA N φl g k) x = (D : ℂ) * parA N φl g (k + 1) x := fun k ↦ by
      have : parA N φl g (k + 1) x = parT N φl (parA N φl g k) x / (D : ℂ) := rfl
      rw [this]; field_simp
    have ha0 : (D : ℂ) * parA N φl g 0 x = -(g x : ℂ) := by
      have : parA N φl g 0 x = -((g x : ℂ) / (D : ℂ)) := rfl
      rw [this]; field_simp
    have htel : ∑ k ∈ Finset.range (K + 1), parT N φl (parA N φl g k) x =
        (D : ℂ) * parAK N φl g K x + (g x : ℂ) + (D : ℂ) * parA N φl g (K + 1) x := by
      simp only [hrec, ← Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range (K + 1), parA N φl g (k + 1) x =
          parAK N φl g K x + parA N φl g (K + 1) x - parA N φl g 0 x := by
        unfold parAK
        have := Finset.sum_range_succ' (fun k ↦ parA N φl g k x) (K + 1)
        rw [Finset.sum_range_succ] at this
        linear_combination (-1 : ℂ) * this
      rw [h1]
      linear_combination (-1 : ℂ) * ha0
    rw [hsum, htel]
    have hE : Complex.exp (Complex.I * ((N * φ' x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) := by rw [hφ'eq x]
    rw [hE]
    have hpk : packet N l X ϑ g x =
        (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) * (g x : ℂ)).re := by
      rw [mul_comm Complex.I _, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      change g x * Real.cos (N * φl x + ϑ) = Real.cos (N * φl x + ϑ) * g x
      ring
    have hrK : rK N φl ϑ g K x =
        (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) * (D : ℂ) *
          parA N φl g (K + 1) x).re := rfl
    rw [hpk, hrK, ← Complex.add_re]
    congr 1
    ring
  · have hxg : x ∉ tsupport g := fun h' ↦ hxU (hgU h')
    have hV : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
    have hψ0 : ∀ y ∈ (tsupport g)ᶜ, psiK N φl ϑ g K y = 0 := by
      intro y hy
      have : parAK N φl g K y = 0 := by
        unfold parAK; exact Finset.sum_eq_zero fun k _ ↦ hA0 k y hy
      change (parAK N φl g K y * _).re = 0
      rw [this]; simp
    have h1 : ∀ i, ∀ y ∈ (tsupport g)ᶜ, pd i (psiK N φl ϑ g K) y = 0 := fun i ↦
      pd_eq_zero_of_eqOn_zero hV hψ0 i
    have h2 : ∀ i, ∀ y ∈ (tsupport g)ᶜ, pd i (pd i (psiK N φl ϑ g K)) y = 0 := fun i ↦
      pd_eq_zero_of_eqOn_zero hV (h1 i) i
    have hlhs : lap (psiK N φl ϑ g K) x = 0 := by
      unfold lap; rw [h2 0 x hxg, h2 1 x hxg, add_zero]
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxg
    rw [hlhs]
    unfold packet rK
    rw [hg0, hA0 (K + 1) x hxg]
    simp

/-- Partial derivatives of a difference of differentiable functions. -/
private theorem lemma42_identity_pdsub_aux {f g : R2 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (i : Fin 2) : pd i (fun y ↦ f y - g y) = fun y ↦ pd i f y - pd i g y := by
  funext y; unfold pd; rw [fderiv_fun_sub (hf y) (hg y)]; rfl

/-- The Laplacian of a difference of smooth functions. -/
private theorem lemma42_identity_lapsub_aux {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (x : R2) : lap (fun y ↦ f y - g y) x = lap f x - lap g x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfd := hf.differentiable hinf
  have hgd := hg.differentiable hinf
  have hf' : ∀ i, Differentiable ℝ (pd i f) :=
    fun i ↦ (contDiff_top_partialDeriv (i := i) hf).differentiable hinf
  have hg' : ∀ i, Differentiable ℝ (pd i g) :=
    fun i ↦ (contDiff_top_partialDeriv (i := i) hg).differentiable hinf
  unfold lap
  rw [lemma42_identity_pdsub_aux hfd hgd 0, lemma42_identity_pdsub_aux hfd hgd 1,
    lemma42_identity_pdsub_aux (hf' 0) (hg' 0) 0, lemma42_identity_pdsub_aux (hf' 1) (hg' 1) 1]
  ring

/-- A phase satisfying `PhaseHyp` is smooth, since it is a polynomial. -/
theorem contDiff_of_phaseHyp (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') :
    ContDiff ℝ ∞ X := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hXG, hrepr]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _

/-- A function bounded by `C/|x|` for large `|x|` tends to zero at infinity. -/
private theorem lemma42_identity_tendsto_aux {v : R2 → ℝ} {C R : ℝ}
    (h : ∀ x : R2, R ≤ ‖x‖ → |v x| ≤ C / ‖x‖) : Tendsto v (cocompact R2) (𝓝 0) := by
  have h1 : Tendsto (fun x : R2 ↦ ‖x‖) (cocompact R2) atTop := tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun x : R2 ↦ |C| / ‖x‖) (cocompact R2) (𝓝 0) := by
    have h3 := (h1.inv_tendsto_atTop).const_mul |C|
    rw [mul_zero] at h3
    refine h3.congr fun x ↦ ?_
    simp [div_eq_mul_inv]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x ↦ norm_nonneg _) ?_ h2
  filter_upwards [h1.eventually (eventually_ge_atTop (max R 1))] with x hx
  have hR : R ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  rw [Real.norm_eq_abs]
  calc |v x| ≤ C / ‖x‖ := h x hR
    _ ≤ |C| / ‖x‖ := by gcongr; exact le_abs_self C

/-- A smooth function with zero Laplacian everywhere is harmonic on the plane. -/
private theorem lemma42_identity_harm_aux {u : R2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ x, Laplacian.laplacian u x = 0) : InnerProductSpace.HarmonicOnNhd u univ := by
  intro x _
  refine ⟨hu.contDiffAt.of_le (by norm_cast), Filter.Eventually.of_forall fun y ↦ ?_⟩
  simp [hΔ y]

/-- A function vanishing off a closed set has its support in that set. -/
theorem tsupport_subset_of_eq_zero_off {f : R2 → ℝ} {S : Set R2} (hS : IsClosed S)
    (h : ∀ x, x ∉ S → f x = 0) : tsupport f ⊆ S := by
  refine closure_minimal (fun x hx ↦ ?_) hS
  by_contra hxS
  exact hx (h x hxS)

/-- A continuous function with support in a ball is bounded. -/
private theorem lemma42_identity_bound_aux {f : R2 → ℝ} (hf : Continuous f) {ρ : ℝ}
    (hsupp : tsupport f ⊆ Metric.ball (0 : R2) ρ) : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport f)
      (hsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  exact ⟨C, fun y ↦ by simpa [Real.norm_eq_abs] using hC y⟩

/-- The Biot–Savart velocity of the packet minus the local expansion `uK` is minus the Biot–Savart
velocity of the remainder `rK`. Both sides are velocities of compactly supported vorticities and
their difference is harmonic and decays, hence zero. -/
theorem biotSavart_packet_sub_uK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ∀ x, biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g K x =
      -biotSavart (rK N (phiL l X) ϑ g K) x := by
  have hP := Lit.potential_theory_R2
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hℓ := h.ℓ'_pos
  have hXs := contDiff_of_phaseHyp X M γ CX ℓ' h
  set φl := phiL l X
  have hφ : ContDiff ℝ ∞ φl := contDiff_const.mul hXs
  set om := packet N l X ϑ g
  set rr := rK N φl ϑ g K
  set ps := psiK N φl ϑ g K
  have hA : ∀ k, ContDiff ℝ ∞ (parA N φl g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact contDiff_of_re_im h1 h2
  have hA0 : ∀ k x, x ∉ tsupport g → parA N φl g k x = 0 := fun k x hx ↦ by
    obtain ⟨-, -, h3, h4⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).re)
        fun h' ↦ hx (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).im)
        fun h' ↦ hx (h4 h')
  have hAK : ContDiff ℝ ∞ (parAK N φl g K) := by
    unfold parAK; exact ContDiff.sum fun k _ ↦ hA k
  have hE : ContDiff ℝ ∞ (fun y ↦ Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hφ).add contDiff_const))).cexp
  have hpss : ContDiff ℝ ∞ ps := Complex.reCLM.contDiff.comp (hAK.mul hE)
  have homs : ContDiff ℝ ∞ om := by
    change ContDiff ℝ ∞ (fun x ↦ g x * Real.cos (phaseΦ N l X ϑ x))
    have : ContDiff ℝ ∞ (phaseΦ N l X ϑ) := by
      change ContDiff ℝ ∞ (fun y ↦ N * ((l : ℝ) * X y) + ϑ)
      exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
    exact hg.mul this.cos
  have hgsq : ContDiff ℝ ∞ (fun y ↦ ((N ^ 2 * gradSq φl y : ℝ) : ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    unfold gradSq
    exact ((contDiff_top_partialDeriv (i := 0) hφ).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hφ).pow 2)
  have hrs : ContDiff ℝ ∞ rr := Complex.reCLM.contDiff.comp ((hE.mul hgsq).mul (hA (K + 1)))
  have hps0 : ∀ x, x ∉ tsupport g → ps x = 0 := fun x hx ↦ by
    have : parAK N φl g K x = 0 := by
      unfold parAK; exact Finset.sum_eq_zero fun k _ ↦ hA0 k x hx
    change (parAK N φl g K x * _).re = 0
    rw [this]; simp
  have hom0 : ∀ x, x ∉ tsupport g → om x = 0 := fun x hx ↦ by
    change g x * _ = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hr0 : ∀ x, x ∉ tsupport g → rr x = 0 := fun x hx ↦ by
    change (_ * parA N φl g (K + 1) x).re = 0
    rw [hA0 (K + 1) x hx]; simp
  have hpssupp : tsupport ps ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_subset_of_eq_zero_off (isClosed_tsupport g) hps0).trans hsupp
  have homsupp : tsupport om ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_subset_of_eq_zero_off (isClosed_tsupport g) hom0).trans hsupp
  have hrsupp : tsupport rr ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_subset_of_eq_zero_off (isClosed_tsupport g) hr0).trans hsupp
  have hcomp : ∀ {f : R2 → ℝ}, tsupport f ⊆ Metric.ball (0 : R2) ℓ' → HasCompactSupport f :=
    fun hs ↦ IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  obtain ⟨hNoms, hNomΔ, -⟩ := hP.newtonian om homs (hcomp homsupp)
  obtain ⟨hNrs, hNrΔ, -⟩ := hP.newtonian rr hrs (hcomp hrsupp)
  set h₁ : R2 → ℝ := fun x ↦ (ps x - newtonPotential om x) - newtonPotential rr x with hh₁
  have hh₁s : ContDiff ℝ ∞ h₁ := (hpss.sub hNoms).sub hNrs
  have hΔ : ∀ x, Laplacian.laplacian h₁ x = 0 := by
    intro x
    rw [biotSavart_curl_aux h₁ hh₁s x]
    change lap h₁ x = 0
    rw [hh₁, lemma42_identity_lapsub_aux (hpss.sub hNoms) hNrs x,
      lemma42_identity_lapsub_aux hpss hNoms x]
    have e1 : lap ps x = om x + rr x :=
      lap_psiK_eq_packet_add_rK X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ x
    have e2 : lap (newtonPotential om) x = om x := by
      rw [← hNomΔ x, biotSavart_curl_aux _ hNoms x]; rfl
    have e3 : lap (newtonPotential rr) x = rr x := by
      rw [← hNrΔ x, biotSavart_curl_aux _ hNrs x]; rfl
    rw [e1, e2, e3]; ring
  have hΔfun : Laplacian.laplacian h₁ = fun _ ↦ (0 : ℝ) := funext hΔ
  have hv : ∀ j : Fin 2, ∀ x, pd j h₁ x = 0 := by
    intro j
    have hvs : ContDiff ℝ ∞ (pd j h₁) := contDiff_top_partialDeriv (i := j) hh₁s
    have hvΔ : ∀ x, Laplacian.laplacian (pd j h₁) x = 0 := by
      intro x
      rw [laplacian_pd_comm h₁ hh₁s j x, hΔfun]
      unfold pd; simp
    have hharm := lemma42_identity_harm_aux hvs hvΔ
    have hdps := hpss.differentiable hinf
    have hdom := hNoms.differentiable hinf
    have hdr := hNrs.differentiable hinf
    have hvj : ∀ x, pd j h₁ x = pd j ps x - pd j (newtonPotential om) x -
        pd j (newtonPotential rr) x := by
      intro x
      rw [hh₁, lemma42_identity_pdsub_aux (f := fun y ↦ ps y - newtonPotential om y)
          (g := newtonPotential rr)
        (hdps.fun_sub hdom) hdr j,
        lemma42_identity_pdsub_aux hdps hdom j]
    have hK : ∀ (ζ : R2 → ℝ) (x : R2), |pd j (newtonPotential ζ) x| ≤ ‖biotSavart ζ x‖ := by
      intro ζ x
      obtain ⟨c0, c1⟩ := perpGrad_apply (newtonPotential ζ) x
      fin_cases j
      · have := abs_apply_le_norm (biotSavart ζ x) 1
        change |pd 0 (newtonPotential ζ) x| ≤ _
        rw [show biotSavart ζ x = perpGrad (newtonPotential ζ) x from rfl, c1] at this
        exact this
      · have := abs_apply_le_norm (biotSavart ζ x) 0
        change |pd 1 (newtonPotential ζ) x| ≤ _
        rw [show biotSavart ζ x = perpGrad (newtonPotential ζ) x from rfl, c0, abs_neg] at this
        exact this
    obtain ⟨Mom, hMom⟩ := lemma42_identity_bound_aux (homs.continuous) homsupp
    obtain ⟨Mr, hMr⟩ := lemma42_identity_bound_aux (hrs.continuous) hrsupp
    have hpdpss : ContDiff ℝ ∞ (pd j ps) := contDiff_top_partialDeriv (i := j) hpss
    have hpdpssupp : tsupport (pd j ps) ⊆ Metric.ball (0 : R2) ℓ' :=
      (tsupport_fderiv_apply_subset ℝ (e j)).trans hpssupp
    obtain ⟨Mps, hMps⟩ := lemma42_identity_bound_aux hpdpss.continuous hpdpssupp
    have hsupom := biotSavart_sup hP ℓ' hℓ om homs homsupp Mom hMom
    have hsupr := biotSavart_sup hP ℓ' hℓ rr hrs hrsupp Mr hMr
    have hdecom := biotSavart_decay_one hP ℓ' hℓ om homs homsupp Mom hMom
    have hdecr := biotSavart_decay_one hP ℓ' hℓ rr hrs hrsupp Mr hMr
    have hbd : ∀ x, |pd j h₁ x| ≤ Mps + 2 * ℓ' * Mom + 2 * ℓ' * Mr := by
      intro x
      rw [hvj x]
      have h1 := hMps x
      have h2 := (hK om x).trans (hsupom x)
      have h3 := (hK rr x).trans (hsupr x)
      calc |pd j ps x - pd j (newtonPotential om) x - pd j (newtonPotential rr) x|
          ≤ |pd j ps x - pd j (newtonPotential om) x| + |pd j (newtonPotential rr) x| := abs_sub _ _
        _ ≤ |pd j ps x| + |pd j (newtonPotential om) x| + |pd j (newtonPotential rr) x| := by
            gcongr; exact abs_sub _ _
        _ ≤ Mps + 2 * ℓ' * Mom + 2 * ℓ' * Mr := by linarith
    have hdec : ∀ x : R2, 2 * ℓ' ≤ ‖x‖ →
        |pd j h₁ x| ≤ (ℓ' ^ 2 * Mom + ℓ' ^ 2 * Mr) / ‖x‖ := by
      intro x hx
      rw [hvj x]
      have hx' : x ∉ tsupport (pd j ps) := by
        intro hx'
        have := hpdpssupp hx'
        rw [Metric.mem_ball, dist_zero_right] at this
        linarith
      have h1 : pd j ps x = 0 := image_eq_zero_of_notMem_tsupport hx'
      have h2 := (hK om x).trans (hdecom x hx)
      have h3 := (hK rr x).trans (hdecr x hx)
      rw [h1, zero_sub, add_div]
      calc |-pd j (newtonPotential om) x - pd j (newtonPotential rr) x|
          ≤ |-pd j (newtonPotential om) x| + |pd j (newtonPotential rr) x| := abs_sub _ _
        _ ≤ ℓ' ^ 2 * Mom / ‖x‖ + ℓ' ^ 2 * Mr / ‖x‖ := by rw [abs_neg]; exact add_le_add h2 h3
    have htend := lemma42_identity_tendsto_aux hdec
    exact liouville_vanishing (pd j h₁) hharm _ hbd htend
  intro x
  have hdps := hpss.differentiable hinf
  have hdom := hNoms.differentiable hinf
  have hdr := hNrs.differentiable hinf
  have hvj : ∀ j, pd j ps x - pd j (newtonPotential om) x - pd j (newtonPotential rr) x = 0 := by
    intro j
    rw [← hv j x, hh₁, lemma42_identity_pdsub_aux (f := fun y ↦ ps y - newtonPotential om y)
        (g := newtonPotential rr)
        (hdps.fun_sub hdom) hdr j,
      lemma42_identity_pdsub_aux hdps hdom j]
  have e0 := hvj 0
  have e1 := hvj 1
  obtain ⟨a0, a1⟩ := perpGrad_apply (newtonPotential om) x
  obtain ⟨b0, b1⟩ := perpGrad_apply (newtonPotential rr) x
  obtain ⟨c0, c1⟩ := perpGrad_apply ps x
  have huK : uK N φl ϑ g K x = perpGrad ps x := rfl
  have hbom : biotSavart om x = perpGrad (newtonPotential om) x := rfl
  have hbr : biotSavart rr x = perpGrad (newtonPotential rr) x := rfl
  ext i
  fin_cases i
  · change (biotSavart om x - uK N φl ϑ g K x) 0 = (-biotSavart rr x) 0
    rw [PiLp.sub_apply, PiLp.neg_apply, huK, hbom, hbr, a0, b0, c0]
    linarith
  · change (biotSavart om x - uK N φl ϑ g K x) 1 = (-biotSavart rr x) 1
    rw [PiLp.sub_apply, PiLp.neg_apply, huK, hbom, hbr, a1, b1, c1]
    linarith

/-- Two functions that agree on an open set have the same partial derivatives of every order
there. -/
theorem iteratedPartialDeriv_congr_of_eqOn {f g : R2 → ℝ} {V : Set R2} (hV : IsOpen V)
    (h : ∀ y ∈ V, f y = g y) : ∀ (w : List (Fin 2)), ∀ y ∈ V,
    iteratedPartialDeriv w f y = iteratedPartialDeriv w g y
  | [], y, hy => h y hy
  | i :: w, y, hy => by
      have ih := iteratedPartialDeriv_congr_of_eqOn hV h w
      have hev : iteratedPartialDeriv w f =ᶠ[nhds y] iteratedPartialDeriv w g :=
        Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ ih z hz
      change fderiv ℝ (iteratedPartialDeriv w f) y (EuclideanSpace.single i (1 : ℝ)) =
          fderiv ℝ (iteratedPartialDeriv w g) y (EuclideanSpace.single i (1 : ℝ))
      rw [hev.fderiv_eq]

/-- Off a set containing the support of `F`, every partial derivative of `F` vanishes. -/
theorem iteratedPartialDeriv_eq_zero_of_notMem {F : R2 → ℝ} {T : Set R2} (hT : tsupport F ⊆ T)
    (w : List (Fin 2))
    {y : R2} (hy : y ∉ T) : iteratedPartialDeriv w F y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hy (hT ((tsupport_iteratedPartialDeriv_subset w _) h))

/-- A function equal to `c * (q * T)` on an open set `V` containing its support has `w`-th partial
derivative at most `B` everywhere, once `|c| * |∂^w (q * T)| ≤ B` on `V` and `0 ≤ B`. -/
theorem abs_iterPartial_le_of_eqOn_mul {f q T : R2 → ℝ} {V : Set R2} (hV : IsOpen V) {c B : ℝ}
    (heq : ∀ z ∈ V, f z = c * (q z * T z)) (hsupp : tsupport f ⊆ V) (w : List (Fin 2))
    (hb : ∀ y ∈ V, |c| * |iteratedPartialDeriv w (fun z ↦ q z * T z) y| ≤ B) (hB : 0 ≤ B) (y : R2) :
    |iteratedPartialDeriv w f y| ≤ B := by
  by_cases hyV : y ∈ V
  · rw [iteratedPartialDeriv_congr_of_eqOn (f := f) (g := fun z ↦ c * (q z * T z)) hV heq w y hyV,
      Analysis.iterPartial_const_mul]
    change |c * iteratedPartialDeriv w (fun z ↦ q z * T z) y| ≤ _
    rw [abs_mul]
    exact hb y hyV
  · rw [iteratedPartialDeriv_eq_zero_of_notMem hsupp w hyV, abs_zero]; exact hB

/-- The squared gradient of `φ_l = l * X` is `l ^ 2` times that of `X`. -/
theorem gradSq_phiL {X : R2 → ℝ} (hX : Differentiable ℝ X) (l : ℕ) (z : R2) :
    gradSq (phiL l X) z = (l : ℝ) ^ 2 * gradSq X z := by
  unfold gradSq pd phiL
  rw [fderiv_const_mul (hX z) (l : ℝ)]
  simp only [smul_apply, smul_eq_mul]; ring

/-- If the partial derivatives of `X` of order at least one are at most `B` on `S`, then those of
the first partials of `φ_l = l * X` are at most `l * B` and those of its Laplacian at most
`2 * l * B`.
-/
theorem phiL_pd_lap_iterPartial_le {X : R2 → ℝ} {S : Set R2} {B : ℝ} (l : ℕ)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ u : List (Fin 2), 1 ≤ u.length → ∀ z ∈ S, |iteratedPartialDeriv u X z| ≤ B) :
    (∀ (i : Fin 2) (u : List (Fin 2)), ∀ z ∈ S,
      |iteratedPartialDeriv u (pd i (phiL l X)) z| ≤ l * B) ∧
      ∀ u : List (Fin 2), ∀ z ∈ S, |iteratedPartialDeriv u (lap (phiL l X)) z| ≤ 2 * l * B := by
  have hφs : ContDiff ℝ (⊤ : ℕ∞) (phiL l X) := contDiff_const.mul hXs
  have hφlb : ∀ u : List (Fin 2), 1 ≤ u.length →
      ∀ z ∈ S, |iteratedPartialDeriv u (phiL l X) z| ≤ l * B := by
    intro u hu z hz
    have hdef : phiL l X = fun z ↦ (l : ℝ) * X z := rfl
    rw [hdef, Analysis.iterPartial_const_mul]
    change |(l : ℝ) * iteratedPartialDeriv u X z| ≤ _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
    exact mul_le_mul_of_nonneg_left (hXb u hu z hz) (Nat.cast_nonneg l)
  refine ⟨fun i u z hz ↦ ?_, fun u z hz ↦ ?_⟩
  · have := hφlb (u ++ [i]) (by simp) z hz
    rwa [Analysis.iterPartial_append] at this
  · have hlap : lap (phiL l X) =
        fun z ↦ iteratedPartialDeriv [0, 0] (phiL l X) z +
          iteratedPartialDeriv [1, 1] (phiL l X) z :=
      funext fun _ ↦ rfl
    have c00 : ContDiff ℝ (u.length : ℕ) (iteratedPartialDeriv [0, 0] (phiL l X)) :=
      (contDiff_top_iteratedPartialDeriv hφs _).of_le (by exact_mod_cast le_top)
    have c11 : ContDiff ℝ (u.length : ℕ) (iteratedPartialDeriv [1, 1] (phiL l X)) :=
      (contDiff_top_iteratedPartialDeriv hφs _).of_le (by exact_mod_cast le_top)
    rw [hlap, Analysis.iterPartial_add c00 c11 u le_rfl, ← Analysis.iterPartial_append,
      ← Analysis.iterPartial_append]
    calc |iteratedPartialDeriv (u ++ [0, 0]) (phiL l X) z +
          iteratedPartialDeriv (u ++ [1, 1]) (phiL l X) z|
        ≤ l * B + l * B :=
          (abs_add_le _ _).trans (add_le_add (hφlb _ (by simp) z hz) (hφlb _ (by simp) z hz))
      _ = 2 * l * B := by ring

/-- Leibniz bound: if all derivatives of order at most `n` of `f` and `g` are bounded by `A` and `B`
on `S`, those of `f g` are bounded by `2 ^ n A B`. -/
theorem abs_iteratedPartialDeriv_mul_le (S : Set R2) (n : ℕ) (f g : R2 → ℝ) (A B : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hA : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A)
    (hB : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v g y| ≤ B) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun y ↦ f y * g y) y| ≤ 2 ^ n * A * B := by
  intro w hw y hy
  have hfs := contDiff_infty.mp hf
  have hgs := contDiff_infty.mp hg
  have h := Analysis.abs_iteratedPartialDeriv_mul_le_on S w f g A B (hfs _) (hgs _)
    (fun v hv z hz ↦ hA v (hv.trans hw) z hz) (fun v hv z hz ↦ hB v (hv.trans hw) z hz) y hy
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA [] (Nat.zero_le _) y hy)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB [] (Nat.zero_le _) y hy)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hw) hA0) hB0)

/-- Leibniz bound with a growth rate: if derivatives of `f` are at most `A` and those of `g` of
order `k` at most `B L ^ k`, then derivatives of `f g` of order `k` are at most
`2 ^ n A B L ^ k`. -/
theorem abs_iteratedPartialDeriv_mul_le_pow (S : Set R2) (n : ℕ) (f g : R2 → ℝ) (A B L : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hL : 1 ≤ L)
    (hA : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A)
    (hB : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v g y| ≤ B * L ^ v.length) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun y ↦ f y * g y) y| ≤ 2 ^ n * A * B * L ^ w.length := by
  intro w hw y hy
  have hfs := contDiff_infty.mp hf
  have hgs := contDiff_infty.mp hg
  have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv u f z| * |iteratedPartialDeriv v g z| ≤ A * B * L ^ w.length := by
    intro u v huv z hz
    have h1 := hA u (by omega) z hz
    have h2 := hB v (by omega) z hz
    have h3 : L ^ v.length ≤ L ^ w.length := pow_le_pow_right₀ hL (by omega)
    calc |iteratedPartialDeriv u f z| * |iteratedPartialDeriv v g z| ≤ A * (B * L ^ v.length) :=
          mul_le_mul h1 h2 (abs_nonneg _) hA0
      _ ≤ A * (B * L ^ w.length) := by gcongr
      _ = A * B * L ^ w.length := by ring
  have h := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S w f g _ (hfs _) (hgs _) hM y hy
  have hL0 : 0 ≤ L ^ w.length := pow_nonneg (by linarith) _
  exact h.trans (by
    have : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hw
    nlinarith [mul_nonneg (mul_nonneg hA0 hB0) hL0])

/-- Derivative bounds for a reciprocal: if `∂ᵢq = -q² ∂ᵢf` on an open set, `|q| ≤ B` and the
derivatives of `∂ᵢf` up to order `n` are at most `B`, then the derivatives of `q` up to order `n`
are at most `Q B ^ e`, with `Q` and `e` depending only on `n`. -/
theorem exists_abs_iteratedPartialDeriv_recip_le : ∀ n : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧ ∃ e : ℕ,
    ∀ (q f : R2 → ℝ) (V : Set R2) (B : ℝ), IsOpen V → ContDiff ℝ (⊤ : ℕ∞) q →
    ContDiff ℝ (⊤ : ℕ∞) f → 1 ≤ B → (∀ y ∈ V, |q y| ≤ B) →
    (∀ (i : Fin 2), ∀ y ∈ V, ∂[i] q y = -(q y * q y * ∂[i] f y)) →
    (∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ n → ∀ y ∈ V,
      |iteratedPartialDeriv v (∂[i] f) y| ≤ B) →
    ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ V, |iteratedPartialDeriv w q y| ≤ Q * B ^ e
  | 0 => by
      refine ⟨1, zero_le_one, 1, fun q f V B _ _ _ _ hq0 _ _ w hw y hy ↦ ?_⟩
      have h0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst h0
      change |q y| ≤ 1 * B ^ 1
      simpa using hq0 y hy
  | n + 1 => by
      obtain ⟨Q, hQ0, e, hQ⟩ := exists_abs_iteratedPartialDeriv_recip_le n
      refine ⟨Q + 4 ^ n * Q ^ 2, by positivity, 2 * e + 1,
        fun q f V B hV hq hf hB hq0 hd hfb w hw y hy ↦ ?_⟩
      have IH := hQ q f V B hV hq hf hB hq0 hd (fun i v hv z hz ↦ hfb i v (by omega) z hz)
      have hmono : Q * B ^ e ≤ (Q + 4 ^ n * Q ^ 2) * B ^ (2 * e + 1) := by
        have h1 : B ^ e ≤ B ^ (2 * e + 1) := pow_le_pow_right₀ hB (by omega)
        have h2 : Q ≤ Q + 4 ^ n * Q ^ 2 := by cas
        exact mul_le_mul h2 h1 (by positivity) (by positivity)
      rcases Nat.lt_or_ge w.length (n + 1) with hlt | hge
      · exact (IH w (by omega) y hy).trans hmono
      · have hlen : w.length = n + 1 := le_antisymm hw hge
        obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
          rcases List.eq_nil_or_concat w with h0 | ⟨u, i, h0⟩
          · subst h0; simp at hlen
          · exact ⟨u, i, by rw [h0, List.concat_eq_append]⟩
        simp only [List.length_append, List.length_singleton] at hlen
        set G : R2 → ℝ := fun z ↦ (-1 : ℝ) * ((q z * q z) * ∂[i] f z) with hG
        have hfi : ContDiff ℝ (⊤ : ℕ∞) (∂[i] f) := contDiff_top_iteratedPartialDeriv hf [i]
        have heq : ∀ z ∈ V, ∂[i] q z = G z := fun z hz ↦ by grind
        rw [Analysis.iterPartial_append]
        change |iteratedPartialDeriv u (∂[i] q) y| ≤ _
        rw [iteratedPartialDeriv_congr_of_eqOn hV heq u y hy, hG, Analysis.iterPartial_const_mul]
        change |(-1 : ℝ) * iteratedPartialDeriv u (fun z ↦ (q z * q z) * ∂[i] f z) y| ≤ _
        rw [abs_mul, abs_neg, abs_one, one_mul]
        have hqq := abs_iteratedPartialDeriv_mul_le V n q q (Q * B ^ e) (Q * B ^ e) hq hq IH IH
        have h3 := abs_iteratedPartialDeriv_mul_le V n (fun z ↦ q z * q z) (∂[i] f)
          (2 ^ n * (Q * B ^ e) * (Q * B ^ e)) B (hq.mul hq) hfi hqq
          (fun v hv z hz ↦ hfb i v (by omega) z hz) u (by omega) y hy
        refine h3.trans ?_
        have h4 : (2 : ℝ) ^ n * (2 ^ n * (Q * B ^ e) * (Q * B ^ e)) * B =
            4 ^ n * Q ^ 2 * B ^ (2 * e + 1) := by
          rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; ring
        rw [h4]
        have : 0 ≤ Q * B ^ (2 * e + 1) := by positivity
        nlinarith

/-- Real and imaginary parts commute with partial derivatives. -/
theorem re_im_pdC_eq_pd {f : R2 → ℂ} (hf : Differentiable ℝ f) (i : Fin 2) (y : R2) :
    (pdC i f y).re = pd i (fun x ↦ (f x).re) y ∧ (pdC i f y).im = pd i (fun x ↦ (f x).im) y := by
  refine ⟨(pd_re_apply_eq_re_pdC (hf y) i).symm, ?_⟩
  unfold pd pdC
  rw [show (fun x ↦ (f x).im) = Complex.imCLM ∘ f from rfl,
    fderiv_comp y Complex.imCLM.differentiableAt (hf y), Complex.imCLM.fderiv]; rfl

/-- The real and imaginary parts of `parT N φ a` in terms of the Laplacians and gradients of the
real and imaginary parts of `a`. -/
theorem parT_re_im (N : ℝ) (φ : R2 → ℝ) {a : R2 → ℂ} (ha : ContDiff ℝ ∞ a) (y : R2) :
    (parT N φ a y).re = lap (fun x ↦ (a x).re) y
        - 2 * N * (pd 0 φ y * pd 0 (fun x ↦ (a x).im) y + pd 1 φ y * pd 1 (fun x ↦ (a x).im) y)
        - N * ((a y).im * lap φ y) ∧
    (parT N φ a y).im = lap (fun x ↦ (a x).im) y
        + 2 * N * (pd 0 φ y * pd 0 (fun x ↦ (a x).re) y + pd 1 φ y * pd 1 (fun x ↦ (a x).re) y)
        + N * ((a y).re * lap φ y) := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : Differentiable ℝ a := ha.differentiable hinf
  have hd' : ∀ i, Differentiable ℝ (pdC i a) :=
    fun i ↦ (contDiff_pdC ha i).differentiable hinf
  have r1 := fun i ↦ re_im_pdC_eq_pd hd i
  have hfr : ∀ i, (fun x ↦ (pdC i a x).re) = pd i (fun x ↦ (a x).re) :=
    fun i ↦ funext fun x ↦ (r1 i x).1
  have hfi : ∀ i, (fun x ↦ (pdC i a x).im) = pd i (fun x ↦ (a x).im) :=
    fun i ↦ funext fun x ↦ (r1 i x).2
  have r2 := fun i j ↦ re_im_pdC_eq_pd (hd' j) i y
  have hlr : (lapC a y).re = lap (fun x ↦ (a x).re) y := by
    unfold lapC lap; rw [Complex.add_re, (r2 0 0).1, (r2 1 1).1, hfr 0, hfr 1]
  have hli : (lapC a y).im = lap (fun x ↦ (a x).im) y := by
    unfold lapC lap; rw [Complex.add_im, (r2 0 0).2, (r2 1 1).2, hfi 0, hfi 1]
  unfold parT
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, hlr, hli, (r1 0 y).1, (r1 0 y).2, (r1 1 y).1, (r1 1 y).2,
    Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> ring

/-- A linear form on the plane in coordinates, `L v = v₀ L e₀ + v₁ L e₁`. -/
theorem linearForm_apply_eq_coord (L : R2 →L[ℝ] ℝ) (v : R2) :
    L v = v 0 * L (e 0) + v 1 * L (e 1) := by
  have hv : v = (v 0) • e 0 + (v 1) • e 1 := by
    ext j; fin_cases j <;> simp [e]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Under `PhaseHyp`, `|∇X|² ≥ 1/9` on the ball of radius `2ℓ'`. -/
theorem one_ninth_le_gradSq (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') :
    ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq X y := by
  intro y hy
  have hb := (hx_grad_band_X X M γ CX ℓ' h y hy).1
  unfold gradSize at hb
  set L := fderiv ℝ X y
  have hgs : gradSq X y = L (e 0) ^ 2 + L (e 1) ^ 2 := rfl
  have hgs0 : 0 ≤ gradSq X y := by rw [hgs]; positivity
  have hop : ‖L‖ ≤ Real.sqrt (gradSq X y) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
    rw [linearForm_apply_eq_coord L v, Real.norm_eq_abs, hgs]
    have hv : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hv, ← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (v 0 * L (e 1) - v 1 * L (e 0))]
  nlinarith [Real.sq_sqrt hgs0, Real.sqrt_nonneg (gradSq X y)]

/-- A smooth function equal to `(gradSq X)⁻¹` on the ball of radius `3 / 2 * ℓ'`. -/
private theorem lemma42_size_ak_qt_of_contDiff (X : R2 → ℝ) (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hpos : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq X y) :
    ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹ := by
  let χ : ContDiffBump (0 : R2) := ⟨3 / 2 * ℓ', 7 / 4 * ℓ', by positivity, by linarith⟩
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (gradSq X) := by
    unfold gradSq
    exact ((contDiff_top_partialDeriv (i := 0) hXs).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hXs).pow 2)
  refine ⟨fun y ↦ χ y * (gradSq X y)⁻¹, ?_, ?_⟩
  · refine contDiff_of_contDiffOn_tsupport_subset (U := Metric.ball (0 : R2) (2 * ℓ'))
        Metric.isOpen_ball ?_ ?_
    · exact χ.contDiff.contDiffOn.mul (hgs.contDiffOn.inv fun y hy ↦ by grind)
    · refine (tsupport_mul_subset_left (f := fun y ↦ χ y) (g := fun y ↦ (gradSq X y)⁻¹)).trans ?_
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change 7 / 4 * ℓ' < 2 * ℓ'; linarith)
  · intro y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_mul]

/-- Uniform bounds on a smooth extension of `(gradSq X)⁻¹`, for any smooth phase with bounded
derivatives and `gradSq X ≥ 1 / 9` on the ball of radius `2 * ℓ'`. -/
theorem exists_smooth_inv_gradSq_of_bounds (imax : ℕ) : ∃ Qt : ℝ, 0 ≤ Qt ∧ ∃ et : ℕ,
    ∀ (X : R2 → ℝ) (γ CX ℓ' : ℝ), 0 < ℓ' → 1 ≤ γ → 0 < CX → ContDiff ℝ (⊤ : ℕ∞) X →
    (∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) →
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq X y) →
    ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
      (∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹) ∧
      (∀ w : List (Fin 2), w.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et) := by
  obtain ⟨Qr, hQr0, er, hQr⟩ := exists_abs_iteratedPartialDeriv_recip_le imax
  refine ⟨Qr * (9 * 2 ^ (imax + 4)) ^ er, by positivity, 2 * er,
    fun X γ CX ℓ' hℓ hγ hCX hXs hXb hpos ↦ ?_⟩
  obtain ⟨qt, hqts, hqtV⟩ := lemma42_size_ak_qt_of_contDiff X ℓ' hℓ hXs hpos
  refine ⟨qt, hqts, hqtV, ?_⟩
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
  have hVo : IsOpen V := Metric.isOpen_ball
  set B : ℝ := 9 * 2 ^ (imax + 4) * (γ + CX) ^ 2 with hB
  have hb1 : 1 ≤ γ + CX := by linarith
  have hB9 : 9 ≤ B := by
    have h1 : (1 : ℝ) ≤ 2 ^ (imax + 4) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (γ + CX) ^ 2 := one_le_pow₀ hb1
    have h12 : (1 : ℝ) ≤ 2 ^ (imax + 4) * (γ + CX) ^ 2 := by nlinarith
    have hB' : B = 9 * (2 ^ (imax + 4) * (γ + CX) ^ 2) := by rw [hB]; ring
    rw [hB']; nlinarith
  have hB1 : 1 ≤ B := by linarith
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (gradSq X) := by
    unfold gradSq
    exact ((contDiff_top_partialDeriv (i := 0) hXs).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hXs).pow 2)
  have hgsd : Differentiable ℝ (gradSq X) := hgs.differentiable (by simp)
  have hq0 : ∀ y ∈ V, |qt y| ≤ B := by
    intro y hy
    have hp := hpos y (hVS hy)
    have hgp : 0 < gradSq X y := by linarith
    rw [hqtV y hy, abs_of_nonneg (inv_nonneg.mpr hgp.le)]
    have : (gradSq X y)⁻¹ ≤ 9 := by
      rw [inv_le_comm₀ hgp (by norm_num)]; linarith
    linarith
  have hd : ∀ (i : Fin 2), ∀ y ∈ V,
      ∂[i] qt y = -(qt y * qt y * ∂[i] (gradSq X) y) := by
    intro i y hy
    have hp := hpos y (hVS hy)
    have hne : gradSq X y ≠ 0 := by linarith
    have hev : qt =ᶠ[nhds y] fun z ↦ (gradSq X z)⁻¹ :=
      Filter.eventually_of_mem (hVo.mem_nhds hy) fun z hz ↦ hqtV z hz
    have hder : HasFDerivAt (fun z ↦ (gradSq X z)⁻¹)
        ((-(gradSq X y ^ 2)⁻¹) • fderiv ℝ (gradSq X) y) y :=
      (hasDerivAt_inv hne).comp_hasFDerivAt y (hgsd y).hasFDerivAt
    unfold PDE.partialDeriv
    rw [hev.fderiv_eq, hder.fderiv, hqtV y hy]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hXi : ∀ (i : Fin 2) (u : List (Fin 2)), u.length ≤ imax + 1 → ∀ z ∈ S,
      |iteratedPartialDeriv u (pd i X) z| ≤ 2 * γ + CX := by
    intro i u _ z hz
    have := hXb (u ++ [i]) (by simp) z hz
    rwa [Analysis.iterPartial_append] at this
  have hsq : gradSq X = fun z ↦ pd 0 X z * pd 0 X z + pd 1 X z * pd 1 X z := by
    funext z; unfold gradSq; ring
  have hP0 := abs_iteratedPartialDeriv_mul_le S (imax + 1) (pd 0 X) (pd 0 X) _ _
    (contDiff_top_partialDeriv (i := 0) hXs) (contDiff_top_partialDeriv (i := 0) hXs)
      (hXi 0) (hXi 0)
  have hP1 := abs_iteratedPartialDeriv_mul_le S (imax + 1) (pd 1 X) (pd 1 X) _ _
    (contDiff_top_partialDeriv (i := 1) hXs) (contDiff_top_partialDeriv (i := 1) hXs)
      (hXi 1) (hXi 1)
  have hfb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ imax → ∀ y ∈ V,
      |iteratedPartialDeriv v (∂[i] (gradSq X)) y| ≤ B := by
    intro i v hv y hy
    have happ : iteratedPartialDeriv v (∂[i] (gradSq X)) =
        iteratedPartialDeriv (v ++ [i]) (gradSq X) := by
      rw [Analysis.iterPartial_append]; rfl
    rw [happ, hsq]
    have hlen : (v ++ [i]).length ≤ imax + 1 := by simp; omega
    have hc0 : ContDiff ℝ ((v ++ [i]).length : ℕ) (fun z ↦ pd 0 X z * pd 0 X z) :=
      ((contDiff_top_partialDeriv (i := 0) hXs).mul (contDiff_top_partialDeriv (i := 0) hXs)).of_le
        (by exact_mod_cast le_top)
    have hc1 : ContDiff ℝ ((v ++ [i]).length : ℕ) (fun z ↦ pd 1 X z * pd 1 X z) :=
      ((contDiff_top_partialDeriv (i := 1) hXs).mul (contDiff_top_partialDeriv (i := 1) hXs)).of_le
        (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_add hc0 hc1 _ le_rfl]
    have h0 := hP0 (v ++ [i]) hlen y (hVS hy)
    have h1 := hP1 (v ++ [i]) hlen y (hVS hy)
    have hBX : (2 * γ + CX) ≤ 2 * (γ + CX) := by linarith
    calc |iteratedPartialDeriv (v ++ [i]) (fun z ↦ pd 0 X z * pd 0 X z) y +
          iteratedPartialDeriv (v ++ [i]) (fun z ↦ pd 1 X z * pd 1 X z) y|
        ≤ 2 ^ (imax + 1) * (2 * γ + CX) * (2 * γ + CX) + 2 ^ (imax + 1) * (2 * γ + CX) *
          (2 * γ + CX) :=
          (abs_add_le _ _).trans (add_le_add h0 h1)
      _ ≤ 2 ^ (imax + 1) * (2 * (γ + CX)) * (2 * (γ + CX)) + 2 ^ (imax + 1) * (2 * (γ + CX)) *
          (2 * (γ + CX)) := by
          gcongr
      _ = 2 ^ (imax + 4) * (γ + CX) ^ 2 := by ring
      _ ≤ B := by linarith
  intro w hw y hy
  have := hQr qt (gradSq X) V B hVo hqts hgs hB1 hq0 hd hfb w hw y hy
  refine this.trans (le_of_eq ?_)
  rw [hB, mul_pow (9 * 2 ^ (imax + 4)) ((γ + CX) ^ 2) er, ← pow_mul]; ring

/-- There is a smooth function `qt` equal to `1/|∇X|²` on the ball of radius `3ℓ'/2` whose
derivatives up to order `imax` are at most `Qt (γ + CX) ^ et` there, with `Qt`, `et` depending only
on `imax`. -/
theorem exists_smooth_inv_gradSq (imax : ℕ) : ∃ Qt : ℝ, 0 ≤ Qt ∧ ∃ et : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
      (∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹) ∧
      (∀ w : List (Fin 2), w.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et) := by
  obtain ⟨Qt, hQt, et, h⟩ := exists_smooth_inv_gradSq_of_bounds imax
  refine ⟨Qt, hQt, et, fun X M γ CX ℓ' hX ↦ ?_⟩
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' hX
  exact h X γ CX ℓ' hX.ℓ'_pos hX.one_le_γ hX.CX_pos hXs hXb (one_ninth_le_gradSq X M γ CX ℓ' hX)

/-- Triangle inequality for five terms. -/
theorem abs_add_five_le (a b c d e : ℝ) :
    |a + b + (c + (d + e))| ≤ |a| + |b| + (|c| + (|d| + |e|)) := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le d e
  have h3 := abs_add_le c (d + e)
  have h4 := abs_add_le (a + b) (c + (d + e))
  linarith

/-- Derivative bound for the expression `Δp + c₁ N (φ₀ ∂₀q + φ₁ ∂₁q) + c₂ N q Lφ` that makes up
`parT`, from bounds on `p`, `q`, the phase derivatives and their Laplacian. Each derivative costs a
factor `λ` and the expression costs `N lr λ`. -/
theorem abs_iteratedPartialDeriv_parT_expr_le (S : Set R2) (n : ℕ) (N lr lam IHC B c₁ c₂ : ℝ)
    (p q φ0 φ1 Lφ : R2 → ℝ)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hφ0 : ContDiff ℝ (⊤ : ℕ∞) φ0)
    (hφ1 : ContDiff ℝ (⊤ : ℕ∞) φ1) (hL : ContDiff ℝ (⊤ : ℕ∞) Lφ)
    (hN : 1 ≤ N) (hlr : 1 ≤ lr) (hlam : 1 ≤ lam) (hlamN : lam ≤ N * lr)
    (hIHC : 0 ≤ IHC) (hB : 1 ≤ B)
    (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 1)
    (hpb : ∀ v : List (Fin 2), v.length ≤ n + 2 → ∀ z ∈ S, |iteratedPartialDeriv v p z| ≤
      IHC * lam ^ v.length)
    (hqb : ∀ v : List (Fin 2), v.length ≤ n + 1 → ∀ z ∈ S, |iteratedPartialDeriv v q z| ≤
      IHC * lam ^ v.length)
    (hφ0b : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v φ0 z| ≤ lr * B)
    (hφ1b : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v φ1 z| ≤ lr * B)
    (hLb : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v Lφ z| ≤ 2 * lr * B) :
    ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun z ↦ lap p z + c₁ * N * (φ0 z * pd 0 q z + φ1 z * pd 1 q z)
          + c₂ * N * (q z * Lφ z)) z| ≤ IHC * (N * lr) * lam * (8 * 2 ^ n * B) *
            lam ^ v.length := by
  intro v hv z hz
  have hN0 : 0 ≤ N := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hp00 : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [0, 0] p) :=
    contDiff_top_iteratedPartialDeriv hp _
  have hp11 : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [1, 1] p) :=
    contDiff_top_iteratedPartialDeriv hp _
  have hq0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 q) := contDiff_top_iteratedPartialDeriv hq [0]
  have hq1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 q) := contDiff_top_iteratedPartialDeriv hq [1]
  have hlap : lap p = fun z ↦
      iteratedPartialDeriv [0, 0] p z + iteratedPartialDeriv [1, 1] p z := by
    rfl
  have hfun : (fun z ↦ lap p z + c₁ * N * (φ0 z * pd 0 q z + φ1 z * pd 1 q z) +
      c₂ * N * (q z * Lφ z)) =
      fun z ↦ (iteratedPartialDeriv [0, 0] p z + iteratedPartialDeriv [1, 1] p z) +
        ((c₁ * N) * (φ0 z * pd 0 q z) +
          ((c₁ * N) * (φ1 z * pd 1 q z) + (c₂ * N) * (Lφ z * q z))) := by
    grind
  have htop : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (v.length : ℕ) f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦
      iteratedPartialDeriv [0, 0] p z + iteratedPartialDeriv [1, 1] p z) :=
    hp00.add hp11
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (c₁ * N) * (φ0 z * pd 0 q z)) :=
    contDiff_const.mul (hφ0.mul hq0)
  have c3 : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (c₁ * N) * (φ1 z * pd 1 q z)) :=
    contDiff_const.mul (hφ1.mul hq1)
  have c4 : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (c₂ * N) * (Lφ z * q z)) := contDiff_const.mul (hL.mul hq)
  rw [hfun, Analysis.iterPartial_add (htop c1) (htop (c2.add (c3.add c4))) v le_rfl,
    Analysis.iterPartial_add (htop c2) (htop (c3.add c4)) v le_rfl,
    Analysis.iterPartial_add (htop c3) (htop c4) v le_rfl,
    Analysis.iterPartial_add (htop hp00) (htop hp11) v le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  rw [← Analysis.iterPartial_append, ← Analysis.iterPartial_append]
  have b1 : |iteratedPartialDeriv (v ++ [0, 0]) p z| ≤ IHC * lam ^ (v.length + 2) := by
    have := hpb (v ++ [0, 0]) (by simp; omega) z hz; simpa using this
  have b2 : |iteratedPartialDeriv (v ++ [1, 1]) p z| ≤ IHC * lam ^ (v.length + 2) := by
    have := hpb (v ++ [1, 1]) (by simp; omega) z hz; simpa using this
  have hgr : ∀ (i : Fin 2) (u : List (Fin 2)), u.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv u (pd i q) y| ≤ (IHC * lam) * lam ^ u.length := by
    intro i u hu y hy
    have := hqb (u ++ [i]) (by simp; omega) y hy
    rw [Analysis.iterPartial_append] at this
    simp only [List.length_append, List.length_singleton, pow_succ] at this
    calc |iteratedPartialDeriv u (pd i q) y| =
          |iteratedPartialDeriv u (iteratedPartialDeriv [i] q) y| := rfl
      _ ≤ IHC * (lam ^ u.length * lam) := this
      _ = IHC * lam * lam ^ u.length := by ring
  have hqb' : ∀ u : List (Fin 2), u.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv u q y| ≤
      IHC * lam ^ u.length :=
    fun u hu y hy ↦ hqb u (by omega) y hy
  have b3 := abs_iteratedPartialDeriv_mul_le_pow S n φ0 (pd 0 q) (lr * B) (IHC * lam) lam hφ0 hq0
      (by positivity)
    (by positivity) hlam hφ0b (hgr 0) v hv z hz
  have b4 := abs_iteratedPartialDeriv_mul_le_pow S n φ1 (pd 1 q) (lr * B) (IHC * lam) lam hφ1 hq1
      (by positivity)
    (by positivity) hlam hφ1b (hgr 1) v hv z hz
  have b5 := abs_iteratedPartialDeriv_mul_le_pow S n Lφ q (2 * lr * B) IHC lam hL hq (by positivity)
    hIHC hlam hLb hqb' v hv z hz
  have hcN : |c₁ * N| ≤ 2 * N := by rw [abs_mul, abs_of_nonneg hN0]; nlinarith
  have hcN' : |c₂ * N| ≤ N := by rw [abs_mul, abs_of_nonneg hN0]; nlinarith
  have e3 : |c₁ * N * iteratedPartialDeriv v (fun z ↦ φ0 z * pd 0 q z) z| ≤
      (2 * N) * (2 ^ n * (lr * B) * (IHC * lam) * lam ^ v.length) := by
    rw [abs_mul]; exact mul_le_mul hcN b3 (abs_nonneg _) (by positivity)
  have e4 : |c₁ * N * iteratedPartialDeriv v (fun z ↦ φ1 z * pd 1 q z) z| ≤
      (2 * N) * (2 ^ n * (lr * B) * (IHC * lam) * lam ^ v.length) := by
    rw [abs_mul]; exact mul_le_mul hcN b4 (abs_nonneg _) (by positivity)
  have e5 : |c₂ * N * iteratedPartialDeriv v (fun z ↦ Lφ z * q z) z| ≤
      N * (2 ^ n * (2 * lr * B) * IHC * lam ^ v.length) := by
    rw [abs_mul]; exact mul_le_mul hcN' b5 (abs_nonneg _) (by positivity)
  set W : ℝ := IHC * (N * lr) * lam * lam ^ v.length * (2 ^ n * B) with hW
  have hlam2 : lam ^ (v.length + 2) ≤ (N * lr) * lam * lam ^ v.length := by
    rw [pow_add, pow_two]
    have : 0 ≤ lam ^ v.length := by positivity
    nlinarith [mul_nonneg this hlam0]
  have h2n1 : (1 : ℝ) ≤ 2 ^ n * B := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hK : 0 ≤ IHC * (N * lr) * lam * lam ^ v.length := by positivity
  have t1 : IHC * lam ^ (v.length + 2) ≤ W := by
    calc IHC * lam ^ (v.length + 2) ≤ IHC * ((N * lr) * lam * lam ^ v.length) :=
          mul_le_mul_of_nonneg_left hlam2 hIHC
      _ = IHC * (N * lr) * lam * lam ^ v.length * 1 := by ring
      _ ≤ W := by rw [hW]; exact mul_le_mul_of_nonneg_left h2n1 hK
  have t3 : (2 * N) * (2 ^ n * (lr * B) * (IHC * lam) * lam ^ v.length) = 2 * W := by rw [hW]; ring
  have t4 : N * (2 ^ n * (2 * lr * B) * IHC * lam ^ v.length) ≤ 2 * W := by
    have : N * (2 ^ n * (2 * lr * B) * IHC * lam ^ v.length) =
        2 * (IHC * (N * lr) * 1 * lam ^ v.length * (2 ^ n * B)) := by ring
    rw [this, hW]
    gcongr
  have hR : IHC * (N * lr) * lam * (8 * 2 ^ n * B) * lam ^ v.length = 8 * W := by rw [hW]; ring
  rw [hR]
  refine (abs_add_five_le _ _ _ _ _).trans ?_
  linarith [b1, b2, e3, e4, e5, t1, t3, t4]

end Layer
end BoussinesqBlowup
