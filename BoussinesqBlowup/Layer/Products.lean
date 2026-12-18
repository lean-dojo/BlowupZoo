/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.Objects
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
# Packets and Lemma 4.5

A packet is an envelope `g` times the sine or cosine of the phase `N l X + ϑ` of harmonic `l`. This
file sets up packets (`phiL`, `phaseΦ`, `packet`), the hypotheses on a phase (`PhaseHyp`) and on an
envelope (`EnvHyp`), and the `C^j` norms of complex functions and vector fields (`cnormOnC`,
`cnormV`).

The main result is Lemma 4.5 (`exists_cnorm_mul_sin_cos_phase_le`), the product estimate for
packets: the `C^j` norm of `g sin(N l X + ϑ)` is at most a constant times
`(γ + CX)^e ∑_i ‖g‖_{C^i} (N l)^(j - i)`. Each derivative costs a factor `N l` when it falls on the
phase. On the way, `hx_grad_band` shows that the gradient of the phase of harmonic `l` stays between
`l/3` and `2lγ` near the origin.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The `C^j` norm on `S` of a complex function, the larger of the norms of its real and imaginary
parts. -/
@[expose] def cnormOnC (S : Set R2) (j : ℕ) (a : R2 → ℂ) : ℝ≥0∞ :=
  max (Analysis.cnormOn S j (fun x ↦ (a x).re)) (Analysis.cnormOn S j (fun x ↦ (a x).im))

/-- The `C^j` norm of a vector field on the plane, the larger of the norms of its two components. -/
@[expose] def cnormV (j : ℕ) (v : R2 → R2) : ℝ≥0∞ :=
  max (Analysis.cnorm j (fun x ↦ v x 0)) (Analysis.cnorm j (fun x ↦ v x 1))

/-- The phase `l X` of harmonic `l`. -/
@[expose] def phiL (l : ℕ) (X : R2 → ℝ) : R2 → ℝ := fun y ↦ (l : ℝ) * X y

/-- The full phase `N l X + ϑ` of harmonic `l` with offset `ϑ`. -/
@[expose] def phaseΦ (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) (x : R2) : ℝ := N * phiL l X x + ϑ

/-- The packet `g cos(N l X + ϑ)`, an envelope against the cosine of the phase of harmonic `l`. -/
@[expose] def packet (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (x : R2) : ℝ :=
  g x * Real.cos (phaseΦ N l X ϑ x)

/-- The hypotheses on a phase used by Lemmas 4.2 and 4.5: `HX` with `γ ≥ 1`, `CX > 0` and a radius
`ℓ'` in `(0, ell0' γ CX]`. -/
structure PhaseHyp (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) : Prop where
  /-- The phase satisfies `HX`. -/
  hx : HX X M γ CX ℓ'
  /-- `γ ≥ 1`. -/
  one_le_γ : 1 ≤ γ
  /-- `CX > 0`. -/
  CX_pos : 0 < CX
  /-- The radius is positive, `ℓ' > 0`. -/
  ℓ'_pos : 0 < ℓ'
  /-- The radius is at most `ell0' γ CX`, small enough that `|∇X| ≥ 1/3` on the ball of radius
  `2ℓ'`. -/
  ℓ'_le : ℓ' ≤ ell0' γ CX

/-- The hypotheses on an envelope `g` of a packet: smooth, supported in the ball of radius `ℓ'`,
with `C^i` norms at most `G0 λ^i` for `i ≤ imax`, where `1 ≤ λ ≤ N l` and `λ ℓ' ≥ 1`. -/
structure EnvHyp (g : R2 → ℝ) (ℓ' G0 lam Nl : ℝ) (imax : ℕ) : Prop where
  /-- The envelope is smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- The envelope is supported in the ball of radius `ℓ'`. -/
  supp : tsupport g ⊆ Metric.ball (0 : R2) ℓ'
  /-- The size `G0` is nonnegative. -/
  G0_nonneg : 0 ≤ G0
  /-- The inverse scale `λ` is at least one. -/
  one_le_lam : 1 ≤ lam
  /-- `λ` is at most the frequency `N l` of the packet. -/
  lam_le : lam ≤ Nl
  /-- `λ ℓ' ≥ 1`, so the envelope varies on a scale no larger than its support. -/
  lam_ell : 1 ≤ lam * ℓ'
  /-- `‖g‖_{C^i} ≤ G0 λ^i` for every `i ≤ imax`. -/
  bound : ∀ i ≤ imax, Analysis.cnorm i g ≤ ENNReal.ofReal (G0 * lam ^ i)

/-- Under `PhaseHyp`, the gradient of the phase stays between `1/3` and `2γ` on the ball of radius
`2ℓ'`. -/
theorem hx_grad_band_X (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 3 ≤ gradSize X x ∧ gradSize X x ≤ 2 * γ := by
  intro x hx
  have hdev := h.hx.grad_dev x hx
  have hlo := h.hx.grad_lower
  have hup := h.hx.grad_upper
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hℓle : ℓ' ≤ Real.sqrt ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / CX) :=
    le_trans h.ℓ'_le (min_le_right _ _)
  set c : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc_le : c ≤ 1 := by nlinarith
  have hc_gt : 1 / 3 < c := by nlinarith
  have hsq : ℓ' ^ 2 ≤ (c - 1 / 3) / CX := by
    have h1 : ℓ' ^ 2 ≤ Real.sqrt ((c - 1 / 3) / CX) ^ 2 := pow_le_pow_left₀ hℓ.le hℓle 2
    rwa [Real.sq_sqrt (div_nonneg (by linarith) hCX.le)] at h1
  have key : CX * ℓ' ^ 2 ≤ c - 1 / 3 := by
    rw [le_div_iff₀ hCX] at hsq; linarith
  unfold gradSize at hlo hup ⊢
  have h1 := norm_sub_norm_le (fderiv ℝ X 0) (fderiv ℝ X x)
  have h2 := norm_sub_norm_le (fderiv ℝ X x) (fderiv ℝ X 0)
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- Under `PhaseHyp`, the gradient of the phase `l X` of harmonic `l` stays between `l/3` and `2lγ`
on the ball of radius `2ℓ'`. -/
theorem hx_grad_band (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (l : ℕ) :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
      (l : ℝ) / 3 ≤ gradSize (phiL l X) x ∧ gradSize (phiL l X) x ≤ 2 * l * γ := by
  intro x hx
  obtain ⟨h13, h2γ⟩ := hx_grad_band_X X M γ CX ℓ' h x hx
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXd : DifferentiableAt ℝ X x := by
    have hXG : X = Analysis.Poly.eval G := funext hG
    rw [hXG]; exact (Analysis.R10_propagator_aux1 G) x
  have hf : fderiv ℝ (phiL l X) x = (l : ℝ) • fderiv ℝ X x := by
    unfold phiL; exact fderiv_const_mul hXd (l : ℝ)
  have hgs : gradSize (phiL l X) x = (l : ℝ) * gradSize X x := by
    unfold gradSize; rw [hf, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg l)]
  rw [hgs]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  constructor
  · have := mul_le_mul_of_nonneg_left h13 hl0
    linarith
  · nlinarith

/-- Every partial derivative of order above `p + q` of the monomial `c x₀^p x₁^q` vanishes. -/
private theorem const_mul_monom_high_deriv_eq_zero (w : List (Fin 2)) (p q : ℕ) (c : ℝ)
    (hw : p + q < w.length) :
    iteratedPartialDeriv w (fun x ↦ c * Analysis.monom p q x) = fun _ ↦ 0 := by
  rw [Analysis.iteratedPartialDeriv_const_mul_monom]
  have hc := PDE.count_zero_add_count_one w
  funext x
  rcases lt_or_ge p (w.count 0) with h0 | h0
  · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr h0]; simp
  · have h1 : q < w.count 1 := by omega
    rw [(Nat.descFactorial_eq_zero_iff_lt).mpr h1]; simp

/-- A polynomial of degree `M` is smooth and its partial derivatives of order above `M` vanish. -/
theorem poly_eval_high_deriv_eq_zero {M : ℕ} (G : Analysis.Poly M) :
    ContDiff ℝ (⊤ : ℕ∞) (Analysis.Poly.eval G) ∧
    ∀ w : List (Fin 2), M < w.length → iteratedPartialDeriv w (Analysis.Poly.eval G) =
      fun _ ↦ 0 := by
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrepr]
  refine ⟨ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _, fun w hw ↦ ?_⟩
  rw [Analysis.iterPartial_finset_sum _ _ (fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  funext x
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  rw [const_mul_monom_high_deriv_eq_zero w _ _ _ (lt_of_le_of_lt ij.property hw)]

/-- The linear Taylor polynomial of a function is smooth and its partial derivatives of order at
least two vanish. -/
theorem taylorTrunc_one_high_deriv_eq_zero (g : R2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Analysis.taylorTrunc 1 g) ∧
    ∀ w : List (Fin 2), 2 ≤ w.length → iteratedPartialDeriv w (Analysis.taylorTrunc 1 g) =
      fun _ ↦ 0 := by
  rw [Analysis.taylorTrunc_eq_sum_monom]
  refine ⟨ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _,
    fun w hw ↦ ?_⟩
  rw [Analysis.iterPartial_finset_sum _ _ (fun i _ ↦
    ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  funext x
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Analysis.iterPartial_finset_sum _ _ (fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_range] at hi hj
  rw [const_mul_monom_high_deriv_eq_zero w _ _ _ (by omega)]

/-- Under `PhaseHyp` the phase is smooth and all its partial derivatives of order at least one are
at most `2γ + CX` on the ball of radius `2ℓ'`. -/
theorem abs_iteratedPartialDeriv_phase_le (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') :
    ContDiff ℝ (⊤ : ℕ∞) X ∧ ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  obtain ⟨hsm, hvan⟩ := poly_eval_high_deriv_eq_zero G
  rw [← hXG] at hsm hvan
  refine ⟨hsm, fun v hv y hy ↦ ?_⟩
  have hCX := h.CX_pos
  have hγ := h.one_le_γ
  rcases lt_or_ge M v.length with hM | hM
  · rw [hvan v hM]; simp only [abs_zero]; linarith
  rcases eq_or_lt_of_le hv with h1 | h2
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp h1.symm
    have hb := (hx_grad_band_X X M γ CX ℓ' h y hy).2
    unfold gradSize at hb
    have hle : |iteratedPartialDeriv [i] X y| ≤ ‖fderiv ℝ X y‖ := by
      change |fderiv ℝ X y (EuclideanSpace.single i (1 : ℝ))| ≤ _
      have h1 := (fderiv ℝ X y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
      exact h1
    linarith
  · have hn := h.hx.nonlin v.length (by omega)
    have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
    have hpow : ℓ' ^ (max (3 - v.length) 0) ≤ 1 := pow_le_one₀ h.ℓ'_pos.le hℓ1
    have hr : 0 ≤ CX * ℓ' ^ (max (3 - v.length) 0) := by
      have := h.ℓ'_pos; positivity
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hn v le_rfl y hy
    obtain ⟨hTsm, hTvan⟩ := taylorTrunc_one_high_deriv_eq_zero X
    have hfun : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) =
        fun x ↦ X x + (-1 : ℝ) * Analysis.taylorTrunc 1 X x := by grind
    have hXn : ContDiff ℝ v.length X := hsm.of_le (by exact_mod_cast le_top)
    have hTn : ContDiff ℝ v.length (fun x ↦ (-1 : ℝ) * Analysis.taylorTrunc 1 X x) :=
      (contDiff_const.mul hTsm).of_le (by exact_mod_cast le_top)
    rw [hfun, Analysis.iterPartial_add hXn hTn v le_rfl] at hpt
    simp only [Analysis.iterPartial_const_mul, hTvan v (by omega), mul_zero, add_zero] at hpt
    have : CX * ℓ' ^ (max (3 - v.length) 0) ≤ CX := by nlinarith
    linarith

/-- The induction step of `exists_abs_deriv_sin_cos_phase_le`: if the derivatives of order at most
`|u|` of the sine and cosine of the phase are at most `B` on the ball of radius `2ℓ'`, then those of
order `|u| + 1` are at most `N l 2^|u| (2γ + CX) B`. -/
private theorem abs_deriv_sin_cos_phase_succ_le (X : R2 → ℝ) (γ CX ℓ' : ℝ)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    (N : ℝ) (l : ℕ) (ϑ : ℝ) (u : List (Fin 2)) (i : Fin 2) (B : ℝ)
    (hS : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) y| ≤ B)
    (hC : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) y| ≤ B) :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv (u ++ [i]) (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) x| ≤
          |N * l| * (2 ^ u.length * (2 * γ + CX) * B) ∧
      |iteratedPartialDeriv (u ++ [i]) (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) x| ≤
          |N * l| * (2 ^ u.length * (2 * γ + CX) * B) := by
  intro x hx
  have hX' : ∀ m : ℕ, ContDiff ℝ m X := contDiff_infty.mp hXs
  have hXd : Differentiable ℝ X := (hX' 1).differentiable one_ne_zero
  have hΦ : ∀ y, HasFDerivAt (phaseΦ N l X ϑ) ((N * (l : ℝ)) • fderiv ℝ X y) y := by
    intro y
    have h1 := ((((hXd y).hasFDerivAt).const_mul (l : ℝ)).const_mul N).add_const ϑ
    rw [smul_smul] at h1
    exact h1
  have hΦc : ∀ m : ℕ, ContDiff ℝ m (phaseΦ N l X ϑ) := fun m ↦ by
    change ContDiff ℝ m (fun y ↦ N * ((l : ℝ) * X y) + ϑ)
    exact (contDiff_const.mul (contDiff_const.mul (hX' m))).add contDiff_const
  have hdS : ∂[i] (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) =
      fun y ↦ (N * l) * (∂[i] X y * Real.cos (phaseΦ N l X ϑ y)) := by
    funext y
    simp only [PDE.partialDeriv]
    rw [(hΦ y).sin.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hdC : ∂[i] (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) =
      fun y ↦ (-(N * l)) * (∂[i] X y * Real.sin (phaseΦ N l X ϑ y)) := by
    funext y
    simp only [PDE.partialDeriv]
    rw [(hΦ y).cos.fderiv]
    simp only [smul_apply, smul_eq_mul, neg_mul]
    ring
  have hPc : ContDiff ℝ u.length (∂[i] X) :=
    Analysis.cnorm_lt_top_aux2 (hX' (u.length + 1)) [i] u.length
      (by simp only [List.length_singleton]; omega)
  have hSc : ContDiff ℝ u.length (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) := (hΦc u.length).sin
  have hCc : ContDiff ℝ u.length (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) := (hΦc u.length).cos
  have hPb : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (∂[i] X) y| ≤ 2 * γ + CX := by
    intro v _ y hy
    have h2 := hXb (v ++ [i]) (by simp) y hy
    rwa [Analysis.iterPartial_append] at h2
  have k1 := Analysis.abs_iteratedPartialDeriv_mul_le_on _ u (∂[i] X) _ (2 * γ + CX) B hPc
      hCc hPb hC x hx
  have k2 := Analysis.abs_iteratedPartialDeriv_mul_le_on _ u (∂[i] X) _ (2 * γ + CX) B hPc
      hSc hPb hS x hx
  constructor
  · rw [Analysis.iterPartial_append]
    change |iteratedPartialDeriv u (∂[i] (fun y ↦ Real.sin (phaseΦ N l X ϑ y))) x| ≤ _
    rw [hdS, Analysis.iterPartial_const_mul]
    change |(N * l) * iteratedPartialDeriv u
      (fun y ↦ ∂[i] X y * Real.cos (phaseΦ N l X ϑ y)) x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
  · rw [Analysis.iterPartial_append]
    change |iteratedPartialDeriv u (∂[i] (fun y ↦ Real.cos (phaseΦ N l X ϑ y))) x| ≤ _
    rw [hdC, Analysis.iterPartial_const_mul]
    change |(-(N * l)) * iteratedPartialDeriv u
      (fun y ↦ ∂[i] X y * Real.sin (phaseΦ N l X ϑ y)) x| ≤ _
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left k2 (abs_nonneg _)

/-- For each order `n` there is a constant `A` such that, for every phase with derivatives of order
at least one bounded by `2γ + CX` on the ball of radius `2ℓ'`, the derivatives of order at most `n`
of the sine and cosine of `N l X + ϑ` are at most `A (γ + CX)^n (N l)^k` there, with `k` the
order. -/
theorem exists_abs_deriv_sin_cos_phase_le : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (X : R2 → ℝ) (γ CX ℓ' : ℝ), 1 ≤ γ → 0 < CX → ContDiff ℝ (⊤ : ℕ∞) X →
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (w : List (Fin 2)), w.length ≤ n →
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) x| ≤
          A * (γ + CX) ^ n * (N * l) ^ w.length ∧
      |iteratedPartialDeriv w (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) x| ≤
          A * (γ + CX) ^ n * (N * l) ^ w.length
  | 0 => by
      refine ⟨1, zero_le_one, fun X γ CX ℓ' _ _ _ _ N _ l _ ϑ w hw x _ ↦ ?_⟩
      have h0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst h0
      simp [iteratedPartialDeriv_word, Real.abs_sin_le_one, Real.abs_cos_le_one]
  | n + 1 => by
      obtain ⟨A, hA0, hA⟩ := exists_abs_deriv_sin_cos_phase_le n
      refine ⟨2 ^ (n + 1) * A, by positivity,
          fun X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ w hw x hx ↦ ?_⟩
      have hb : 1 ≤ γ + CX := by linarith
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hNl : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
      have hmono : ∀ k : ℕ, A * (γ + CX) ^ n * (N * l) ^ k ≤
          2 ^ (n + 1) * A * (γ + CX) ^ (n + 1) * (N * l) ^ k := by
        intro k
        have h1 : (γ + CX) ^ n ≤ (γ + CX) ^ (n + 1) := pow_le_pow_right₀ hb (Nat.le_succ n)
        have h3 : A ≤ 2 ^ (n + 1) * A := le_mul_of_one_le_left hA0 (one_le_pow₀ (by norm_num))
        exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h1 (by positivity) (by positivity))
          (by positivity)
      rcases Nat.lt_or_ge w.length (n + 1) with hlt | hge
      · have h3 := hA X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ w (by omega) x hx
        exact ⟨h3.1.trans (hmono _), h3.2.trans (hmono _)⟩
      · have hlen : w.length = n + 1 := le_antisymm hw hge
        obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
          rcases List.eq_nil_or_concat w with h0 | ⟨u, i, h0⟩
          · subst h0; simp at hlen
          · exact ⟨u, i, by rw [h0, List.concat_eq_append]⟩
        simp only [List.length_append, List.length_singleton] at hlen
        have hu : u.length = n := by omega
        have hBm : ∀ v : List (Fin 2), v.length ≤ u.length →
            A * (γ + CX) ^ n * (N * l) ^ v.length ≤ A * (γ + CX) ^ n * (N * l) ^ n :=
          fun v hv ↦ mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hNl (by omega)) (by positivity)
        have step := abs_deriv_sin_cos_phase_succ_le X γ CX ℓ' hXs hXb N l ϑ u i
          (A * (γ + CX) ^ n * (N * l) ^ n)
          (fun v hv y hy ↦
            ((hA X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ v (by omega) y hy).1).trans (hBm v hv))
          (fun v hv y hy ↦
            ((hA X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ v (by omega) y hy).2).trans (hBm v hv))
          x hx
        have habs : |N * (l : ℝ)| = N * l := abs_of_nonneg (by positivity)
        rw [habs, hu] at step
        have hfin : N * l * (2 ^ n * (2 * γ + CX) * (A * (γ + CX) ^ n * (N * l) ^ n)) ≤
            2 ^ (n + 1) * A * (γ + CX) ^ (n + 1) * (N * l) ^ (u ++ [i]).length := by
          rw [List.length_append, List.length_singleton, hu]
          have h2 : 2 * γ + CX ≤ 2 * (γ + CX) := by linarith
          have h4 : N * l * (2 ^ n * (2 * γ + CX) * (A * (γ + CX) ^ n * (N * l) ^ n)) ≤
              N * l * (2 ^ n * (2 * (γ + CX)) * (A * (γ + CX) ^ n * (N * l) ^ n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) (by positivity)
          refine h4.trans (le_of_eq ?_); ring
        exact ⟨step.1.trans hfin, step.2.trans hfin⟩

/-- The `C^n` norm on the ball of radius `2ℓ'` of the sine and cosine of `N l X + ϑ` is at most
`C (γ + CX)^e (N l)^n`, for some constants `C` and `e` that depend only on `n`. -/
theorem exists_cnormOn_sin_cos_phase_le : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (γ CX ℓ' : ℝ), 1 ≤ γ → 0 < CX → ContDiff ℝ (⊤ : ℕ∞) X →
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ),
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) n (fun x ↦ Real.sin (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (N * l) ^ n) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) n (fun x ↦ Real.cos (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (N * l) ^ n) := by
  intro n
  obtain ⟨A, hA0, hA⟩ := exists_abs_deriv_sin_cos_phase_le n
  refine ⟨A, hA0, n, fun X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hm : ∀ w : List (Fin 2), w.length ≤ n →
      A * (γ + CX) ^ n * (N * l) ^ w.length ≤ A * (γ + CX) ^ n * (N * l) ^ n := by
    intro w hw
    have : 0 ≤ γ + CX := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hNl hw) (by positivity)
  constructor
  · exact Analysis.cnormOn_le_of_forall fun w hw x hx ↦
      ((hA X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ w hw x hx).1).trans (hm w hw)
  · exact Analysis.cnormOn_le_of_forall fun w hw x hx ↦
      ((hA X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ w hw x hx).2).trans (hm w hw)

/-- The sine and cosine of the phase `phaseΦ N l X ϑ` are smooth when `X` is. -/
theorem contDiff_sin_cos_phaseΦ {X : R2 → ℝ} (hXs : ContDiff ℝ (⊤ : ℕ∞) X) (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (phaseΦ N l X ϑ) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ N * ((l : ℝ) * X y) + ϑ)
    exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  exact ⟨hΦ.sin, hΦ.cos⟩

/-- Under `PhaseHyp` the sine and cosine of the phase `N l X + ϑ` are smooth. -/
theorem contDiff_sin_cos_phase (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) :=
  contDiff_sin_cos_phaseΦ (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h).1 N l ϑ

/-- Product estimate for an envelope `g` supported in the ball of radius `ℓ'` and a smooth `T` whose
derivatives of order `k ≤ j` are at most `K L^k` on the ball of radius `2ℓ'`: the `C^j` norm of
`g T` is at most `2^j K ∑_{i ≤ j} ‖g‖_{C^i} L^(j - i)`. -/
theorem cnorm_mul_le_of_deriv_bound (j : ℕ) (g T : R2 → ℝ) (ℓ' K L : ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hTb : ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ K * L ^ v.length) :
    Analysis.cnorm j (fun x ↦ g x * T x) ≤
      ENNReal.ofReal (2 ^ j * K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i)) := by
  have hcomp : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport g)
      (hsupp.trans Metric.ball_subset_closedBall)
  have hfs : ∀ m : ℕ, ContDiff ℝ m g := contDiff_infty.mp hg
  have hfin : ∀ m : ℕ, Analysis.cnorm m g ≠ ⊤ := fun m ↦ (Analysis.cnorm_lt_top (hfs m) hcomp).ne
  have hTs : ∀ m : ℕ, ContDiff ℝ m T := contDiff_infty.mp hT
  have hL0 : 0 ≤ L := by linarith
  have hterm0 : ∀ i ∈ Finset.range (j + 1), 0 ≤ Analysis.cn i g * L ^ (j - i) :=
    fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg hL0 _)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i) :=
    Finset.sum_nonneg hterm0
  have hM0 : 0 ≤ K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i) := mul_nonneg hK hS0
  have hball : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (2 * ℓ') := by
    rcases le_or_gt ℓ' 0 with hℓ | hℓ
    · rw [Metric.ball_eq_empty.mpr hℓ]; exact Set.empty_subset _
    · exact Metric.ball_subset_ball (by linarith)
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u g y| * |iteratedPartialDeriv v T y| ≤
        K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i) := by
    intro u v huv y hy
    have h1 : |iteratedPartialDeriv u g y| ≤ Analysis.cn u.length g :=
      Analysis.abs_iterPartial_le_cn (hfin _) u le_rfl y
    have h2 := hTb v (by omega) y hy
    have hul : u.length ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have h3 : L ^ v.length ≤ L ^ (j - u.length) := pow_le_pow_right₀ hL (by omega)
    calc |iteratedPartialDeriv u g y| * |iteratedPartialDeriv v T y|
        ≤ Analysis.cn u.length g * (K * L ^ v.length) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Analysis.cn_nonneg _ _)
      _ ≤ Analysis.cn u.length g * (K * L ^ (j - u.length)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) (Analysis.cn_nonneg _ _)
      _ = K * (Analysis.cn u.length g * L ^ (j - u.length)) := by ring
      _ ≤ K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i) :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum hterm0 hul) hK
  have hrew : (2 : ℝ) ^ j * K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i) =
      2 ^ j * (K * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * L ^ (j - i)) := by ring
  rw [hrew]
  by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
  · have h := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) (2 * ℓ')) w g T
        _ (hfs _) (hTs _)
      hM x hx
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hM0)
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w (fun y ↦ g y * T y)) :=
      fun h ↦ hx (hball (hsupp ((tsupport_iteratedPartialDeriv_subset w _).trans
        (tsupport_mul_subset_left (f := g) (g := T)) h)))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) _) hM0

/-- Lemma 4.5 for any smooth phase `X` whose derivatives of order at least one are bounded by
`2 * γ + CX` on the ball of radius `2 * ℓ'`. -/
theorem cnorm_mul_trig_phaseΦ_le : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (γ CX ℓ' : ℝ), 1 ≤ γ → 0 < CX → ContDiff ℝ (⊤ : ℕ∞) X →
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) := by
  intro j
  choose Cf hCf0 ef hCf using exists_cnormOn_sin_cos_phase_le
  have hCs0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), Cf k := Finset.sum_nonneg fun k _ ↦ hCf0 k
  refine ⟨2 ^ j * ∑ k ∈ Finset.range (j + 1), Cf k, by positivity,
    ∑ k ∈ Finset.range (j + 1), ef k, ?_⟩
  intro X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ g hg hsupp
  obtain ⟨hSs, hCs⟩ := contDiff_sin_cos_phaseΦ hXs N l ϑ
  have hb : 1 ≤ γ + CX := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hK : 0 ≤ (∑ k ∈ Finset.range (j + 1), Cf k) * (γ + CX) ^
      (∑ k ∈ Finset.range (j + 1), ef k) :=
    by positivity
  have hpt : ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ Real.sin (phaseΦ N l X ϑ y)) y| ≤
          (∑ k ∈ Finset.range (j + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (j + 1), ef k) *
            (N * l) ^ v.length ∧
      |iteratedPartialDeriv v (fun y ↦ Real.cos (phaseΦ N l X ϑ y)) y| ≤
          (∑ k ∈ Finset.range (j + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (j + 1), ef k) *
            (N * l) ^ v.length := by
    intro v hv y hy
    obtain ⟨h1, h2⟩ := hCf v.length X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ
    have hr : 0 ≤ Cf v.length * (γ + CX) ^ ef v.length * (N * l) ^ v.length := by
      have := hCf0 v.length; positivity
    have hmem : v.length ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have hc1 : Cf v.length ≤ ∑ k ∈ Finset.range (j + 1), Cf k :=
      Finset.single_le_sum (fun k _ ↦ hCf0 k) hmem
    have he1 : (γ + CX) ^ ef v.length ≤ (γ + CX) ^ (∑ k ∈ Finset.range (j + 1), ef k) :=
      pow_le_pow_right₀ hb (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (ef k)) hmem)
    have hle : Cf v.length * (γ + CX) ^ ef v.length * (N * l) ^ v.length ≤
        (∑ k ∈ Finset.range (j + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (j + 1), ef k) *
          (N * l) ^ v.length :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc1 he1 (by positivity) hCs0) (by positivity)
    exact ⟨(Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr h1 v le_rfl y hy).trans hle,
      (Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr h2 v le_rfl y hy).trans hle⟩
  constructor
  · have := cnorm_mul_le_of_deriv_bound j g _ ℓ' _ _ hg hsupp hSs hK hNl
        (fun v hv y hy ↦ (hpt v hv y hy).1)
    convert this using 2; ring
  · have := cnorm_mul_le_of_deriv_bound j g _ ℓ' _ _ hg hsupp hCs hK hNl
        (fun v hv y hy ↦ (hpt v hv y hy).2)
    convert this using 2; ring

/-- Lemma 4.5: for each `j` there are constants `C` and `e` such that, for every phase satisfying
`PhaseHyp` and every smooth envelope `g` supported in the ball of radius `ℓ'`, the `C^j` norms of
`g sin(N l X + ϑ)` and `g cos(N l X + ϑ)` are at most
`C (γ + CX)^e ∑_{i ≤ j} ‖g‖_{C^i} (N l)^(j - i)`, for `N ≥ 1` and `l ≥ 1`. -/
theorem exists_cnorm_mul_sin_cos_phase_le : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i)) := by
  intro j
  obtain ⟨C, hC, e, h45⟩ := cnorm_mul_trig_phaseΦ_le j
  exact ⟨C, hC, e, fun X M γ CX ℓ' h ↦
      h45 X γ CX ℓ' h.one_le_γ h.CX_pos (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h).1
    (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h).2⟩

end Layer
end BoussinesqBlowup
