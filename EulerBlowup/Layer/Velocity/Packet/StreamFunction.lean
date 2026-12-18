/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Geometry.Objects
import BoussinesqBlowup.Layer.Velocity
public import BoussinesqBlowup.Layer.Products
import PDE.FDeriv.PartialDeriv.Transforms
import CAS.CEGA
import BoussinesqBlowup.Layer.Iteration.ErrorRows.EnvelopeScale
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
# The truncated stream function of a ring packet

We define the recentred velocity law `KN`, the phase and envelope hypotheses `PhaseHypRing`,
`PhaseRegimeRing` and `EnvHypRing`, the ring operator `TLop` on complex amplitudes, the amplitudes
`aRing`, the truncated stream function `PsiK_ring`, the explicit velocity `vKRing`, the remainder
`rKRing` and the `sin` and `cos` parts of the packet velocity. The truncated stream function
solves `-L Ψ_K = r · packet - r_K` (`neg_opLN_PsiK_ring_eq`), Lemma 4.2 on the ring, so on the
half-plane `r > 0` the recentred velocity of the packet differs from `vKRing` by the velocity law
applied to the remainder (`KN_packet_sub_vK_ring`). The amplitudes are smooth with support in the
support of the envelope (`contDiff_aRing_re_im`), and smooth stand-ins for `1 / |∇X|²` and `1 / r`
with bounded derivatives prepare the size estimates (`exists_smooth_inv_gradSq_ring`,
`exists_radN_inv_bounds`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring

/-- `C^j` norm on a set `S` of a plane vector field, the larger of the norms of its two components.
-/
@[expose] def cnormVOn (S : Set R2) (j : ℕ) (v : R2 → R2) : ℝ≥0∞ :=
  max (Analysis.cnormOn S j (fun x ↦ v x 0)) (Analysis.cnormOn S j (fun x ↦ v x 1))

/-- The velocity law `K` recentred at the node `xc`: the source is placed at offset `y - xc` and the
velocity read at `xc + x`. -/
@[expose] def KN (K : (R2 → ℝ) → R2 → R2) (xc : R2) (f : R2 → ℝ) (x : R2) : R2 :=
  K (fun y ↦ f (y - xc)) (xc + x)

namespace Layer

open PDE

/-- Phase hypotheses at the node on the ring: `X` vanishes at 0, is a polynomial of degree `M`, has
gradient size between `2 ^ (-1/2)` and `γ` at 0, and its part beyond the linear Taylor polynomial
has `C^j` norm at most `CX ℓ' ^ max (2 - j) 0` on the ball of radius `2 ℓ'`, with gradient moving by
at most `CX ℓ'` there. -/
structure PhaseHypRing (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) : Prop where
  /-- The phase vanishes at the node. -/
  zero : X 0 = 0
  /-- The phase is a polynomial of degree `M`. -/
  poly : ∃ G : Analysis.Poly M, ∀ x, X x = Analysis.Poly.eval G x
  /-- Its gradient at the node has size at least `2 ^ (-1/2)`. -/
  grad_lower : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ gradSize X 0
  /-- Its gradient at the node has size at most `γ`. -/
  grad_upper : gradSize X 0 ≤ γ
  /-- The nonlinear part of the phase is small on the ball of radius `2 ℓ'`. -/
  nonlin : ∀ j ≤ M + 2,
    Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun x ↦ X x - Analysis.taylorTrunc 1 X x) ≤
      ENNReal.ofReal (CX * ℓ' ^ (max (2 - j) 0))
  /-- The gradient moves by at most `CX ℓ'` on that ball. -/
  grad_dev : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), ‖fderiv ℝ X x - fderiv ℝ X 0‖ ≤ CX * ℓ'

/-- The largest admissible packet radius on the ring: the minimum of 1, `R₀ / 2` and
`(2 ^ (-1/2) - 1/3) / CX`. -/
@[expose] def ell0Ring (rg : RingGeom) (_γ CX : ℝ) : ℝ :=
  min 1 (min (rg.R₀ / 2) ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / CX))

/-- The ring phase regime: the phase hypotheses hold with `γ ≥ 1`, `CX > 0` and a packet radius
`0 < ℓ' ≤ ell0Ring`. -/
structure PhaseRegimeRing (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) : Prop where
  /-- The phase hypotheses. -/
  hx : PhaseHypRing X M γ CX ℓ'
  /-- `γ` is at least 1. -/
  one_le_γ : 1 ≤ γ
  /-- `CX` is positive. -/
  CX_pos : 0 < CX
  /-- The packet radius is positive. -/
  ℓ'_pos : 0 < ℓ'
  /-- The packet radius is at most `ell0Ring`. -/
  ℓ'_le : ℓ' ≤ ell0Ring rg γ CX

/-- Envelope hypotheses for a packet: `g` is smooth, supported in the ball of radius `ℓ'`, with
`C^i` norm at most `G0 λ ^ i` for `i ≤ imax`, where `1 / r₀ ≤ λ ≤ N l` and `λ ℓ' ≥ 1`. -/
structure EnvHypRing (rg : RingGeom) (g : R2 → ℝ) (ℓ' G0 lam Nl : ℝ) (imax : ℕ) : Prop where
  /-- The envelope is smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- It is supported in the ball of radius `ℓ'`. -/
  supp : tsupport g ⊆ Metric.ball (0 : R2) ℓ'
  /-- The size `G0` is nonnegative. -/
  G0_nonneg : 0 ≤ G0
  /-- The envelope frequency `λ` is at least `1 / r₀`, so the curvature of the ring costs no more
  than a derivative. -/
  r0inv_le_lam : rg.r₀⁻¹ ≤ lam
  /-- The envelope frequency is at most the packet frequency `N l`. -/
  lam_le : lam ≤ Nl
  /-- The envelope frequency times the radius is at least 1. -/
  lam_ell : 1 ≤ lam * ℓ'
  /-- The `C^i` norm of the envelope is at most `G0 λ ^ i`. -/
  bound : ∀ i ≤ imax, Analysis.cnorm i g ≤ ENNReal.ofReal (G0 * lam ^ i)

/-- The offsets from the node `xc` at positive distance from the axis. -/
@[expose] def halfPlaneN (rg : RingGeom) (xc : R2) : Set R2 := {x | 0 < rg.radN xc x}

/-- The ring operator `T` on complex amplitudes: the planar `Layer.parT` minus
`r⁻¹ (∂_r a + i N ∂_r φ a)`, which is what `-r⁻¹ ∂_r` does to `a e^{iNφ}`. -/
@[expose] def TLop (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (a : R2 → ℂ) (x : R2) : ℂ :=
  Layer.parT N φl a x -
    (((rg.radN xc x)⁻¹ : ℝ) : ℂ) * (Layer.pdC 1 a x + Complex.I * N * (pd 1 φl x : ℂ) * a x)

/-- Terms of the ring stream-function amplitude: `a₀ = r g / (N² |∇φ|²)` and
`a_{k+1} = T a_k / (N² |∇φ|²)` with the ring operator `TLop`. -/
@[expose] def aRing (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) : ℕ → R2 → ℂ
  | 0 => fun x ↦ ((rg.radN xc x * g x : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq φl x : ℝ) : ℂ)
  | k + 1 =>
      fun x ↦ TLop rg xc N φl (aRing rg xc N φl g k) x / ((N ^ 2 * Layer.gradSq φl x : ℝ) : ℂ)

/-- The truncated amplitude `a₀ + ... + a_K`. -/
@[expose]
def ARing (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), aRing rg xc N φl g k x

/-- The truncated ring stream function `Re (A_K e^{i(Nφ + ϑ)})`. -/
@[expose] def PsiK_ring (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : ℝ :=
  (ARing rg xc N φl g K x * Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ))).re

/-- The explicit velocity `-r⁻¹ ∇^⊥ Ψ_K` of the truncated stream function. -/
@[expose] def vKRing (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  -((rg.radN xc x)⁻¹ • perpGrad (PsiK_ring rg xc N φl ϑ g K) x)

/-- The remainder `Re (e^{i(Nφ + ϑ)} N² |∇φ|² a_{K+1})` left by the truncated stream function. -/
@[expose] def rKRing (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : ℝ :=
  (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) * ((N ^ 2 * Layer.gradSq φl x : ℝ) : ℂ) *
    aRing rg xc N φl g (K + 1) x).re

/-- The ring operator `∂_r² - r⁻¹ ∂_r + ∂_z²` with `r` measured at the node offset. -/
def opLN (rg : RingGeom) (xc : R2) (Ψ : R2 → ℝ) (x : R2) : ℝ :=
  pd 1 (pd 1 Ψ) x - (rg.radN xc x)⁻¹ * pd 1 Ψ x + pd 0 (pd 0 Ψ) x

/-- The ring operator `opLN` on complex functions. -/
def opLNC (rg : RingGeom) (xc : R2) (A : R2 → ℂ) (x : R2) : ℂ :=
  Layer.pdC 1 (Layer.pdC 1 A) x - (((rg.radN xc x)⁻¹ : ℝ) : ℂ) * Layer.pdC 1 A x +
    Layer.pdC 0 (Layer.pdC 0 A) x

/-- Part of the packet velocity along `∇^⊥ X` multiplying `sin`, from the real part of the
amplitude. -/
@[expose] def vParSRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re)) • perpGrad X x

/-- Part of the packet velocity along `∇^⊥ X` multiplying `cos`, from the imaginary part of the
amplitude. -/
@[expose] def vParCRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im)) • perpGrad X x

/-- Part of the packet velocity from the gradient of the imaginary amplitude, multiplying `sin`. -/
@[expose] def vPerpSRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  (rg.radN xc x)⁻¹ • perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x

/-- Part of the packet velocity from the gradient of the real amplitude, multiplying `cos`. -/
@[expose] def vPerpCRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  -((rg.radN xc x)⁻¹ • perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x)

/-- The `sin` coefficient of the packet velocity. -/
@[expose] def vSRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  vParSRing rg xc N l X g K x + vPerpSRing rg xc N l X g K x

/-- The `cos` coefficient of the packet velocity. -/
@[expose] def vCRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  vParCRing rg xc N l X g K x + vPerpCRing rg xc N l X g K x

/-- In the ring phase regime the gradient size of the phase lies between `1/3` and `2 γ` on the ball
of radius `2 ℓ'`. -/
theorem phaseRing_grad_band_X (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 3 ≤ gradSize X x ∧ gradSize X x ≤ 2 * γ := by
  intro x hx
  have hdev := h.hx.grad_dev x hx
  have hlo := h.hx.grad_lower
  have hup := h.hx.grad_upper
  have hCX := h.CX_pos
  have hℓle : ℓ' ≤ ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / CX) :=
    le_trans h.ℓ'_le (le_trans (min_le_right _ _) (min_le_right _ _))
  set c : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc_le : c ≤ 1 := by nlinarith
  have key : CX * ℓ' ≤ c - 1 / 3 := by
    rw [le_div_iff₀ hCX] at hℓle; linarith
  unfold gradSize at hlo hup ⊢
  have h1 := norm_sub_norm_le (fderiv ℝ X 0) (fderiv ℝ X x)
  have h2 := norm_sub_norm_le (fderiv ℝ X x) (fderiv ℝ X 0)
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- The `l`-th harmonic phase has gradient size between `l / 3` and `2 l γ` on the ball of radius
`2 ℓ'`. -/
private theorem phaseRing_grad_band (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') (l : ℕ) :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
      (l : ℝ) / 3 ≤ gradSize (Layer.phiL l X) x ∧ gradSize (Layer.phiL l X) x ≤ 2 * l * γ := by
  intro x hx
  obtain ⟨h13, h2γ⟩ := phaseRing_grad_band_X rg X M γ CX ℓ' h x hx
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXd : DifferentiableAt ℝ X x := by
    have hXG : X = Analysis.Poly.eval G := funext hG
    rw [hXG]; exact (Analysis.R10_propagator_aux1 G) x
  have hf : fderiv ℝ (Layer.phiL l X) x = (l : ℝ) • fderiv ℝ X x := by
    unfold Layer.phiL; exact fderiv_const_mul hXd (l : ℝ)
  have hgs : gradSize (Layer.phiL l X) x = (l : ℝ) * gradSize X x := by
    unfold gradSize; rw [hf, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg l)]
  rw [hgs]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  constructor
  · have := mul_le_mul_of_nonneg_left h13 hl0
    linarith
  · nlinarith

/-- The ring operator on a wave: `L (a e^{iNφ}) = e^{iNφ} (T a - N² |∇φ|² a)` with `T = TLop`. -/
theorem opLNC_mul_exp_phase_ring (rg : RingGeom) (xc : R2) (N : ℝ) (φ : R2 → ℝ) (a : R2 → ℂ)
    (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a) (x : R2) :
    opLNC rg xc (fun y ↦ a y * Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))) x =
      Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) *
        (TLop rg xc N φ a x - ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ) * a x) := by
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable h2) x
  have had : DifferentiableAt ℝ a x := (ha.differentiable h2) x
  have hlap := Layer.lapC_mul_exp_phase N φ a hφ ha x
  unfold Layer.lapC at hlap
  obtain ⟨hEd, hEp⟩ := Layer.pdC_exp_I_mul (ψ := φ) (x := x) 1 N hφd
  have hmul : Layer.pdC 1 (fun y ↦ a y * Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))) x =
      Layer.pdC 1 a x * Complex.exp (Complex.I * ((N * φ x : ℝ) : ℂ)) +
        a x * Layer.pdC 1 (fun y ↦ Complex.exp (Complex.I * ((N * φ y : ℝ) : ℂ))) x :=
    Layer.pdC_mul_apply 1 had hEd
  unfold opLNC TLop
  rw [hmul, hEp]
  push_cast at hlap hEp ⊢
  linear_combination hlap

/-- The node radius `r(xc + y) = (r₀ + xc 1) + y 1` is smooth and affine. -/
theorem contDiff_radN_affine (rg : RingGeom) (xc : R2) :
    ContDiff ℝ ∞ (rg.radN xc) ∧ ∀ y, rg.radN xc y = (rg.r₀ + xc 1) + y 1 := by
  have hf : rg.radN xc = fun y : R2 ↦ (rg.r₀ + xc 1) + y 1 := by cas
  refine ⟨?_, fun y ↦ by rw [hf]⟩
  rw [hf]; exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff

/-- For an admissible node, offsets within `R₀` are at distance at least `5 r₀ / 8` from the axis.
-/
theorem five_mul_r0_div_eight_le_radN (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (y : R2) (hy : y ∈ Metric.ball (0 : R2) rg.R₀) : 5 * rg.r₀ / 8 ≤ rg.radN xc y := by
  obtain ⟨-, hf⟩ := contDiff_radN_affine rg xc
  have hN' : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have hxc1 : |xc 1| ≤ rg.R₀ / 2 := by
    have := PiLp.norm_apply_le xc 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hN'
  have hx1 : |y 1| ≤ rg.R₀ := by
    have := PiLp.norm_apply_le y 1
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Real.norm_eq_abs] at this
    linarith
  have hR := rg.R₀_le
  have := abs_le.mp hxc1; have := abs_le.mp hx1; rw [hf]; linarith

/-- The harmonic phase is smooth and its gradient does not vanish on the ball of radius `2 ℓ'`. -/
private theorem lemma42ring_opL_psiK_den_aux (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') (l : ℕ) (hl : 1 ≤ l) :
    ContDiff ℝ ∞ (Layer.phiL l X) ∧
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), Layer.gradSq (Layer.phiL l X) y ≠ 0 := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hXs : ContDiff ℝ ∞ X := by
    rw [hXG, hrepr]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  refine ⟨contDiff_const.mul hXs, fun y hy ↦ ?_⟩
  have hband := (phaseRing_grad_band rg X M γ CX ℓ' h l y hy).1
  have hl3 : (0 : ℝ) < (l : ℝ) / 3 := by positivity
  have hne : fderiv ℝ (Layer.phiL l X) y ≠ 0 := by
    intro h0; unfold gradSize at hband; rw [h0, norm_zero] at hband; linarith
  intro h0
  unfold Layer.gradSq at h0
  have h00 : pd 0 (Layer.phiL l X) y = 0 := by nlinarith
  have h11 : pd 1 (Layer.phiL l X) y = 0 := by nlinarith
  exact hne (Layer.clm_eq_zero_of_apply_e _ h00 h11)

/-- The denominator `N² |∇φ_l|²` of the recursion is smooth and nonzero on the ball of radius
`2 ℓ'`. -/
private theorem lemma42ring_aRing_smooth_den_aux (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) :
    ContDiff ℝ ∞ (Layer.phiL l X) ∧
    ContDiff ℝ ∞ (fun y ↦ (((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ)) : ℂ)) ∧
    ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      (((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ)) : ℂ) ≠ 0 := by
  obtain ⟨hφ, hgs0⟩ := lemma42ring_opL_psiK_den_aux rg X M γ CX ℓ' h l hl
  have hgs : ContDiff ℝ ∞ (Layer.gradSq (Layer.phiL l X)) := by
    unfold Layer.gradSq
    exact ((contDiff_top_partialDeriv (i := 0) hφ).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hφ).pow 2)
  refine ⟨hφ, Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hgs), fun y hy ↦ ?_⟩
  rw [Complex.ofReal_ne_zero]
  have hN0 : N ≠ 0 := by linarith
  exact mul_ne_zero (pow_ne_zero 2 hN0) (hgs0 y hy)

/-- `TLop` maps smooth amplitudes to functions smooth where `r ≠ 0` and vanishing off the support of
the amplitude. -/
private theorem lemma42ring_aRing_smooth_TL_aux (rg : RingGeom) (xc : R2) (N : ℝ) {φl : R2 → ℝ}
    (hφ : ContDiff ℝ ∞ φl) {a : R2 → ℂ} (ha : ContDiff ℝ ∞ a) {U : Set R2}
    (hU : ∀ y ∈ U, rg.radN xc y ≠ 0) :
    ContDiffOn ℝ ∞ (TLop rg xc N φl a) U ∧ ∀ x, x ∉ tsupport a → TLop rg xc N φl a x = 0 := by
  obtain ⟨hT, hT0⟩ := Layer.contDiff_parT N hφ ha
  obtain ⟨hrad, -⟩ := contDiff_radN_affine rg xc
  have h1 := Layer.contDiff_pdC_tsupport_subset ha 1
  have hp1 : ContDiff ℝ ∞ (fun y ↦ ((pd 1 φl y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_top_partialDeriv (i := 1) hφ)
  have hinv : ContDiffOn ℝ ∞ (fun y ↦ (((rg.radN xc y)⁻¹ : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hrad.contDiffOn.inv hU)
  constructor
  · unfold TLop
    exact hT.contDiffOn.sub (hinv.mul ((h1.1.add ((contDiff_const.mul hp1).mul ha)).contDiffOn))
  · intro x hx
    unfold TLop
    rw [hT0 x hx, Layer.pdC_eq_zero_of_notMem_tsupport hx 1, image_eq_zero_of_notMem_tsupport hx]
    ring

/-- Every amplitude term `a_k` is smooth with support in the support of the envelope, the induction
behind `contDiff_aRing_re_im`. -/
theorem contDiff_aRing_tsupport_subset (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k : ℕ, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) ∧
      tsupport (aRing rg xc N (Layer.phiL l X) g k) ⊆ tsupport g := by
  obtain ⟨hφ, hD, hDne⟩ := lemma42ring_aRing_smooth_den_aux rg X M γ CX ℓ' h N hN l hl
  obtain ⟨hrad, -⟩ := contDiff_radN_affine rg xc
  set U : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hUo : IsOpen U := Metric.isOpen_ball
  have hℓ := h.ℓ'_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have h1 := h.ℓ'_le
    have h2 : ell0Ring rg γ CX ≤ rg.R₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hgU : tsupport g ⊆ U := hsupp.trans (Metric.ball_subset_ball (by linarith))
  have hUne : ∀ y ∈ U, rg.radN xc y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le (by linarith [rg.r₀_pos] : (0 : ℝ) < 5 * rg.r₀ / 8)
      (five_mul_r0_div_eight_le_radN rg xc hxc y (Metric.ball_subset_ball hℓR hy))).ne'
  have hinv : ContDiffOn ℝ ∞ (fun y ↦
      ((((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ)) : ℂ))⁻¹) U :=
    hD.contDiffOn.inv hDne
  intro k
  induction k with
  | zero =>
      have hsup : tsupport (aRing rg xc N (Layer.phiL l X) g 0) ⊆ tsupport g := by
        apply closure_mono
        intro x hx
        rw [Function.mem_support] at hx ⊢
        contrapose hx
        change ((rg.radN xc x * g x : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) x : ℝ) : ℂ) = 0
        rw [hx]; simp
      refine ⟨Layer.contDiff_of_contDiffOn_tsupport_subset hUo ?_ (hsup.trans hgU), hsup⟩
      have hgc : ContDiff ℝ ∞ (fun y ↦ ((rg.radN xc y * g y : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hrad.mul hg)
      have := hgc.contDiffOn.mul hinv
      refine this.congr fun y _ ↦ ?_
      change ((rg.radN xc y * g y : ℝ) : ℂ) /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]
  | succ k ih =>
      obtain ⟨hk, hks⟩ := ih
      obtain ⟨hT, hT0⟩ := lemma42ring_aRing_smooth_TL_aux rg xc N hφ hk hUne
      have hsup : tsupport (aRing rg xc N (Layer.phiL l X) g (k + 1)) ⊆ tsupport g := by
        refine (closure_mono ?_).trans ((closure_minimal le_rfl (isClosed_tsupport _)).trans hks)
        intro x hx
        rw [Function.mem_support] at hx
        by_contra hx'
        apply hx
        change TLop rg xc N (Layer.phiL l X) (aRing rg xc N (Layer.phiL l X) g k) x /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) x : ℝ) : ℂ) = 0
        rw [hT0 x hx', zero_div]
      refine ⟨Layer.contDiff_of_contDiffOn_tsupport_subset hUo ?_ (hsup.trans hgU), hsup⟩
      have := hT.mul hinv
      refine this.congr fun y _ ↦ ?_
      change TLop rg xc N (Layer.phiL l X) (aRing rg xc N (Layer.phiL l X) g k) y /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]

/-- The real and imaginary parts of every amplitude term `a_k` are smooth and supported in the
support of the envelope. -/
theorem contDiff_aRing_re_im (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (k : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) ∧
      ContDiff ℝ ∞ (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) ∧
      tsupport (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) ⊆ tsupport g ∧
      tsupport (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) ⊆ tsupport g := by
  obtain ⟨hk, hks⟩ :=
    contDiff_aRing_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
  obtain ⟨h1, h2, h3, h4⟩ := Layer.contDiff_re_im_tsupport_subset _ hk
  exact ⟨h1, h2, h3.trans hks, h4.trans hks⟩

/-- The ring operator commutes with taking real parts. -/
private theorem lemma42ring_opL_psiK_reop_aux (rg : RingGeom) (xc : R2) {f : R2 → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (x : R2) : opLN rg xc (fun y ↦ (f y).re) x = (opLNC rg xc f x).re := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : Differentiable ℝ f := hf.differentiable hinf
  have hd0 : Differentiable ℝ (Layer.pdC 0 f) := (Layer.contDiff_pdC hf 0).differentiable hinf
  have hd1 : Differentiable ℝ (Layer.pdC 1 f) := (Layer.contDiff_pdC hf 1).differentiable hinf
  unfold opLN opLNC
  rw [Layer.pd_re_eq_re_pdC hd 0, Layer.pd_re_eq_re_pdC hd 1,
    Layer.pd_re_eq_re_pdC hd0 0, Layer.pd_re_eq_re_pdC hd1 1]
  simp

/-- `TLop` is additive on smooth amplitudes. -/
private theorem lemma42ring_opL_psiK_TLadd_aux (rg : RingGeom) (xc : R2) (N : ℝ)
    (φ : R2 → ℝ) {a b : R2 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : R2) :
    TLop rg xc N φ (fun y ↦ a y + b y) x = TLop rg xc N φ a x + TLop rg xc N φ b x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  unfold TLop
  rw [Layer.parT_add N φ ha hb x,
    Layer.pdC_add (ha.differentiable hinf) (hb.differentiable hinf) 1]
  ring

/-- `TLop` of a finite sum is the sum of the `TLop`. -/
private theorem lemma42ring_opL_psiK_TLsum_aux (rg : RingGeom) (xc : R2) (N : ℝ) (φ : R2 → ℝ)
    (a : ℕ → R2 → ℂ)
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (x : R2) : ∀ K : ℕ,
    TLop rg xc N φ (fun y ↦ ∑ k ∈ Finset.range (K + 1), a k y) x =
      ∑ k ∈ Finset.range (K + 1), TLop rg xc N φ (a k) x
  | 0 => by norm_num
  | K + 1 => by
      have h : (fun y ↦ ∑ k ∈ Finset.range (K + 1 + 1), a k y) =
          fun y ↦ (∑ k ∈ Finset.range (K + 1), a k y) + a (K + 1) y := by
        funext y; rw [Finset.sum_range_succ]
      have hs : ContDiff ℝ ∞ (fun y ↦ ∑ k ∈ Finset.range (K + 1), a k y) :=
        ContDiff.sum fun k _ ↦ ha k
      rw [h, lemma42ring_opL_psiK_TLadd_aux rg xc N φ hs (ha (K + 1)) x,
        lemma42ring_opL_psiK_TLsum_aux rg xc N φ a ha x K]
      exact (Finset.sum_range_succ (fun k ↦ TLop rg xc N φ (a k) x) (K + 1)).symm

/-- Lemma 4.2 on the ring: the truncated stream function solves `-L Ψ_K = r · packet - r_K`, the
ring form of `Δψ = ω` up to the explicit remainder `rKRing`. -/
theorem neg_opLN_PsiK_ring_eq (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ) :
    ∀ x, -opLN rg xc (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) x =
      rg.radN xc x * Layer.packet N l X ϑ g x - rKRing rg xc N (Layer.phiL l X) ϑ g K x := by
  have hN0 : N ≠ 0 := by linarith
  obtain ⟨hφ, hgs⟩ := lemma42ring_opL_psiK_den_aux rg X M γ CX ℓ' h l hl
  set φl := Layer.phiL l X
  have hA : ∀ k, ContDiff ℝ ∞ (aRing rg xc N φl g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hA0 : ∀ k x, x ∉ tsupport g → aRing rg xc N φl g k x = 0 := fun k x hx ↦ by
    obtain ⟨-, -, h3, h4⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g k x).re)
        fun h' ↦ hx (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g k x).im)
        fun h' ↦ hx (h4 h')
  have hAK : ContDiff ℝ ∞ (ARing rg xc N φl g K) := by
    unfold ARing; exact ContDiff.sum fun k _ ↦ hA k
  set φ' : R2 → ℝ := fun y ↦ φl y + ϑ / N with hφ'
  have hφ'eq : ∀ y, N * φ' y = N * φl y + ϑ := by
    intro y; simp only [hφ']; field_simp
  have hφ's : ContDiff ℝ ∞ φ' := hφ.add contDiff_const
  have hpd : ∀ i, pd i φ' = pd i φl := fun i ↦ by
    funext y; unfold pd; simp only [hφ']; rw [fderiv_add_const]
  have hlap : ∀ y, Layer.lap φ' y = Layer.lap φl y := fun y ↦ by unfold Layer.lap; rw [hpd 0, hpd 1]
  have hgsq : ∀ y, Layer.gradSq φ' y = Layer.gradSq φl y := fun y ↦ by
    unfold Layer.gradSq; rw [hpd 0, hpd 1]
  have hparT : ∀ (a : R2 → ℂ) y, Layer.parT N φ' a y = Layer.parT N φl a y := fun a y ↦ by
    unfold Layer.parT; rw [hpd 0, hpd 1, hlap]
  have hTL : ∀ (a : R2 → ℂ) y, TLop rg xc N φ' a y = TLop rg xc N φl a y := fun a y ↦ by
    unfold TLop; rw [hparT, hpd 1]
  have hψ : PsiK_ring rg xc N φl ϑ g K = fun y ↦
      (ARing rg xc N φl g K y * Complex.exp (Complex.I * ((N * φ' y : ℝ) : ℂ))).re := by
    funext y; rw [hφ'eq y]; rfl
  intro x
  set U : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hgU : tsupport g ⊆ U := hsupp.trans (Metric.ball_subset_ball (by linarith [h.ℓ'_pos]))
  by_cases hxU : x ∈ U
  · have hF : ContDiff ℝ ∞ (fun y ↦
        ARing rg xc N φl g K y * Complex.exp (Complex.I * ((N * φ' y : ℝ) : ℂ))) :=
      hAK.mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ's))).cexp)
    rw [hψ, lemma42ring_opL_psiK_reop_aux rg xc hF x,
      opLNC_mul_exp_phase_ring rg xc N φ' (ARing rg xc N φl g K) (hφ's.of_le (by norm_cast))
        (hAK.of_le (by norm_cast)) x, hTL, hgsq]
    have hsum : TLop rg xc N φl (ARing rg xc N φl g K) x =
        ∑ k ∈ Finset.range (K + 1), TLop rg xc N φl (aRing rg xc N φl g k) x :=
      lemma42ring_opL_psiK_TLsum_aux rg xc N φl (aRing rg xc N φl g) hA x K
    set D : ℝ := N ^ 2 * Layer.gradSq φl x with hD
    have hDne : (D : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, hD]
      exact mul_ne_zero (pow_ne_zero 2 hN0) (hgs x hxU)
    have hrec : ∀ k, TLop rg xc N φl (aRing rg xc N φl g k) x =
        (D : ℂ) * aRing rg xc N φl g (k + 1) x :=
      fun k ↦ by
      have : aRing rg xc N φl g (k + 1) x =
          TLop rg xc N φl (aRing rg xc N φl g k) x / (D : ℂ) := rfl
      rw [this]; field_simp
    have ha0 : (D : ℂ) * aRing rg xc N φl g 0 x = ((rg.radN xc x * g x : ℝ) : ℂ) := by
      have : aRing rg xc N φl g 0 x = ((rg.radN xc x * g x : ℝ) : ℂ) / (D : ℂ) := rfl
      rw [this]; field_simp
    have htel : ∑ k ∈ Finset.range (K + 1), TLop rg xc N φl (aRing rg xc N φl g k) x =
        (D : ℂ) * ARing rg xc N φl g K x - ((rg.radN xc x * g x : ℝ) : ℂ) +
          (D : ℂ) * aRing rg xc N φl g (K + 1) x := by
      simp only [hrec, ← Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range (K + 1), aRing rg xc N φl g (k + 1) x =
          ARing rg xc N φl g K x + aRing rg xc N φl g (K + 1) x - aRing rg xc N φl g 0 x := by
        unfold ARing
        have := Finset.sum_range_succ' (fun k ↦ aRing rg xc N φl g k x) (K + 1)
        rw [Finset.sum_range_succ] at this
        linear_combination (-1 : ℂ) * this
      rw [h1]
      linear_combination (-1 : ℂ) * ha0
    rw [hsum, htel]
    have hE : Complex.exp (Complex.I * ((N * φ' x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) := by rw [hφ'eq x]
    rw [hE]
    have hpk : rg.radN xc x * Layer.packet N l X ϑ g x =
        (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) *
          ((rg.radN xc x * g x : ℝ) : ℂ)).re := by
      rw [mul_comm Complex.I _, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      change rg.radN xc x * (g x * Real.cos (N * φl x + ϑ)) =
          Real.cos (N * φl x + ϑ) * (rg.radN xc x * g x)
      ring
    have hrK : rKRing rg xc N φl ϑ g K x =
        (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) * (D : ℂ) *
          aRing rg xc N φl g (K + 1) x).re := rfl
    rw [hpk, hrK, ← Complex.sub_re, ← Complex.neg_re]
    congr 1
    ring
  · have hxg : x ∉ tsupport g := fun h' ↦ hxU (hgU h')
    have hV : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
    have hψ0 : ∀ y ∈ (tsupport g)ᶜ, PsiK_ring rg xc N φl ϑ g K y = 0 := by
      intro y hy
      have : ARing rg xc N φl g K y = 0 := by
        unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ hA0 k y hy
      change (ARing rg xc N φl g K y * _).re = 0
      rw [this]; simp
    have h1 : ∀ i, ∀ y ∈ (tsupport g)ᶜ, pd i (PsiK_ring rg xc N φl ϑ g K) y = 0 := fun i ↦
      Layer.pd_eq_zero_of_eqOn_zero hV hψ0 i
    have h2 : ∀ i j, ∀ y ∈ (tsupport g)ᶜ, pd i (pd j (PsiK_ring rg xc N φl ϑ g K)) y = 0 :=
      fun i j ↦
      Layer.pd_eq_zero_of_eqOn_zero hV (h1 j) i
    have hlhs : opLN rg xc (PsiK_ring rg xc N φl ϑ g K) x = 0 := by
      unfold opLN; rw [h2 1 1 x hxg, h1 1 x hxg, h2 0 0 x hxg]; ring
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxg
    rw [hlhs]
    unfold Layer.packet rKRing
    rw [hg0, hA0 (K + 1) x hxg]
    simp

/-- Offsets within `R₀ / 2` of an admissible node are at positive distance from the axis. -/
theorem radN_pos_of_norm_le_half (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) (z : R2)
    (hz : ‖z‖ ≤ rg.R₀ / 2) : 0 < rg.radN xc z := by
  have h1 : |(xc + z) 1| ≤ ‖xc + z‖ := abs_apply_le_norm (xc + z) 1
  have h2 : ‖xc + z‖ ≤ ‖xc‖ + ‖z‖ := norm_add_le xc z
  have h3 := rg.R₀_le
  have h4 := rg.r₀_pos
  have h5 := neg_abs_le ((xc + z) 1)
  unfold RingGeom.NodeOK at hxc
  change 0 < rg.r₀ + (xc + z) 1
  linarith

/-- The node radius at offset `y - xc` is the radius `r₀ + y 1` of `y`. -/
private theorem lemma42ring_identity_radsub_aux (rg : RingGeom) (xc y : R2) :
    rg.radN xc (y - xc) = Ring3D.rr rg.r₀ y := by
  change Ring3D.rr rg.r₀ (xc + (y - xc)) = _
  rw [add_sub_cancel]

/-- Partial derivatives commute with translation by `xc`. -/
theorem pd_comp_sub_const (f : R2 → ℝ) (xc : R2) (i : Fin 2) :
    pd i (fun z ↦ f (z - xc)) = fun z ↦ pd i f (z - xc) := PDE.partialDeriv_comp_sub i f xc

/-- On the half-plane `r > 0`, the velocity law applied to the packet, recentred at the node,
differs from the explicit velocity `vKRing` by the velocity law applied to the remainder `r_K / r`.
-/
theorem KN_packet_sub_vK_ring (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ) :
    ∀ x ∈ halfPlaneN rg xc,
      KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x =
        KN Kop xc (fun y ↦ rKRing rg xc N (Layer.phiL l X) ϑ g K y / rg.radN xc y) x := by
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hφ, -⟩ := lemma42ring_opL_psiK_den_aux rg X M γ CX ℓ' h l hl
  set φl := Layer.phiL l X
  set ψ := PsiK_ring rg xc N φl ϑ g K
  set ρ := rKRing rg xc N φl ϑ g K
  have hA : ∀ k, ContDiff ℝ ∞ (aRing rg xc N φl g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hA0 : ∀ k z, z ∉ tsupport g → aRing rg xc N φl g k z = 0 := fun k z hz ↦ by
    obtain ⟨-, -, h3, h4⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g k x).re)
        fun h' ↦ hz (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g k x).im)
        fun h' ↦ hz (h4 h')
  have hAK : ContDiff ℝ ∞ (ARing rg xc N φl g K) := by
    unfold ARing; exact ContDiff.sum fun k _ ↦ hA k
  have hE : ContDiff ℝ ∞ (fun y ↦ Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hφ).add contDiff_const))).cexp
  have hψs : ContDiff ℝ ∞ ψ := by
    have : ψ = fun y ↦
        (ARing rg xc N φl g K y * Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))).re := rfl
    rw [this,
        show (fun y ↦
          (ARing rg xc N φl g K y * Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ))).re) =
      Complex.reCLM ∘ (fun y ↦ ARing rg xc N φl g K y *
        Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ)))
      from rfl]
    exact Complex.reCLM.contDiff.comp (hAK.mul hE)
  have hgsq : ContDiff ℝ ∞ (fun y ↦ ((N ^ 2 * Layer.gradSq φl y : ℝ) : ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    change ContDiff ℝ ∞ (fun y ↦ pd 0 φl y ^ 2 + pd 1 φl y ^ 2)
    exact ((contDiff_top_partialDeriv (i := 0) hφ).pow 2).add
        ((contDiff_top_partialDeriv (i := 1) hφ).pow 2)
  have hρs : ContDiff ℝ ∞ ρ := by
    have : ρ = Complex.reCLM ∘ (fun y ↦ Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ)) *
        ((N ^ 2 * Layer.gradSq φl y : ℝ) : ℂ) * aRing rg xc N φl g (K + 1) y) := rfl
    rw [this]; exact Complex.reCLM.contDiff.comp ((hE.mul hgsq).mul (hA (K + 1)))
  have hωs : ContDiff ℝ ∞ (Layer.packet N l X ϑ g) := by
    change ContDiff ℝ ∞ (fun y ↦ g y * Real.cos (N * φl y + ϑ))
    exact hg.mul ((contDiff_const.mul hφ).add contDiff_const).cos
  have hz0t : ∀ z, z ∉ tsupport g → g z = 0 ∧ ψ z = 0 ∧ ρ z = 0 := fun z hz' ↦ by
    refine ⟨image_eq_zero_of_notMem_tsupport hz', ?_, ?_⟩
    · have : ARing rg xc N φl g K z = 0 := by
        unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ hA0 k z hz'
      change (ARing rg xc N φl g K z * _).re = 0
      rw [this]; simp
    · change (_ * aRing rg xc N φl g (K + 1) z).re = 0
      rw [hA0 (K + 1) z hz']; simp
  have hz0 : ∀ z, z ∉ Metric.ball (0 : R2) ℓ' → g z = 0 ∧ ψ z = 0 ∧ ρ z = 0 := fun z hz ↦
    hz0t z fun h' ↦ hz (hsupp h')
  have hpos : ∀ z, z ∈ Metric.ball (0 : R2) ℓ' → 0 < rg.radN xc z := fun z hz ↦
    radN_pos_of_norm_le_half rg xc hxc z
      (by rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  have hrad : ContDiff ℝ ∞ (rg.radN xc) := by
    change ContDiff ℝ ∞ (fun z : R2 ↦ rg.r₀ + (xc + z) 1)
    exact contDiff_const.add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
        (contDiff_const.add contDiff_id))
  have hQs : ContDiff ℝ ∞ (fun z ↦ ρ z / rg.radN xc z) := by
    refine Layer.contDiff_of_contDiffOn_tsupport_subset (U := halfPlaneN rg xc) ?_ ?_ ?_
    · change IsOpen {z : R2 | (0 : ℝ) < rg.radN xc z}
      exact isOpen_lt continuous_const hrad.continuous
    · exact hρs.contDiffOn.div hrad.contDiffOn fun z hz ↦ ne_of_gt hz
    · refine (Layer.tsupport_subset_of_eq_zero_off (isClosed_tsupport g) fun z hz ↦ ?_).trans
        (hsupp.trans fun z hz ↦ hpos z hz)
      rw [(hz0t z hz).2.2, zero_div]
  have hsh : ContDiff ℝ ∞ (fun y : R2 ↦ y - xc) := contDiff_id.sub contDiff_const
  have hball : ∀ y, y ∉ Metric.closedBall xc (rg.R₀ / 2) → y - xc ∉ Metric.ball (0 : R2) ℓ' :=
    fun y hy hy' ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right] at hy'
    exact hy (by linarith)
  have hcb : Metric.closedBall xc (rg.R₀ / 2) ⊆ Ring3D.halfPlane rg.r₀ := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have := radN_pos_of_norm_le_half rg xc hxc (y - xc) hy
    rw [lemma42ring_identity_radsub_aux] at this
    unfold Ring3D.rr at this
    change -rg.r₀ < y 1
    linarith
  have hadm : ∀ f : R2 → ℝ, ContDiff ℝ ∞ f → (∀ y, y ∉ Metric.closedBall xc (rg.R₀ / 2) → f y = 0) →
      Ring3D.AdmSrc rg.r₀ f := fun f hf hf0 ↦ by
    have hts : tsupport f ⊆ Metric.closedBall xc (rg.R₀ / 2) :=
      Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall hf0
    exact ⟨hf, IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport f) hts,
      hts.trans hcb⟩
  have hΨadm : Ring3D.AdmSrc rg.r₀ (fun z ↦ ψ (z - xc)) :=
    hadm _ (hψs.comp hsh) fun y hy ↦ (hz0 _ (hball y hy)).2.1
  have hPadm : Ring3D.AdmSrc rg.r₀ (fun z ↦ Layer.packet N l X ϑ g (z - xc)) :=
    hadm _ (hωs.comp hsh) fun y hy ↦ by
      change g (y - xc) * _ = 0
      rw [(hz0 _ (hball y hy)).1, zero_mul]
  have hQadm : Ring3D.AdmSrc rg.r₀ (fun z ↦ ρ (z - xc) / rg.radN xc (z - xc)) :=
    hadm _ (hQs.comp hsh) fun y hy ↦ by grind
  have hpdΨ : ∀ i, pd i (fun z ↦ ψ (z - xc)) = fun z ↦ pd i ψ (z - xc) := fun i ↦
    pd_comp_sub_const ψ xc i
  have hLop : ∀ y, Ring3D.Lop rg.r₀ (fun z ↦ ψ (z - xc)) y = opLN rg xc ψ (y - xc) := fun y ↦ by
    unfold Ring3D.Lop opLN
    simp only [hpdΨ 0, hpdΨ 1, pd_comp_sub_const (pd 0 ψ) xc 0,
      pd_comp_sub_const (pd 1 ψ) xc 1, lemma42ring_identity_radsub_aux]
  have key : ∀ y, -((Ring3D.rr rg.r₀ y)⁻¹ * Ring3D.Lop rg.r₀ (fun z ↦ ψ (z - xc)) y) =
      Layer.packet N l X ϑ g (y - xc) - ρ (y - xc) / rg.radN xc (y - xc) := fun y ↦ by
    have hR := lemma42ring_identity_radsub_aux rg xc y
    have hL : -opLN rg xc ψ (y - xc) =
        rg.radN xc (y - xc) * Layer.packet N l X ϑ g (y - xc) - ρ (y - xc) :=
      neg_opLN_PsiK_ring_eq rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ (y - xc)
    rw [hLop y, neg_mul_eq_mul_neg, hL, hR]
    by_cases hr : Ring3D.rr rg.r₀ y = 0
    · have hy : y - xc ∉ Metric.ball (0 : R2) ℓ' := fun h' ↦ by grind
      have hω : Layer.packet N l X ϑ g (y - xc) = 0 := by
        change g (y - xc) * _ = 0; rw [(hz0 _ hy).1, zero_mul]
      rw [hr, (hz0 _ hy).2.2, hω]; simp
    · rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]; ring
  have hsrc : (fun y ↦ -((Ring3D.rr rg.r₀ y)⁻¹ * Ring3D.Lop rg.r₀ (fun z ↦ ψ (z - xc)) y)) =
      (1 : ℝ) • (fun z ↦ Layer.packet N l X ϑ g (z - xc)) +
        (-1 : ℝ) • (fun z ↦ ρ (z - xc) / rg.radN xc (z - xc)) := by
    funext y; rw [key y]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro x hx
  have hx' : xc + x ∈ Ring3D.halfPlane rg.r₀ := by
    have : 0 < rg.r₀ + (xc + x) 1 := hx
    change -rg.r₀ < (xc + x) 1
    linarith
  have hvel : Ring3D.streamVel rg.r₀ (fun z ↦ ψ (z - xc)) (xc + x) =
      vKRing rg xc N φl ϑ g K x := by
    have hpg : perpGrad (fun z ↦ ψ (z - xc)) (xc + x) = perpGrad ψ x := by
      unfold perpGrad; simp only [hpdΨ 0, hpdΨ 1, add_sub_cancel_left]
    change -((rg.radN xc x)⁻¹) • perpGrad (fun z ↦ ψ (z - xc)) (xc + x) =
        -((rg.radN xc x)⁻¹ • perpGrad ψ x)
    rw [hpg, neg_smul]
  have hrep := hK.rep (fun z ↦ ψ (z - xc)) hΨadm (xc + x) hx'
  rw [hsrc, hK.linear _ _ 1 (-1) hPadm hQadm, hvel] at hrep
  simp only [Pi.add_apply, Pi.neg_apply, one_smul, neg_smul] at hrep
  change Kop (fun z ↦ Layer.packet N l X ϑ g (z - xc)) (xc + x) - vKRing rg xc N φl ϑ g K x =
    Kop (fun z ↦ ρ (z - xc) / rg.radN xc (z - xc)) (xc + x)
  rw [← hrep]; abel

/-- In the ring phase regime the phase is smooth with all derivatives of order at least 1 at most
`2 γ + CX` on the ball of radius `2 ℓ'`. -/
theorem abs_iteratedPartialDeriv_phase_le_ring (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') :
    ContDiff ℝ (⊤ : ℕ∞) X ∧ ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  obtain ⟨hsm, hvan⟩ := Layer.poly_eval_high_deriv_eq_zero G
  rw [← hXG] at hsm hvan
  refine ⟨hsm, fun v hv y hy ↦ ?_⟩
  have hCX := h.CX_pos
  have hγ := h.one_le_γ
  rcases lt_or_ge M v.length with hM | hM
  · rw [hvan v hM]; simp only [abs_zero]; linarith
  rcases eq_or_lt_of_le hv with h1 | h2
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp h1.symm
    have hb := (phaseRing_grad_band_X rg X M γ CX ℓ' h y hy).2
    unfold gradSize at hb
    have hle : |iteratedPartialDeriv [i] X y| ≤ ‖fderiv ℝ X y‖ := by
      change |fderiv ℝ X y (EuclideanSpace.single i (1 : ℝ))| ≤ _
      have h1 := (fderiv ℝ X y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
      exact h1
    linarith
  · have hn := h.hx.nonlin v.length (by omega)
    have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
    have hpow : ℓ' ^ (max (2 - v.length) 0) ≤ 1 := pow_le_one₀ h.ℓ'_pos.le hℓ1
    have hr : 0 ≤ CX * ℓ' ^ (max (2 - v.length) 0) := by
      have := h.ℓ'_pos; positivity
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hn v le_rfl y hy
    obtain ⟨hTsm, hTvan⟩ := Layer.taylorTrunc_one_high_deriv_eq_zero X
    have hfun : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) =
        fun x ↦ X x + (-1 : ℝ) * Analysis.taylorTrunc 1 X x := by grind
    have hXn : ContDiff ℝ v.length X := hsm.of_le (by exact_mod_cast le_top)
    have hTn : ContDiff ℝ v.length (fun x ↦ (-1 : ℝ) * Analysis.taylorTrunc 1 X x) :=
      (contDiff_const.mul hTsm).of_le (by exact_mod_cast le_top)
    rw [hfun, Analysis.iterPartial_add hXn hTn v le_rfl] at hpt
    simp only [Analysis.iterPartial_const_mul, hTvan v (by omega), mul_zero, add_zero] at hpt
    have : CX * ℓ' ^ (max (2 - v.length) 0) ≤ CX := by nlinarith
    linarith

/-- In the ring phase regime `|∇X|² ≥ 1/9` on the ball of radius `2 ℓ'`. -/
theorem one_ninth_le_gradSq_ring (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') :
    ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq X y := by
  intro y hy
  have hb := (phaseRing_grad_band_X rg X M γ CX ℓ' h y hy).1
  unfold gradSize at hb
  set L := fderiv ℝ X y
  have hgs : Layer.gradSq X y = L (e 0) ^ 2 + L (e 1) ^ 2 := rfl
  have hgs0 : 0 ≤ Layer.gradSq X y := by rw [hgs]; positivity
  have hop : ‖L‖ ≤ Real.sqrt (Layer.gradSq X y) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
    rw [Layer.linearForm_apply_eq_coord L v, Real.norm_eq_abs, hgs]
    have hv : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hv, ← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (v 0 * L (e 1) - v 1 * L (e 0))]
  nlinarith [Real.sq_sqrt hgs0, Real.sqrt_nonneg (Layer.gradSq X y)]

/-- A smooth function equal to `1 / |∇X|²` on the ball of radius `3 ℓ' / 2` whose derivatives up to
order `imax` are at most `Qt (γ + CX) ^ et`. -/
theorem exists_smooth_inv_gradSq_ring (rg : RingGeom) (imax : ℕ) : ∃ Qt : ℝ, 0 ≤ Qt ∧ ∃ et : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
      (∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹) ∧
      (∀ w : List (Fin 2), w.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et) := by
  obtain ⟨Qt, hQt, et, h⟩ := Layer.exists_smooth_inv_gradSq_of_bounds imax
  refine ⟨Qt, hQt, et, fun X M γ CX ℓ' hX ↦ ?_⟩
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' hX
  exact h X γ CX ℓ' hX.ℓ'_pos hX.one_le_γ hX.CX_pos hXs hXb
      (one_ninth_le_gradSq_ring rg X M γ CX ℓ' hX)

/-- The affine function `c + x 1` is smooth with partial derivatives the indicator of slot 1 and all
higher derivatives at most 1. -/
private theorem lemma42ring_size_ak_aff_aux (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ c + x 1) ∧
    (∀ i : Fin 2, ∂[i] (fun x : R2 ↦ c + x 1) = fun _ ↦ if (1 : Fin 2) = i then 1 else 0) ∧
    ∀ w : List (Fin 2), 1 ≤ w.length →
    ∀ y : R2, |iteratedPartialDeriv w (fun x : R2 ↦ c + x 1) y| ≤ 1 := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ c + x 1) :=
    contDiff_const.add (Analysis.contDiff_coord 1)
  have hpd : ∀ i : Fin 2, ∂[i] (fun x : R2 ↦ c + x 1) =
      fun _ ↦ if (1 : Fin 2) = i then 1 else 0 := by
    intro i
    rw [Analysis.partialDeriv_add (differentiable_const c) (Analysis.differentiable_coord 1),
      Analysis.partialDeriv_const, Analysis.partialDeriv_coord]
    funext x; simp
  refine ⟨hsm, hpd, fun w hw y ↦ ?_⟩
  obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
    rcases List.eq_nil_or_concat w with h0 | ⟨u, i, h0⟩
    · subst h0; simp at hw
    · exact ⟨u, i, by rw [h0, List.concat_eq_append]⟩
  rw [Analysis.iterPartial_append]
  change |iteratedPartialDeriv u (∂[i] (fun x : R2 ↦ c + x 1)) y| ≤ 1
  rw [hpd i]
  rcases List.eq_nil_or_concat u with h0 | ⟨u', j, h0⟩
  · subst h0
    change |(if (1 : Fin 2) = i then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [h0, List.concat_eq_append, Analysis.iterPartial_append]
    change |iteratedPartialDeriv u'
        (PDE.partialDeriv j (fun _ : R2 ↦ if (1 : Fin 2) = i then (1 : ℝ) else 0)) y| ≤ 1
    rw [Analysis.partialDeriv_const, Analysis.iterPartial_zero]
    simp

/-- For an admissible node and `ℓ' ≤ R₀ / 2`, a smooth function equal to `1 / r` on the ball of
radius `2 ℓ'` with derivatives up to order `n` at most a constant `R ≥ 1`. -/
theorem exists_radN_inv_bounds (rg : RingGeom) (n : ℕ) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ (xc : R2), rg.NodeOK xc → ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
    ContDiff ℝ (⊤ : ℕ∞) (rg.radN xc) ∧
    (∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (rg.radN xc) y| ≤ R) ∧
    ∃ ri : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ri ∧
      (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), ri y = (rg.radN xc y)⁻¹) ∧
      (∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w ri y| ≤ R) := by
  obtain ⟨Qr, hQr0, er, hQr⟩ := Layer.exists_abs_iteratedPartialDeriv_recip_le n
  have hr0 := rg.r₀_pos
  have hR0 := rg.R₀_pos
  have hR0le := rg.R₀_le
  set B : ℝ := 1 + 2 * rg.r₀⁻¹
  have hB1 : 1 ≤ B := by have : 0 ≤ rg.r₀⁻¹ := inv_nonneg.mpr hr0.le; linarith
  refine ⟨Qr * B ^ er + 2 * rg.r₀ + 1, by have : 0 ≤ Qr * B ^ er := (by positivity); linarith,
    fun xc hxc ℓ' hℓ hℓR ↦ ?_⟩
  set c : ℝ := rg.r₀ + xc 1 with hc
  have hrad : rg.radN xc = fun x : R2 ↦ c + x 1 := by
    funext x; unfold RingGeom.radN RingGeom.rad Ring3D.rr; rw [hc, PiLp.add_apply]; ring
  obtain ⟨hsm, _, hone⟩ := lemma42ring_size_ak_aff_aux c
  have hxc1 : |xc 1| ≤ rg.R₀ / 2 := (abs_apply_le_norm xc 1).trans hxc
  have hcoord : ∀ (ρ : ℝ) (y : R2), y ∈ Metric.ball (0 : R2) ρ → |y 1| < ρ := fun ρ y hy ↦
    lt_of_le_of_lt (abs_apply_le_norm y 1) (by rwa [Metric.mem_ball, dist_zero_right] at hy)
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hrS : ∀ y ∈ S, rg.r₀ / 2 ≤ rg.radN xc y ∧ rg.radN xc y ≤ 2 * rg.r₀ := by grind
  have hradb : ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv w (rg.radN xc) y| ≤ Qr * B ^ er + 2 * rg.r₀ + 1 := by
    intro w hw y hy
    have hQ : 0 ≤ Qr * B ^ er := by positivity
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · have : w = [] := List.eq_nil_of_length_eq_zero h0
      subst this
      change |rg.radN xc y| ≤ _
      obtain ⟨h1, h2⟩ := hrS y hy
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [hrad]
      exact (hone w hpos y).trans (by linarith)
  refine ⟨hrad ▸ hsm, hradb, ?_⟩
  let χ : ContDiffBump (0 : R2) := ⟨2 * ℓ', 3 * ℓ', by positivity, by linarith⟩
  set U : Set R2 := Metric.ball (0 : R2) (4 * ℓ')
  have hrU : ∀ y ∈ U, 0 < rg.radN xc y := by grind
  set ri : R2 → ℝ := fun y ↦ χ y * (rg.radN xc y)⁻¹
  have hris : ContDiff ℝ (⊤ : ℕ∞) ri := by
    refine Layer.contDiff_of_contDiffOn_tsupport_subset (U := U) Metric.isOpen_ball ?_ ?_
    · exact χ.contDiff.contDiffOn.mul ((hrad ▸ hsm).contDiffOn.inv fun y hy ↦ (hrU y hy).ne')
    · refine (tsupport_mul_subset_left (f := fun y ↦ χ y) (g := fun y ↦ (rg.radN xc y)⁻¹)).trans ?_
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change 3 * ℓ' < 4 * ℓ'; linarith)
  have hriS : ∀ y ∈ S, ri y = (rg.radN xc y)⁻¹ := by
    intro y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    change χ y * (rg.radN xc y)⁻¹ = _
    rw [h1, one_mul]
  refine ⟨ri, hris, hriS, ?_⟩
  have hq0 : ∀ y ∈ S, |ri y| ≤ B := by
    intro y hy
    obtain ⟨h1, _⟩ := hrS y hy
    have hp : 0 < rg.radN xc y := by linarith
    rw [hriS y hy, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    have : (rg.radN xc y)⁻¹ ≤ 2 * rg.r₀⁻¹ := by
      rw [show 2 * rg.r₀⁻¹ = (rg.r₀ / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) h1
    linarith
  have hraddiff : Differentiable ℝ (rg.radN xc) := (hrad ▸ hsm).differentiable (by simp)
  have hd : ∀ (i : Fin 2), ∀ y ∈ S,
      ∂[i] ri y = -(ri y * ri y * ∂[i] (rg.radN xc) y) := by
    intro i y hy
    have hne : rg.radN xc y ≠ 0 := by have := (hrS y hy).1; linarith
    have hev : ri =ᶠ[nhds y] fun z ↦ (rg.radN xc z)⁻¹ :=
      Filter.eventually_of_mem (hSo.mem_nhds hy) fun z hz ↦ hriS z hz
    have hder : HasFDerivAt (fun z ↦ (rg.radN xc z)⁻¹)
        ((-(rg.radN xc y ^ 2)⁻¹) • fderiv ℝ (rg.radN xc) y) y :=
      (hasDerivAt_inv hne).comp_hasFDerivAt y (hraddiff y).hasFDerivAt
    unfold PDE.partialDeriv
    rw [hev.fderiv_eq, hder.fderiv, hriS y hy]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv v (∂[i] (rg.radN xc)) y| ≤ B := by
    intro i v _ y _
    have happ : iteratedPartialDeriv v (∂[i] (rg.radN xc)) =
        iteratedPartialDeriv (v ++ [i]) (rg.radN xc) := by
      rw [Analysis.iterPartial_append]; rfl
    rw [happ, hrad]
    exact (hone (v ++ [i]) (by simp) y).trans hB1
  intro w hw y hy
  have := hQr ri (rg.radN xc) S B hSo hris (hrad ▸ hsm) hB1 hq0 hd hfb w hw y hy
  linarith

/-- Derivative bound for one application of the ring operator `T` written in real terms: each
derivative of order `|v| ≤ n` is at most `IHC N lr λ 16 4 ^ n R B λ ^ |v|`. -/
theorem abs_iteratedPartialDeriv_TLop_expr_le (S : Set R2) (n : ℕ)
    (N lr lam IHC B R c₁ c₂ c₃ c₄ : ℝ)
    (p q φ0 φ1 Lφ ri : R2 → ℝ)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hφ0 : ContDiff ℝ (⊤ : ℕ∞) φ0)
    (hφ1 : ContDiff ℝ (⊤ : ℕ∞) φ1) (hL : ContDiff ℝ (⊤ : ℕ∞) Lφ) (hri : ContDiff ℝ (⊤ : ℕ∞) ri)
    (hN : 1 ≤ N) (hlr : 1 ≤ lr) (hlam : 1 ≤ lam) (hlamN : lam ≤ N * lr)
    (hIHC : 0 ≤ IHC) (hB : 1 ≤ B)
    (hR : 1 ≤ R) (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 1) (hc₃ : |c₃| ≤ 1) (hc₄ : |c₄| ≤ 1)
    (hpb : ∀ v : List (Fin 2), v.length ≤ n + 2 → ∀ z ∈ S, |iteratedPartialDeriv v p z| ≤
      IHC * lam ^ v.length)
    (hqb : ∀ v : List (Fin 2), v.length ≤ n + 1 → ∀ z ∈ S, |iteratedPartialDeriv v q z| ≤
      IHC * lam ^ v.length)
    (hφ0b : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v φ0 z| ≤ lr * B)
    (hφ1b : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v φ1 z| ≤ lr * B)
    (hLb : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v Lφ z| ≤ 2 * lr * B)
    (hrib : ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv v ri z| ≤ R) :
    ∀ v : List (Fin 2), v.length ≤ n → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun z ↦ (Layer.lap p z + c₁ * N * (φ0 z * pd 0 q z + φ1 z * pd 1 q z)
          + c₂ * N * (q z * Lφ z)) + ri z * (c₃ * pd 1 p z + c₄ * N * (φ1 z * q z))) z| ≤
        IHC * (N * lr) * lam * (16 * 4 ^ n * R * B) * lam ^ v.length := by
  intro v hv z hz
  have hN0 : 0 ≤ N := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hT := Layer.abs_iteratedPartialDeriv_parT_expr_le S n N lr lam IHC B c₁ c₂ p q φ0
      φ1 Lφ hp hq hφ0
      hφ1 hL hN hlr hlam
    hlamN hIHC hB hc₁ hc₂ hpb hqb hφ0b hφ1b hLb v hv z hz
  have htop : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (v.length : ℕ) f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 p) := contDiff_top_iteratedPartialDeriv hp [1]
  have hq0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 q) := contDiff_top_iteratedPartialDeriv hq [0]
  have hq1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 q) := contDiff_top_iteratedPartialDeriv hq [1]
  have hlap : Layer.lap p = fun z ↦
      iteratedPartialDeriv [0, 0] p z + iteratedPartialDeriv [1, 1] p z :=
    funext fun _ ↦ rfl
  have hlaps : ContDiff ℝ (⊤ : ℕ∞) (Layer.lap p) := by
    rw [hlap]; exact (contDiff_top_iteratedPartialDeriv hp _).add
        (contDiff_top_iteratedPartialDeriv hp _)
  have hTs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦
      Layer.lap p z + c₁ * N * (φ0 z * pd 0 q z + φ1 z * pd 1 q z)
      + c₂ * N * (q z * Lφ z)) :=
    (hlaps.add (contDiff_const.mul ((hφ0.mul hq0).add (hφ1.mul hq1)))).add
      (contDiff_const.mul (hq.mul hL))
  have hFs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ c₃ * pd 1 p z + c₄ * N * (φ1 z * q z)) :=
    (contDiff_const.mul hp1).add (contDiff_const.mul (hφ1.mul hq))
  have hEs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ri z * (c₃ * pd 1 p z + c₄ * N * (φ1 z * q z))) :=
    hri.mul hFs
  rw [Analysis.iterPartial_add (htop hTs) (htop hEs) v le_rfl]
  have hp1b : ∀ u : List (Fin 2), u.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv u (pd 1 p) y| ≤ IHC * (N * lr) * lam ^ u.length := by
    intro u hu y hy
    have := hpb (u ++ [1]) (by simp; omega) y hy
    rw [Analysis.iterPartial_append] at this
    simp only [List.length_append, List.length_singleton, pow_succ] at this
    have hK : 0 ≤ IHC * lam ^ u.length := by positivity
    calc |iteratedPartialDeriv u (pd 1 p) y| =
          |iteratedPartialDeriv u (iteratedPartialDeriv [1] p) y| := rfl
      _ ≤ IHC * (lam ^ u.length * lam) := this
      _ = IHC * lam ^ u.length * lam := by ring
      _ ≤ IHC * lam ^ u.length * (N * lr) := mul_le_mul_of_nonneg_left hlamN hK
      _ = IHC * (N * lr) * lam ^ u.length := by ring
  have hφq := Layer.abs_iteratedPartialDeriv_mul_le_pow S n φ1 q (lr * B) IHC lam hφ1 hq
      (by positivity) hIHC hlam hφ1b
    (fun u hu y hy ↦ hqb u (by omega) y hy)
  have hFb : ∀ u : List (Fin 2), u.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv u (fun z ↦ c₃ * pd 1 p z + c₄ * N * (φ1 z * q z)) y| ≤
        IHC * (N * lr) * (2 * 2 ^ n * B) * lam ^ u.length := by
    intro u hu y hy
    have htop' : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (u.length : ℕ) f :=
      fun hf ↦ hf.of_le (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_add (htop' (contDiff_const.mul hp1))
        (htop' (contDiff_const.mul (hφ1.mul hq))) u le_rfl]
    simp only [Analysis.iterPartial_const_mul]
    have e1 : |c₃ * iteratedPartialDeriv u (pd 1 p) y| ≤ 1 * (IHC * (N * lr) * lam ^ u.length) := by
      rw [abs_mul]; exact mul_le_mul hc₃ (hp1b u hu y hy) (abs_nonneg _) (by norm_num)
    have hcN : |c₄ * N| ≤ N := by rw [abs_mul, abs_of_nonneg hN0]; nlinarith
    have e2 : |c₄ * N * iteratedPartialDeriv u (fun z ↦ φ1 z * q z) y| ≤
        N * (2 ^ n * (lr * B) * IHC * lam ^ u.length) := by
      rw [abs_mul]; exact mul_le_mul hcN (hφq u hu y hy) (abs_nonneg _) hN0
    have h2n : (1 : ℝ) ≤ 2 ^ n * B := by
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    have hK : 0 ≤ IHC * (N * lr) * lam ^ u.length := by positivity
    calc |c₃ * iteratedPartialDeriv u (pd 1 p) y +
          c₄ * N * iteratedPartialDeriv u (fun z ↦ φ1 z * q z) y|
        ≤ 1 * (IHC * (N * lr) * lam ^ u.length) + N * (2 ^ n * (lr * B) * IHC * lam ^ u.length) :=
          (abs_add_le _ _).trans (add_le_add e1 e2)
      _ = IHC * (N * lr) * lam ^ u.length * (1 + 2 ^ n * B) := by ring
      _ ≤ IHC * (N * lr) * lam ^ u.length * (2 ^ n * B + 2 ^ n * B) := by nlinarith
      _ = IHC * (N * lr) * (2 * 2 ^ n * B) * lam ^ u.length := by ring
  have hE := Layer.abs_iteratedPartialDeriv_mul_le_pow S n ri (fun z ↦
      c₃ * pd 1 p z + c₄ * N * (φ1 z * q z)) R
    (IHC * (N * lr) * (2 * 2 ^ n * B)) lam hri hFs hR0 (by positivity) hlam hrib hFb v hv z hz
  set W : ℝ := IHC * (N * lr) * lam * lam ^ v.length * (4 ^ n * R * B) with hW
  have hW0 : 0 ≤ W := by positivity
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h24 : (2 : ℝ) ^ n * B ≤ 4 ^ n * R * B := by
    have h1 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h2 : (4 : ℝ) ^ n ≤ 4 ^ n * R := le_mul_of_one_le_right (by positivity) hR
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have hK : 0 ≤ IHC * (N * lr) * lam * lam ^ v.length := by positivity
  have t1 : IHC * (N * lr) * lam * (8 * 2 ^ n * B) * lam ^ v.length ≤ 8 * W := by nlinarith
  have t2 : 2 ^ n * R * (IHC * (N * lr) * (2 * 2 ^ n * B)) * lam ^ v.length ≤ 2 * W := by
    have heq : 2 ^ n * R * (IHC * (N * lr) * (2 * 2 ^ n * B)) * lam ^ v.length =
        2 * (IHC * (N * lr) * 1 * lam ^ v.length * (4 ^ n * R * B)) := by rw [h4]; ring
    have hK' : 0 ≤ IHC * (N * lr) := by positivity
    have hK'' : 0 ≤ lam ^ v.length * (4 ^ n * R * B) := by positivity
    rw [heq, hW]
    have : IHC * (N * lr) * 1 * lam ^ v.length * (4 ^ n * R * B) ≤
        IHC * (N * lr) * lam * lam ^ v.length * (4 ^ n * R * B) := by
      have := mul_le_mul_of_nonneg_left hlam hK'
      nlinarith [mul_le_mul_of_nonneg_right this hK'']
    linarith
  have hfin : IHC * (N * lr) * lam * (16 * 4 ^ n * R * B) * lam ^ v.length =
      16 * W := by rw [hW]; ring
  rw [hfin]
  refine (abs_add_le _ _).trans ?_
  linarith [hT, hE, t1, t2]

/-- Real and imaginary parts of `TLop a`: those of the planar `parT` minus the curvature terms
`r⁻¹ (∂_r Re a - N ∂_r φ Im a)` and `r⁻¹ (∂_r Im a + N ∂_r φ Re a)`. -/
theorem TLop_re_im (rg : RingGeom) (xc : R2) (N : ℝ) (φ : R2 → ℝ) {a : R2 → ℂ}
    (ha : ContDiff ℝ ∞ a) (y : R2) :
    (TLop rg xc N φ a y).re = (Layer.parT N φ a y).re
        - (rg.radN xc y)⁻¹ * (pd 1 (fun x ↦ (a x).re) y - N * (pd 1 φ y * (a y).im)) ∧
    (TLop rg xc N φ a y).im = (Layer.parT N φ a y).im
        - (rg.radN xc y)⁻¹ * (pd 1 (fun x ↦ (a x).im) y + N * (pd 1 φ y * (a y).re)) := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : Differentiable ℝ a := ha.differentiable hinf
  have r1 := Layer.re_im_pdC_eq_pd hd 1 y
  unfold TLop
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, r1.1, r1.2]
  constructor <;> ring

end Layer
end Ring
end EulerBlowup
