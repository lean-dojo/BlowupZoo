/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.NodeJets

public import EulerBlowup.Layer.Velocity.Node
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Displaced site jets and the normal velocity at the node

`DisplacedSiteJets` collects the jets of one packet and of its velocity near the node: derivative
bounds for the packet and its recentred velocity at every offset `δ` with `|δ| ≤ d`, their
variation from the node, the gradient of the packet and the shear of the velocity at the node, and
three bounds on the velocity value there. Offsets near an admissible node have `r > 0`
(`radN_pos_near_node`). The component of the packet velocity at the node along the wave direction
is small (`abs_inner_gradV_KN_packet_le`).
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

/-- The jets of a packet `g sin(N l X + ϑ)` and of its recentred velocity near the node, with bounds
`B`, `Bθ`, a tail `εK` and a displacement radius `d`: derivative bounds at each offset `|δ| ≤ d`,
Lipschitz variation from the node, the gradient of the packet at the node, its velocity gradient
there within `B ((λ + |Hess X| + 1/r₀) / (N l) + εK)` of the shear, and the size of the velocity at
the node and of its normal component. -/
structure DisplacedSiteJets (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (xc : R2) (X : R2 → ℝ)
    (N : ℝ) (l : ℕ)
    (ϑ : ℝ) (g : R2 → ℝ) (lam : ℝ) (B Bθ εK d : ℝ) (nω nv : ℕ) : Prop where
  /-- Derivatives of order `n ≤ nω` of the packet at offsets `|δ| ≤ d` are at most `B (N l) ^ n`. -/
  scal : ∀ δ : R2, ‖δ‖ ≤ d → ∀ n : ℕ, n ≤ nω →
    ‖iteratedFDeriv ℝ n (Layer.packet N l X ϑ g) δ‖ ≤ B * (N * l) ^ n
  /-- Their change from the node is at most `B (N l) ^ (n + 1) |δ|`. -/
  scal_disp : ∀ δ : R2, ‖δ‖ ≤ d → ∀ n : ℕ, n + 1 ≤ nω →
    ‖iteratedFDeriv ℝ n (Layer.packet N l X ϑ g) δ -
      iteratedFDeriv ℝ n (Layer.packet N l X ϑ g) 0‖ ≤
      B * (N * l) ^ (n + 1) * ‖δ‖
  /-- The gradient of the packet at the node is `cos ϑ ∇g(0) - sin ϑ g(0) l N ∇X(0)`. -/
  grad_node : Layer.gradV (Layer.packet N l X ϑ g) 0 =
    Real.cos ϑ • Layer.gradV g 0 - (Real.sin ϑ * g 0 * ((l : ℝ) * N)) • Layer.gradV X 0
  /-- Derivatives of order `n ≤ nv` of each velocity component at offsets `|δ| ≤ d` are at most
  `B ((N l) ^ n / (N l) + (2 N l) ^ n εK)`. -/
  vel : ∀ δ : R2, ‖δ‖ ≤ d → ∀ n : ℕ, n ≤ nv → ∀ i : Fin 2,
    ‖iteratedFDeriv ℝ n (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) δ‖ ≤
      B * ((N * l) ^ n / (N * l) + (2 * N * l) ^ n * εK)
  /-- Their change from the node is at most `B ((N l) ^ n + (2 N l) ^ (n + 1) εK) |δ|`. -/
  vel_disp : ∀ δ : R2, ‖δ‖ ≤ d → ∀ n : ℕ, n + 1 ≤ nv → ∀ i : Fin 2,
    ‖iteratedFDeriv ℝ n (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) δ -
        iteratedFDeriv ℝ n (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) 0‖ ≤
      B * ((N * l) ^ n + (2 * N * l) ^ (n + 1) * εK) * ‖δ‖
  /-- The velocity gradient at the node is the shear `g(0) cos ϑ shear(N ∇X(0))` up to
  `B ((λ + |Hess X| + 1/r₀) / (N l) + εK)`. -/
  shear_node : ‖fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 -
    g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))‖ ≤
    B * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK)
  /-- The velocity at the node is at most `Bθ |sin ϑ| |g(0)| / (N l)` plus
  `B ((λ + |Hess X| + 1/r₀) / (N l)² + εK)`. -/
  val_node : ‖KN Kop xc (Layer.packet N l X ϑ g) 0‖ ≤
    Bθ * (|Real.sin ϑ| * |g 0| / (N * l)) + B * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 + εK)
  /-- The velocity at the node is at most `B (1 / (N l) + εK)`. -/
  val_node_sup : ‖KN Kop xc (Layer.packet N l X ϑ g) 0‖ ≤ B * (1 / (N * l) + εK)
  /-- Its component along the wave direction `∇X(0)` is at most
  `B ((λ + |Hess X| + 1/r₀) / (N l)² + εK)`. -/
  val_node_normal : |inner ℝ (‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0)
    (KN Kop xc (Layer.packet N l X ϑ g) 0)| ≤
    B * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 + εK)

/-- Offsets within `R₀` of an admissible node have `r > 0`, and the node itself has `r ≥ r₀ / 2`. -/
theorem radN_pos_near_node (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) :
    (∀ y ∈ Metric.ball (0 : R2) rg.R₀, 0 < rg.radN xc y) ∧ rg.r₀ / 2 ≤ rg.radN xc 0 := by
  have hR := rg.R₀_pos
  have hRr := rg.R₀_le
  have h2 : |xc 1| ≤ ‖xc‖ := by
    have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
  have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have hxc1 := abs_le.mp (h2.trans h3)
  refine ⟨radN_pos_of_mem_ball rg xc hxc, ?_⟩
  have e1 : rg.radN xc 0 = (rg.r₀ + xc 1) + 0 := by
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    simp
  rw [e1]
  linarith

/-- Pairing a wave vector with a perpendicular velocity kills the part along the wave vector: only
`ξ 1 P0 - ξ 0 P1` survives. -/
private theorem lemma42ringv_node_value_normal_s_pot_3_aux_inner (ξ : R2) (r P0 P1 c L Nr : ℝ) :
    inner ℝ ξ
      (-(r • Layer.perp ((P0 + c * (L * (Nr * ξ 0))) • e 0 + (P1 + c * (L * (Nr * ξ 1))) • e 1))) =
      -r * (ξ 1 * P0 - ξ 0 * P1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Layer.perp, e, dotProduct, Fin.sum_univ_two]
  ring_nf

/-- The real part of a unit phase times `D` is at most `‖D‖`. -/
private theorem lemma42ringv_node_value_normal_s_pot_3_aux_re (ϑ : ℝ)
    (D : ℂ) : |(Complex.exp (Complex.I * ϑ) * D).re| ≤ ‖D‖ := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The first derivatives at the node of the leading amplitude `a₀ = r g / (N² |∇φ|²)` are at most
`2 R Qt (γ + CX) ^ et (|∇g(0)| + |g(0)|) / (N l)²`. -/
private theorem lemma42ringv_node_value_normal_s_pot_3_aux_a0grad (rg : RingGeom) (xc : R2)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) {Qt : ℝ} {et : ℕ} (qt : R2 → ℝ)
    (hqts : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqtV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹)
    (hqtB : ∀ w : List (Fin 2), w.length ≤ 1 → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et)
    {R : ℝ} (hR1 : 1 ≤ R) (hrs : ContDiff ℝ (⊤ : ℕ∞) (rg.radN xc))
    (hrB : ∀ w : List (Fin 2), w.length ≤ 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
          |iteratedPartialDeriv w (rg.radN xc) y| ≤ R)
    (b : Fin 2) :
    ‖Layer.pdC b (aRing rg xc N (Layer.phiL l X) g 0) 0‖ ≤
          2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2) := by
  have hℓ := h.ℓ'_pos
  obtain ⟨hXs, -⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hqd : Differentiable ℝ qt := hqts.differentiable (by simp)
  have hrd : Differentiable ℝ (rg.radN xc) := hrs.differentiable (by simp)
  have hpdφ : ∀ (x : R2) (i : Fin 2), pd i (Layer.phiL l X) x = l * pd i X x := by
    intro x i; unfold pd Layer.phiL; rw [fderiv_const_mul (hXd x)]; rfl
  have hgs : ∀ x : R2, Layer.gradSq (Layer.phiL l X) x = (l : ℝ) ^ 2 * Layer.gradSq X x := by
    intro x; unfold Layer.gradSq; rw [hpdφ, hpdφ]; ring
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') := Metric.mem_ball_self (by positivity)
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by positivity)
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hgsV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), Layer.gradSq X y ≠ 0 := fun y hy ↦ by
    have := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h y (hVS hy); positivity
  have hloc : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), (aRing rg xc N (Layer.phiL l X) g 0) y =
      (((((N * l) ^ 2)⁻¹ * (rg.radN xc y * g y * qt y) : ℝ)) : ℂ) := by
    intro y hy
    change ((rg.radN xc y * g y : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ) = _
    rw [← Complex.ofReal_div, hgs, hqtV y hy]
    congr 1
    field_simp [hgsV y hy]
  have hev : (aRing rg xc N (Layer.phiL l X) g 0) =ᶠ[𝓝 0] fun y ↦
      (((((N * l) ^ 2)⁻¹ * (rg.radN xc y * g y * qt y) : ℝ)) : ℂ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0V) hloc
  have hF : HasFDerivAt (fun y ↦ ((N * l) ^ 2)⁻¹ * (rg.radN xc y * g y * qt y))
      (((N * l) ^ 2)⁻¹ • ((rg.radN xc 0 * g 0) • fderiv ℝ qt 0 +
        qt 0 • (rg.radN xc 0 • fderiv ℝ g 0 + g 0 • fderiv ℝ (rg.radN xc) 0))) 0 :=
    (((hrd 0).hasFDerivAt.mul (hgd 0).hasFDerivAt).mul (hqd 0).hasFDerivAt).const_mul _
  have hFC : HasFDerivAt (fun y ↦ (((((N * l) ^ 2)⁻¹ * (rg.radN xc y * g y * qt y) : ℝ)) : ℂ))
      (Complex.ofRealCLM.comp (((N * l) ^ 2)⁻¹ • ((rg.radN xc 0 * g 0) • fderiv ℝ qt 0 +
        qt 0 • (rg.radN xc 0 • fderiv ℝ g 0 + g 0 • fderiv ℝ (rg.radN xc) 0)))) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp (0 : R2) hF
  have hpd : Layer.pdC b (aRing rg xc N (Layer.phiL l X) g 0) 0 =
      ((((N * l) ^ 2)⁻¹ * ((rg.radN xc 0 * g 0) * pd b qt 0 +
      qt 0 * (rg.radN xc 0 * pd b g 0 + g 0 * pd b (rg.radN xc) 0)) : ℝ) : ℂ) := by
    change fderiv ℝ (aRing rg xc N (Layer.phiL l X) g 0) 0 (e b) = _
    rw [hev.fderiv_eq, hFC.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
      add_apply, smul_eq_mul, Complex.ofRealCLM_apply]
    rfl
  have hq0 : |qt 0| ≤ Qt * (γ + CX) ^ et := hqtB [] (by simp) 0 h0V
  have hq1 : |pd b qt 0| ≤ Qt * (γ + CX) ^ et := hqtB [b] (by simp) 0 h0V
  have hr0' : |rg.radN xc 0| ≤ R := hrB [] (by simp) 0 h0S
  have hr1 : |pd b (rg.radN xc) 0| ≤ R := hrB [b] (by simp) 0 h0S
  have hg1 : |pd b g 0| ≤ ‖fderiv ℝ g 0‖ := by
    have := (fderiv ℝ g 0).le_opNorm (e b)
    rw [show ‖(e b : R2)‖ = 1 by simp [e], mul_one, Real.norm_eq_abs] at this
    exact this
  have hQ0 : 0 ≤ Qt * (γ + CX) ^ et := le_trans (abs_nonneg _) hq0
  have hR0 : 0 ≤ R := by linarith
  rw [hpd, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (N * l) ^ 2)]
  rw [div_eq_mul_inv, mul_comm (‖fderiv ℝ g 0‖ + |g 0|)]
  have hin : |rg.radN xc 0 * g 0 * pd b qt 0 +
      qt 0 * (rg.radN xc 0 * pd b g 0 + g 0 * pd b (rg.radN xc) 0)| ≤
      2 * R * (Qt * (γ + CX) ^ et) * (‖fderiv ℝ g 0‖ + |g 0|) := by
    have t1 : |rg.radN xc 0 * g 0 * pd b qt 0| ≤ R * |g 0| * (Qt * (γ + CX) ^ et) := by
      rw [abs_mul, abs_mul]; gcongr
    have t2 : |qt 0 * (rg.radN xc 0 * pd b g 0)| ≤ (Qt * (γ + CX) ^ et) * (R * ‖fderiv ℝ g 0‖) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hq0 (mul_le_mul hr0' hg1 (abs_nonneg _) hR0) (by positivity) hQ0
    have t3 : |qt 0 * (g 0 * pd b (rg.radN xc) 0)| ≤ (Qt * (γ + CX) ^ et) * (|g 0| * R) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hq0 (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)) (by positivity) hQ0
    calc |rg.radN xc 0 * g 0 * pd b qt 0 +
          qt 0 * (rg.radN xc 0 * pd b g 0 + g 0 * pd b (rg.radN xc) 0)|
        ≤ |rg.radN xc 0 * g 0 * pd b qt 0| +
          (|qt 0 * (rg.radN xc 0 * pd b g 0)| + |qt 0 * (g 0 * pd b (rg.radN xc) 0)|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [mul_add]; exact abs_add_le _ _
      _ ≤ R * |g 0| * (Qt * (γ + CX) ^ et) + ((Qt * (γ + CX) ^ et) * (R * ‖fderiv ℝ g 0‖) +
          (Qt * (γ + CX) ^ et) * (|g 0| * R)) := by linarith
      _ ≤ 2 * R * (Qt * (γ + CX) ^ et) * (‖fderiv ℝ g 0‖ + |g 0|) := by
          nlinarith [mul_nonneg hR0 (mul_nonneg hQ0 (norm_nonneg (fderiv ℝ g 0))), abs_nonneg (g 0)]
  calc ((N * l) ^ 2)⁻¹ * |rg.radN xc 0 * g 0 * pd b qt 0 +
        qt 0 * (rg.radN xc 0 * pd b g 0 + g 0 * pd b (rg.radN xc) 0)|
      ≤ ((N * l) ^ 2)⁻¹ * (2 * R * (Qt * (γ + CX) ^ et) * (‖fderiv ℝ g 0‖ + |g 0|)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ = _ := by ring

/-- The component of the packet velocity at the node along the wave direction is small: at most
`|∇X(0)|` times `C (γ + CX) ^ e` times `(|∇g(0)| + |g(0)| (|Hess X| + 1/r₀ + 1)) / (N l)²` plus tail
terms in `λ / (N l)`. -/
theorem abs_inner_gradV_KN_packet_le :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ (ϑ : ℝ),
        |inner ℝ (Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ g) 0)| ≤
          ‖Layer.gradV X 0‖ * (C * (γ + CX) ^ e' *
            ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 +
              G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) +
              G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1)))) := by
  intro rg Kop hK imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨Ca, hCa, ea, hak⟩ := exists_cnormOnC_aRing_le rg imax
  have hr0 := rg.r₀_pos
  obtain ⟨Qt, hQt0, et, hQt⟩ := exists_smooth_inv_gradSq_ring rg 1
  obtain ⟨R, hR1, hR⟩ := exists_radN_inv_bounds rg 1
  refine ⟨8 * R * Qt / rg.r₀ + 8 / rg.r₀ * imax * Ca + 2 * Cz, by positivity, et + ea + ez + 1, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam0 : 0 ≤ lam := (inv_pos.2 hr0).le.trans hE.r0inv_le_lam
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by positivity
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hE.lam_le
  have hq0 : 0 ≤ lam / (N * l) := by positivity
  have hg := hE.smooth
  have hsupp := hE.supp
  obtain ⟨_, -⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  obtain ⟨_, hrc⟩ := radN_pos_near_node rg xc hxc
  have hrc0 : 0 < rg.radN xc 0 := by linarith
  have hrcinv : (rg.radN xc 0)⁻¹ ≤ 2 / rg.r₀ := by
    rw [inv_le_comm₀ hrc0 (by positivity), inv_div]; linarith
  have hAs : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hAd : ∀ k, Differentiable ℝ (aRing rg xc N (Layer.phiL l X) g k) :=
    fun k ↦ (hAs k).differentiable (by simp)
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by positivity)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2) := ⟨_, rfl⟩
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hrs, hrB, -⟩ := hR xc hxc ℓ' hℓ hℓR
  obtain ⟨qt, hqts, hqtV, hqtB⟩ := hQt X M γ CX ℓ' h
  have hk0 : ∀ b : Fin 2, ‖Layer.pdC b (aRing rg xc N (Layer.phiL l X) g 0) 0‖ ≤
      2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2) := fun b ↦
    lemma42ringv_node_value_normal_s_pot_3_aux_a0grad rg xc X M γ CX ℓ' h N hN l hl g hg qt hqts
      hqtV hqtB hR1 hrs hrB b
  have hjetk : ∀ k, 1 ≤ k → k ≤ K → ∀ i, ‖Layer.pdC i (aRing rg xc N (Layer.phiL l X) g k) 0‖ ≤
      2 * U * lam * (lam / (N * l)) := by
    intro k hk1 hk i
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 1 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).2.1 hb i
    refine this.trans ?_
    rw [hU]
    have hp : (lam / (N * l)) ^ k ≤ lam / (N * l) := by
      calc (lam / (N * l)) ^ k = (lam / (N * l)) ^ (k - 1) * (lam / (N * l)) := by
            rw [← pow_succ, Nat.sub_add_cancel hk1]
        _ ≤ 1 * (lam / (N * l)) := mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hq0
        _ = _ := one_mul _
    calc 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 1))
        = 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * (lam / (N * l)) ^ k := by ring
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * (lam / (N * l)) := by gcongr
  have hD1 : ∀ a, Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1),
        Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) x := fun a ↦
    Layer.pdC_finset_sum (fun k _ ↦ hAd k) a
  have hnD1 : ∀ a, ‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
      2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2) +
        (K : ℝ) * (2 * U * lam * (lam / (N * l))) := by
    intro a
    rw [hD1 a]
    change ‖∑ k ∈ Finset.range (K + 1), Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) 0‖ ≤ _
    rw [Finset.sum_range_succ']
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add (hk0 a) ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K, ‖Layer.pdC a (aRing rg xc N (Layer.phiL l X) g (k + 1)) 0‖
        ≤ ∑ k ∈ Finset.range K, 2 * U * lam * (lam / (N * l)) :=
          Finset.sum_le_sum fun k hk ↦ hjetk (k + 1) (by omega)
          (by have := Finset.mem_range.mp hk; omega) a
      _ = _ := by simp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c =
      (Complex.exp (Complex.I * ϑ) * (Complex.I * (ARing rg xc N (Layer.phiL l X) g K) 0)).re :=
    ⟨_, rfl⟩
  have hDb : ∀ b : Fin 2, (Complex.exp (Complex.I * ϑ) *
      (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * (ARing rg xc N (Layer.phiL l X) g K)
        0 * (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ))).re =
      (Complex.exp (Complex.I * ϑ) * Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0).re +
        c * (((l : ℝ) • (N • Layer.gradV X 0)) b) := by
    intro b
    rw [mul_add, Complex.add_re, hc]
    congr 1
    rw [show Complex.exp (Complex.I * ϑ) *
        (Complex.I * (ARing rg xc N (Layer.phiL l X) g K) 0 *
          (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ)) =
      (Complex.exp (Complex.I * ϑ) * (Complex.I * (ARing rg xc N (Layer.phiL l X) g K) 0)) *
        (((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal]
  have hηb : ∀ b : Fin 2, ((l : ℝ) • (N • Layer.gradV X 0)) b = (l : ℝ) * (N * Layer.gradV X 0 b) :=
    fun b ↦ by
    rfl
  have hinner : inner ℝ (Layer.gradV X 0) (vKRing rg xc N (Layer.phiL l X) ϑ g K 0) =
      -(rg.radN xc 0)⁻¹ * (Layer.gradV X 0 1 *
        (Complex.exp (Complex.I * ϑ) * Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0).re -
        Layer.gradV X 0 0 * (Complex.exp (Complex.I * ϑ) *
          Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0).re) := by
    rw [vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ,
        hDb 0, hDb 1, hηb 0, hηb 1]
    exact lemma42ringv_node_value_normal_s_pot_3_aux_inner (Layer.gradV X 0) _ _ _ c l N
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W =
      2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2) +
      (K : ℝ) * (2 * U * lam * (lam / (N * l))) := ⟨_, rfl⟩
  have hvKn : |inner ℝ (Layer.gradV X 0) (vKRing rg xc N (Layer.phiL l X) ϑ g K 0)| ≤
      ‖Layer.gradV X 0‖ * ((2 / rg.r₀) * (2 * W)) := by
    rw [hinner]
    have hP0 :=
      (lemma42ringv_node_value_normal_s_pot_3_aux_re ϑ
          (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0)).trans (hnD1 0)
    have hP1 :=
      (lemma42ringv_node_value_normal_s_pot_3_aux_re ϑ
          (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0)).trans (hnD1 1)
    rw [← hW] at hP0 hP1
    have hξ0 : |Layer.gradV X 0 0| ≤ ‖Layer.gradV X 0‖ := abs_apply_le_norm _ 0
    have hξ1 : |Layer.gradV X 0 1| ≤ ‖Layer.gradV X 0‖ := abs_apply_le_norm _ 1
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hrc0)]
    have hin : |Layer.gradV X 0 1 *
        (Complex.exp (Complex.I * ϑ) * Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0).re -
        Layer.gradV X 0 0 * (Complex.exp (Complex.I * ϑ) *
          Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0).re| ≤
        ‖Layer.gradV X 0‖ * (2 * W) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t0 := mul_le_mul hξ1 hP0 (abs_nonneg _) (norm_nonneg _)
      have t1 := mul_le_mul hξ0 hP1 (abs_nonneg _) (norm_nonneg _)
      linarith
    calc (rg.radN xc 0)⁻¹ * |Layer.gradV X 0 1 *
          (Complex.exp (Complex.I * ϑ) * Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0).re -
          Layer.gradV X 0 0 * (Complex.exp (Complex.I * ϑ) *
            Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0).re|
        ≤ (2 / rg.r₀) * (‖Layer.gradV X 0‖ * (2 * W)) :=
          mul_le_mul hrcinv hin (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hsize := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 K ϑ (by omega)
  obtain ⟨bz, hbz⟩ : ∃ bz : ℝ, bz =
      Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (K + 1)) := ⟨_, rfl⟩
  have hbz0 : 0 ≤ bz := by rw [hbz]; positivity
  have hD : ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
      2 * bz := by
    rw [hbz] at hbz0 ⊢
    have := norm_apply_zero_le_of_cnormVOn rg xc hxc hbz0 hsize
    exact this
  have hsplit : inner ℝ (Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ g) 0) =
      inner ℝ (Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ g) 0 -
        vKRing rg xc N (Layer.phiL l X) ϑ g K 0) +
        inner ℝ (Layer.gradV X 0) (vKRing rg xc N (Layer.phiL l X) ϑ g K 0) := by
    rw [← inner_add_right, sub_add_cancel]
  rw [hsplit]
  have hrem : |inner ℝ (Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ g) 0 -
      vKRing rg xc N (Layer.phiL l X) ϑ g K 0)| ≤
      ‖Layer.gradV X 0‖ * (2 * bz) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  refine ((abs_add_le _ _).trans (add_le_add hrem hvKn)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hh : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hri : 0 ≤ rg.r₀⁻¹ := (inv_pos.2 hr0).le
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (et + ea + ez + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hPa : (γ + CX) ^ ea ≤ (γ + CX) ^ (et + ea + ez + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hPt : (γ + CX) ^ et ≤ (γ + CX) ^ (et + ea + ez + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hKi : (K : ℝ) ≤ imax := by exact_mod_cast (by omega : K ≤ imax)
  have hq : (lam / (N * l)) ^ (K + 1) ≤ (2 * N * l) * (lam / (N * l)) ^ (K + 1) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hfrac : lam / (N * l) ^ 2 ≤ (lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hjet : (‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2 ≤
      (‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hx := mul_nonneg (abs_nonneg (g 0)) (add_nonneg hh hri)
    linarith
  have s1 : 2 * bz ≤ (2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
      (G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) := by
    rw [hbz, pow_zero, mul_one]
    calc 2 * (Cz * (γ + CX) ^ ez * (G0 * (lam / (N * l)) ^ (K + 1)))
        = (2 * Cz) * (γ + CX) ^ ez * (G0 * (lam / (N * l)) ^ (K + 1)) := by ring
      _ ≤ (2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
          (G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) := by gcongr
  have s2 :
      (2 / rg.r₀) *
      (2 * (2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2))) ≤
      (8 * R * Qt / rg.r₀) * (γ + CX) ^ (et + ea + ez + 1) *
        ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2) := by
    calc (2 / rg.r₀) * (2 * (2 * R * (Qt * (γ + CX) ^ et) *
        ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2)))
        = (8 * R * Qt / rg.r₀) * (γ + CX) ^ et * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2) := by ring
      _ ≤ (8 * R * Qt / rg.r₀) * (γ + CX) ^ (et + ea + ez + 1) *
          ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2) := by gcongr
  have s3 : (2 / rg.r₀) * (2 * ((K : ℝ) * (2 * U * lam * (lam / (N * l))))) ≤
      (8 / rg.r₀ * imax * Ca) * (γ + CX) ^ (et + ea + ez + 1) *
        (G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2)) := by
    rw [hU]
    calc (2 / rg.r₀) * (2 * ((K : ℝ) *
        (2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * (lam / (N * l)))))
        = (8 / rg.r₀ * (K : ℝ) * Ca) * (γ + CX) ^ ea *
          (G0 * (lam / (N * l)) * (lam / (N * l) ^ 2)) := by ring
      _ ≤ (8 / rg.r₀ * imax * Ca) * (γ + CX) ^ (et + ea + ez + 1) *
          (G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2)) := by gcongr
  have hX1 : 0 ≤ (‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 := by
    positivity
  have hX2 : 0 ≤ G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) := by
    positivity
  have hX3 : 0 ≤ G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1)) := by positivity
  have hC1 : 0 ≤ 8 * R * Qt / rg.r₀ := by positivity
  have hC2 : 0 ≤ 8 / rg.r₀ * imax * Ca := by positivity
  have hC3 : 0 ≤ 2 * Cz := by positivity
  have hPP : 0 ≤ (γ + CX) ^ (et + ea + ez + 1) := by positivity
  calc 2 * bz + 2 / rg.r₀ * (2 * W)
      = 2 * bz +
        ((2 / rg.r₀) *
          (2 * (2 * R * (Qt * (γ + CX) ^ et) * ((‖fderiv ℝ g 0‖ + |g 0|) / (N * l) ^ 2))) +
          (2 / rg.r₀) * (2 * ((K : ℝ) * (2 * U * lam * (lam / (N * l)))))) := by rw [hW]; ring
    _ ≤ (2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
        (G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) +
        ((8 * R * Qt / rg.r₀) * (γ + CX) ^ (et + ea + ez + 1) *
            ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2) +
          (8 / rg.r₀ * imax * Ca) * (γ + CX) ^ (et + ea + ez + 1) *
            (G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2))) := add_le_add s1
              (add_le_add s2 s3)
    _ ≤ (8 * R * Qt / rg.r₀ + 8 / rg.r₀ * imax * Ca + 2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
        ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 +
          G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) +
          G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) := by
        have hid : (8 * R * Qt / rg.r₀ + 8 / rg.r₀ * imax * Ca + 2 * Cz) * (γ + CX) ^
            (et + ea + ez + 1) *
            ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 +
              G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) +
              G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) =
            ((2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
              (G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) +
              ((8 * R * Qt / rg.r₀) * (γ + CX) ^ (et + ea + ez + 1) *
                  ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2) +
                (8 / rg.r₀ * imax * Ca) * (γ + CX) ^ (et + ea + ez + 1) *
                  (G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2)))) +
            ((8 * R * Qt / rg.r₀) * (γ + CX) ^ (et + ea + ez + 1) *
                (G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) +
                  G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) +
              (8 / rg.r₀ * imax * Ca) * (γ + CX) ^ (et + ea + ez + 1) *
                ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 +
                  G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))) +
              (2 * Cz) * (γ + CX) ^ (et + ea + ez + 1) *
                ((‖fderiv ℝ g 0‖ + |g 0| * (hessSize X + rg.r₀⁻¹ + 1)) / (N * l) ^ 2 +
                  G0 * (lam / (N * l)) * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2))) := by ring
        rw [hid]
        exact le_add_of_nonneg_right
            (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC1 hPP) (add_nonneg hX2 hX3))
          (mul_nonneg (mul_nonneg hC2 hPP) (add_nonneg hX1 hX3))) (mul_nonneg (mul_nonneg hC3 hPP)
            (add_nonneg hX1 hX2)))

end Layer
end Ring
end EulerBlowup
