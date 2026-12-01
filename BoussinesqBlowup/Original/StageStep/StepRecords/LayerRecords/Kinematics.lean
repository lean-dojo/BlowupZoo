/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.Layer.TimeRates.Core.RecipeRows.Basic

public import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
public import BoussinesqBlowup.Original.TowerData.Threshold
import BoussinesqBlowup.Original.Layer.RecipeKinExists
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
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
# Kinematic records of a layer and bounds on the child

The kinematics of every landed layer satisfy the records that the step facts need
(`records_layer_kin`, `records_layer_kin_tower`), with the bound `kinR` on the amplitude propagators
and the radius `kinr0` of the disc on which the phase gradient is checked, and the regularity data
of `BoussinesqBlowup.Layer.Regularity.RecipeReg` (`records_layer_regData`). Also bounds the
kinematics, the coefficient `childC` and the phase `Xt` of the child layer (`child_kin_bounds`,
`childC_deriv_bound`, `child_Xt_bound`), the tilt of the child (`stepFacts_suppliers_aux_psiHi`) and
the initial slope of the over-tilt at the crossing (`stepFacts_suppliers_aux_slope_core`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- The bound on the amplitude propagator of a layer and its inverse: the largest of `gauge^2`,
`gauge · 2 θpark / θseed` and `exp (4 gauge^4)`. -/
def kinR (p : LayerParams) (C : ℝ) : ℝ :=
  max (p.gauge C ^ 2) (max (p.gauge C * (2 * p.thetaPark / p.thetaSeed))
    (Real.exp (4 * p.gauge C ^ 4)))

/-- The radius `8 γ⋆^2 ℓ` of the disc on which the phase gradient of a layer is checked. -/
@[expose] def kinr0 (p : LayerParams) : ℝ := 8 * p.gammaStar ^ 2 * p.ell

/-- Under the stage hypotheses the transport Jacobians are invertible, with inverse the reversed
Jacobian, and both have norm at most `γ⋆`. -/
private theorem records_layer_kin_aux_Phi {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B)
    (K : S4Const) (hS : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ,
      IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧ ‖R.Phi t s‖ ≤ p.gammaStar ∧
        ‖Ring.inverse (R.Phi t s)‖ ≤ p.gammaStar := by
  intro t ht s hs
  have hD := continuousOn_D B hS.wf
  have h1 : (R.Phi t s).comp (R.Phi s t) = ContinuousLinearMap.id ℝ R2 :=
    linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hD R.Phi R.flow s hs t ht
  have h2 : (R.Phi s t).comp (R.Phi t s) = ContinuousLinearMap.id ℝ R2 :=
    linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hD R.Phi R.flow t ht s hs
  have hu : IsUnit (R.Phi t s) :=
    isUnit_iff_exists.2 ⟨R.Phi s t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hinv : Ring.inverse (R.Phi t s) = R.Phi s t := by
    have hab : R.Phi t s * R.Phi s t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
    calc Ring.inverse (R.Phi t s) =
          Ring.inverse (R.Phi t s) * (R.Phi t s * R.Phi s t) := by rw [hab, mul_one]
      _ = R.Phi s t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  exact ⟨hu, hinv, hS.deform s hs t ht, by rw [hinv]; exact hS.deform t ht s hs⟩

/-- Under the stage, amplitude and gauge hypotheses the amplitude propagator from entry is
invertible, with norm at most `gauge · 2 θpark / θseed` and inverse norm at most `exp (4 gauge^4)`.
-/
private theorem records_layer_kin_aux_Rhat {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B)
    (K : S4Const) {Nprev C : ℝ} (hS : S4Hyp R p K) (hA : AmpBound p R)
    (hG : GaugeHyp κ p B K Nprev C) :
    ∀ t ∈ Icc B.tIn B.τ,
      IsUnit (R.Rhat t B.tIn) ∧ Ring.inverse (R.Rhat t B.tIn) = R.Rhat B.tIn t ∧
        ‖R.Rhat t B.tIn‖ ≤ p.gauge C * (2 * p.thetaPark / p.thetaSeed) ∧
        ‖Ring.inverse (R.Rhat t B.tIn)‖ ≤ Real.exp (4 * p.gauge C ^ 4) := by
  intro t ht
  have htin : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hS.wf.tIn_lt.le⟩
  have hgen := ampGen_coef_continuousOn B hS.wf κ p.M R.Xt R.phase
  have h1 : (R.Rhat t B.tIn).comp (R.Rhat B.tIn t) = ContinuousLinearMap.id ℝ R2 :=
    linPropagator_inv _ B.tIn B.τ hgen R.Rhat R.prop B.tIn htin t ht
  have h2 : (R.Rhat B.tIn t).comp (R.Rhat t B.tIn) = ContinuousLinearMap.id ℝ R2 :=
    linPropagator_inv _ B.tIn B.τ hgen R.Rhat R.prop t ht B.tIn htin
  have hu : IsUnit (R.Rhat t B.tIn) :=
    isUnit_iff_exists.2 ⟨R.Rhat B.tIn t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hinv : Ring.inverse (R.Rhat t B.tIn) = R.Rhat B.tIn t := by
    have hab : R.Rhat t B.tIn * R.Rhat B.tIn t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
    calc Ring.inverse (R.Rhat t B.tIn) =
          Ring.inverse (R.Rhat t B.tIn) * (R.Rhat t B.tIn * R.Rhat B.tIn t) := by
          cas
      _ = R.Rhat B.tIn t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hg1 : 1 ≤ p.gauge C := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge C := zero_le_one.trans hg1
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have hgr1 : R.growth B.tIn = 1 := by
    change R.Rhat B.tIn B.tIn (e 0) 0 = 1
    rw [R.prop.init B.tIn htin]; simp [e]
  have hseed : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hfw : ‖R.Rhat t B.tIn‖ ≤ p.gauge C * (2 * p.thetaPark / p.thetaSeed) := by
    have hp := hS.propagator B.tIn htin t ht ht.1
    rw [hgr1, mul_one] at hp
    obtain ⟨hg0', hgb⟩ := hA t ht
    have hgr : R.growth t ≤ 2 * p.thetaPark / p.thetaSeed := by
      rw [le_div_iff₀ hseed]; exact hgb
    calc ‖R.Rhat t B.tIn‖ ≤ K.CR' * R.growth t := hp
      _ ≤ p.gauge C * (2 * p.thetaPark / p.thetaSeed) :=
          mul_le_mul hG.CR' hgr hg0' hg0
  have hxi := hS.stretch
  have hGbd : ∀ τ ∈ Icc B.tIn B.τ, ‖B.G τ‖ ≤ 2 * K.P ^ 2 := by
    intro τ hτ
    have hTh := hS.taylorTh τ hτ 1 (by omega)
    have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
    have hb : 0 ≤ K.P ^ (1 + 1) := by have := K.P_one; positivity
    have hpd : ∀ i : Fin 2, |pd i (B.Th τ) 0| ≤ K.P ^ 2 := fun i ↦ by
      have := Evolution.abs_iterPartial_le_of_cnormOn hb hTh [i] (by simp) 0 h0
      exact this
    calc ‖B.G τ‖ ≤ |B.G τ 0| + |B.G τ 1| := (Evolution.Tower.tower_field_aux_vec (B.G τ)).2
      _ = |pd 0 (B.Th τ) 0| + |pd 1 (B.Th τ) 0| := by simp [Background.G, e]
      _ ≤ K.P ^ 2 + K.P ^ 2 := add_le_add (hpd 0) (hpd 1)
      _ = 2 * K.P ^ 2 := by ring
  have hAgen : ∀ τ ∈ Icc B.tIn B.τ, ‖B.sigma κ • ampGen (aCoef B R.Xt τ) (bCoef R.Xt τ)‖ ≤
      4 * p.gauge C ^ 3 := by
    intro τ hτ
    obtain ⟨hξlo, hξhi⟩ := hxi τ hτ
    have hξpos : 0 < ‖xiN R.Xt τ‖ := lt_of_lt_of_le (by positivity) hξlo
    have hξinv : ‖xiN R.Xt τ‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hξpos (by norm_num)]
      refine le_trans ?_ hξlo
      rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hAf := hG.Aflat
    have ha : |aCoef B R.Xt τ| ≤ 2 * (2 * K.P ^ 2) := by
      unfold aCoef
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖xiN R.Xt τ‖),
          abs_of_nonneg (zero_le_one.trans hAf.1)]
      have hden : 0 < ‖xiN R.Xt τ‖ ^ 2 * B.Aflat := by have := hAf.1; positivity
      rw [div_le_iff₀ hden]
      calc |inner ℝ (perp (xiN R.Xt τ)) (B.G τ)| ≤
            ‖perp (xiN R.Xt τ)‖ * ‖B.G τ‖ := abs_real_inner_le_norm _ _
        _ = ‖xiN R.Xt τ‖ * ‖B.G τ‖ := by rw [(Evolution.aFun_lipschitz_aux_perp _ 0).1]
        _ ≤ ‖xiN R.Xt τ‖ * (2 * K.P ^ 2) := by gcongr; exact hGbd τ hτ
        _ = (‖xiN R.Xt τ‖⁻¹ * (2 * K.P ^ 2)) * (‖xiN R.Xt τ‖ ^ 2 * 1) := by field_simp
        _ ≤ (2 * (2 * K.P ^ 2)) * (‖xiN R.Xt τ‖ ^ 2 * B.Aflat) := by
            have hP := K.P_one
            gcongr
            · exact hAf.1
    have hb : |bCoef R.Xt τ| ≤ 6.5 / p.psi0 := by
      unfold bCoef
      calc |xiN R.Xt τ 0| ≤ ‖xiN R.Xt τ‖ := by
            exact (Evolution.coord_sub_le (xiN R.Xt τ) (xiN R.Xt τ) 0).2
        _ ≤ 6.5 / p.psi0 := hξhi
    have hσ : |B.sigma κ| ≤ p.gauge C := by
      unfold Background.sigma
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge C * p.gauge C) :=
            Real.sqrt_le_sqrt (mul_le_mul hG.kappa.2.1 hAf.2 (zero_le_one.trans hAf.1) hg0)
        _ = p.gauge C := Real.sqrt_mul_self hg0
    have hP : K.P ≤ p.gauge C := hG.P
    have hψg : 1 / p.psi0 ≤ p.gauge C / 10 := by
      have := hG.gammaStar; unfold LayerParams.gammaStar at this
      rw [div_le_div_iff₀ hψ (by norm_num)]; rw [div_le_iff₀ hψ] at this; linarith
    rw [norm_smul, Real.norm_eq_abs, ampGen_opNorm]
    have hmax : max |aCoef B R.Xt τ| |bCoef R.Xt τ| ≤ 4 * p.gauge C ^ 2 := by
      refine max_le (ha.trans ?_) (hb.trans ?_)
      · nlinarith [K.P_one]
      · calc 6.5 / p.psi0 = 6.5 * (1 / p.psi0) := by ring
          _ ≤ 6.5 * (p.gauge C / 10) := by gcongr
          _ ≤ 4 * p.gauge C ^ 2 := by nlinarith
    calc |B.sigma κ| * max |aCoef B R.Xt τ| |bCoef R.Xt τ| ≤ p.gauge C * (4 * p.gauge C ^ 2) :=
          mul_le_mul hσ hmax (le_max_of_le_left (abs_nonneg _)) hg0
      _ = 4 * p.gauge C ^ 3 := by ring
  have hgron := Evolution.linPropagator_opNorm_le _ B.tIn B.τ (4 * p.gauge C ^ 3)
      hAgen R.Rhat R.prop
      t ht B.tIn htin
  have hera : |B.tIn - t| ≤ p.gauge C := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hS.eraLength, hG.Tera]
  have hbw : ‖R.Rhat B.tIn t‖ ≤ Real.exp (4 * p.gauge C ^ 4) := by
    refine hgron.trans (Real.exp_le_exp.2 ?_)
    calc 4 * p.gauge C ^ 3 * |B.tIn - t| ≤ 4 * p.gauge C ^ 3 * p.gauge C := by gcongr
      _ = 4 * p.gauge C ^ 4 := by ring
  exact ⟨hu, hinv, hfw, by rw [hinv]; exact hbw⟩

/-- Under the stage hypotheses the linear part of the phase has length at least `1 / sqrt 2`. -/
private theorem records_layer_kin_aux_xiN {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B)
    (K : S4Const) (hS : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ :=
  fun t ht ↦ (hS.stretch t ht).1

/-- Every iterated partial derivative of a smooth odd function has parity `(-1)^(order + 1)`. -/
private theorem records_layer_kin_aux_odd_iter {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hodd : ∀ x, f (-x) = -f x) :
    ∀ (w : List (Fin 2)) (x : R2), iteratedPartialDeriv w f (-x) =
      (-1) ^ (w.length + 1) * iteratedPartialDeriv w f x
  | [], x => by simp [iteratedPartialDeriv_word, hodd x]
  | i :: w, x => by
    have ih : (fun y ↦ iteratedPartialDeriv w f (-y)) = fun y ↦
        (-1 : ℝ) ^ (w.length + 1) * iteratedPartialDeriv w f y :=
      funext (records_layer_kin_aux_odd_iter hf hodd w)
    have hd : Differentiable ℝ (iteratedPartialDeriv w f) :=
      (contDiff_top_iteratedPartialDeriv hf w).differentiable (by simp)
    have h1 : fderiv ℝ (fun y ↦ iteratedPartialDeriv w f (-y)) x (EuclideanSpace.single i (1 : ℝ)) =
        -(fderiv ℝ (iteratedPartialDeriv w f) (-x) (EuclideanSpace.single i (1 : ℝ))) := by
      have hc := ((hd (-x)).hasFDerivAt.comp x ((hasFDerivAt_id x).neg)).fderiv
      rw [show (fun y ↦ iteratedPartialDeriv w f (-y)) =
          iteratedPartialDeriv w f ∘ Neg.neg from rfl, hc]
      simp
    have h2 : fderiv ℝ (fun y ↦ (-1 : ℝ) ^ (w.length + 1) * iteratedPartialDeriv w f y) x
        (EuclideanSpace.single i (1 : ℝ)) =
        (-1 : ℝ) ^ (w.length + 1) * fderiv ℝ (iteratedPartialDeriv w f) x
          (EuclideanSpace.single i (1 : ℝ)) := by
      rw [fderiv_const_mul (hd x)]; rfl
    change fderiv ℝ (iteratedPartialDeriv w f) (-x) (EuclideanSpace.single i (1 : ℝ)) =
      (-1) ^ (w.length + 1 + 1) * fderiv ℝ (iteratedPartialDeriv w f) x
        (EuclideanSpace.single i (1 : ℝ))
    have h3 : fderiv ℝ (iteratedPartialDeriv w f) (-x) (EuclideanSpace.single i (1 : ℝ)) =
        -(fderiv ℝ (fun y ↦ iteratedPartialDeriv w f (-y)) x
          (EuclideanSpace.single i (1 : ℝ))) := by rw [h1, neg_neg]
    rw [h3, ih, h2]
    ring

/-- The mixed partials of even total order of a smooth odd function vanish at the origin. -/
private theorem records_layer_kin_aux_odd_jet {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hodd : ∀ x, f (-x) = -f x)
    (a b : ℕ) (hev : Even (a + b)) : Analysis.mixedPartial a b f 0 = 0 := by
  unfold Analysis.mixedPartial
  set w : List (Fin 2) := List.replicate a (0 : Fin 2) ++ List.replicate b (1 : Fin 2) with hw
  have hlen : w.length = a + b := by simp [hw]
  have h := records_layer_kin_aux_odd_iter hf hodd w 0
  rw [neg_zero, hlen] at h
  obtain ⟨k, hk⟩ := hev
  rw [hk, show k + k + 1 = 2 * k + 1 by ring, pow_succ, pow_mul] at h
  norm_num at h
  linarith

/-- `2^n ≤ 2 n!`. -/
private theorem records_layer_kin_aux_two_pow_le (n : ℕ) : (2 : ℝ) ^ n ≤ 2 * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

/-- The weights `2^(-i) 2^(-j)` over the multi-indices of degree at most `M` sum to at most `4`. -/
private theorem records_layer_kin_aux_idx_sum (M : ℕ) :
    ∑ ij : Analysis.Idx M, ((1 / 2 : ℝ) ^ (ij.1.1 : ℕ) * (1 / 2 : ℝ) ^ (ij.1.2 : ℕ)) ≤ 4 := by
  have hnn : ∀ x : Fin (M + 1) × Fin (M + 1), 0 ≤
      (1 / 2 : ℝ) ^ (x.1 : ℕ) * (1 / 2 : ℝ) ^ (x.2 : ℕ) :=
    fun x ↦ by positivity
  have h1 : ∑ ij : Analysis.Idx M, ((1 / 2 : ℝ) ^ (ij.1.1 : ℕ) * (1 / 2 : ℝ) ^ (ij.1.2 : ℕ)) ≤
      ∑ x : Fin (M + 1) × Fin (M + 1), (1 / 2 : ℝ) ^ (x.1 : ℕ) * (1 / 2 : ℝ) ^ (x.2 : ℕ) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin (M + 1) × Fin (M + 1) ↦
        (x.1 : ℕ) + (x.2 : ℕ) ≤ M)
      (by simp) (fun x : Fin (M + 1) × Fin (M + 1) ↦
        (1 / 2 : ℝ) ^ (x.1 : ℕ) * (1 / 2 : ℝ) ^ (x.2 : ℕ))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ hnn x
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  simp only []
  rw [← Finset.sum_mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 2 : ℝ) ^ i) (M + 1)]
  have hg : ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le (M + 1)
  have hg0 : 0 ≤ ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  nlinarith

/-- Subtracting the first order Taylor polynomial does not change mixed partials of order at least
`2` at the origin. -/
private theorem records_layer_kin_aux_jet_sub {X : R2 → ℝ} (hXs : ContDiff ℝ ∞ X) (a b : ℕ)
    (hab : 2 ≤ a + b) :
    Analysis.mixedPartial a b X 0 =
      Analysis.mixedPartial a b (fun x ↦ X x - Analysis.taylorTrunc 1 X x) 0 := by
  have hT1s : ContDiff ℝ ∞ (Analysis.taylorTrunc 1 X) := brace_split_aux_taylor 1 X
  have hYs : ContDiff ℝ ∞ (fun x ↦ X x - Analysis.taylorTrunc 1 X x) := hXs.sub hT1s
  have hXeq : X = fun x ↦ (X x - Analysis.taylorTrunc 1 X x) + Analysis.taylorTrunc 1 X x := by
    funext x; ring
  conv_lhs => rw [hXeq]
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_add (hYs.of_le (by exact_mod_cast le_top))
      (hT1s.of_le (by exact_mod_cast le_top)) _ le_rfl]
  change iteratedPartialDeriv _ _ 0 + Analysis.mixedPartial a b (Analysis.taylorTrunc 1 X) 0 = _
  rw [Xt_le_gauge_aux_taylor1 X a b hab, add_zero]

/-- A phase satisfying the jet estimate `HX` with constant `CX` has `|∇X|^2 ≥ 1/8` on every ball of
radius `ρ ≤ 1` with `64 CX ρ^2 ≤ 1/5`. -/
private theorem records_layer_kin_aux_nondeg (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : HX X M γ CX ℓ') (hCX : 0 ≤ CX)
    (hℓ' : 0 < ℓ') :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 64 * CX * ρ ^ 2 ≤ 1 / 5 → ∀ x ∈ ball (0 : R2) ρ, 1 / 8 ≤
      gradSq X x := by
  intro ρ hρ hρ1 hsmall y hy
  obtain ⟨G, hG⟩ := hX.poly
  have hXf : X = fun x ↦ Analysis.Poly.eval G x := funext hG
  have hXs : ContDiff ℝ ∞ X := by rw [hXf]; exact Analysis.D3_2_equiv_aux2 G
  have hjet : ∀ ij : Analysis.Idx M, G ij = Analysis.mixedPartial ij.1.1 ij.1.2 X 0 := by
    intro ij
    have h := congrFun (Analysis.D3_1_jet_eval M G) ij
    rw [← h, hXf]; rfl
  have heven : ∀ ij : Analysis.Idx M, Even ((ij.1.1 : ℕ) + ij.1.2) → G ij = 0 := fun ij hev ↦ by
    rw [hjet]; exact records_layer_kin_aux_odd_jet hXs hX.odd _ _ hev
  have hbig : ∀ ij : Analysis.Idx M, 3 ≤ (ij.1.1 : ℕ) + ij.1.2 → |G ij| ≤ CX := by
    intro ij hj
    have hjM : (ij.1.1 : ℕ) + ij.1.2 ≤ M + 2 := by have := ij.2; omega
    have hnl := hX.nonlin _ hjM
    rw [show max (3 - ((ij.1.1 : ℕ) + ij.1.2)) 0 = 0 by omega, pow_zero, mul_one] at hnl
    rw [hjet, records_layer_kin_aux_jet_sub hXs _ _ (by omega)]
    have h0 : (0 : R2) ∈ ball (0 : R2) (2 * ℓ') := mem_ball_self (by positivity)
    exact Evolution.abs_iterPartial_le_of_cnormOn hCX hnl
        (List.replicate _ 0 ++ List.replicate _ 1) (by simp) 0 h0
  have hyρ : ∀ i : Fin 2, |y i| ≤ ρ := fun i ↦
    ((Evolution.coord_sub_le y y i).2).trans (le_of_lt (mem_ball_zero_iff.1 hy))
  have hmon : ∀ p q : ℕ, 2 ≤ p + q → |Analysis.monom p q y| ≤ ρ ^ 2 := by
    intro p q hpq
    unfold Analysis.monom
    rw [abs_mul, abs_pow, abs_pow]
    calc |y 0| ^ p * |y 1| ^ q ≤ ρ ^ p * ρ ^ q :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hyρ 0) p)
            (pow_le_pow_left₀ (abs_nonneg _) (hyρ 1) q)
            (by positivity) (by positivity)
      _ = ρ ^ (p + q) := (pow_add _ _ _).symm
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1 hpq
  have hmon0 : ∀ p q : ℕ, 1 ≤ p + q → Analysis.monom p q 0 = 0 := by
    intro p q hpq; rw [Analysis.monom_zero, ite_eq_right]; omega
  have hfac : ∀ n : ℕ, ((n.factorial : ℝ))⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    have h := records_layer_kin_aux_two_pow_le n
    have hf : (0 : ℝ) < n.factorial := by positivity
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc ((n.factorial : ℝ))⁻¹ = 1 / n.factorial := (one_div _).symm
      _ ≤ 2 / 2 ^ n := by rw [div_le_div_iff₀ hf h2n]; linarith
      _ = 2 * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
  set c : Analysis.Idx M → ℝ :=
    fun ij ↦ G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ)) with hc
  have hXsum : X = fun x ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.1.1 ij.1.2 x := by
    rw [hXf, Analysis.D3_2_equiv_aux1 G]
  have hsm : ∀ ij ∈ (Finset.univ : Finset (Analysis.Idx M)), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ c ij * Analysis.monom ij.1.1 ij.1.2 x) :=
        fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hkey : ∀ (T : Analysis.Idx M → R2 → ℝ),
      (∀ ij, |T ij y - T ij 0| ≤
        8 * CX * ρ ^ 2 * ((1 / 2 : ℝ) ^ (ij.1.1 : ℕ) * (1 / 2 : ℝ) ^ (ij.1.2 : ℕ))) →
      |∑ ij : Analysis.Idx M, T ij y - ∑ ij : Analysis.Idx M, T ij 0| ≤ 32 * CX * ρ ^ 2 := by
    intro T hT
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ij : Analysis.Idx M, |T ij y - T ij 0|
        ≤ ∑ ij : Analysis.Idx M, 8 * CX * ρ ^ 2 *
          ((1 / 2 : ℝ) ^ (ij.1.1 : ℕ) * (1 / 2 : ℝ) ^ (ij.1.2 : ℕ)) :=
          Finset.sum_le_sum fun ij _ ↦ hT ij
      _ = 8 * CX * ρ ^ 2 * ∑ ij : Analysis.Idx M,
          ((1 / 2 : ℝ) ^ (ij.1.1 : ℕ) * (1 / 2 : ℝ) ^ (ij.1.2 : ℕ)) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * CX * ρ ^ 2 * 4 := by
          have := records_layer_kin_aux_idx_sum M; have : 0 ≤ 8 * CX * ρ ^ 2 := by positivity
          nlinarith [records_layer_kin_aux_idx_sum M]
      _ = 32 * CX * ρ ^ 2 := by ring
  have hcoef : ∀ ij : Analysis.Idx M, 3 ≤ (ij.1.1 : ℕ) + ij.1.2 →
      ∀ (u v : ℕ), u.factorial * v.factorial ≠ 0 →
      |G ij| / ((u.factorial : ℝ) * v.factorial) ≤
          CX * (4 * ((1 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ v)) := by
    intro ij hj u v _
    rw [div_eq_mul_inv, mul_inv]
    have h1 := hfac u
    have h2 := hfac v
    calc |G ij| * (((u.factorial : ℝ))⁻¹ * ((v.factorial : ℝ))⁻¹) ≤
          CX * ((2 * (1 / 2 : ℝ) ^ u) * (2 * (1 / 2 : ℝ) ^ v)) :=
          mul_le_mul (hbig ij hj) (mul_le_mul h1 h2 (by positivity) (by positivity))
            (by positivity) hCX
      _ = CX * (4 * ((1 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ v)) := by ring
  have hd0 : |pd 0 X y - pd 0 X 0| ≤ 32 * CX * ρ ^ 2 := by
    have hform : ∀ z, pd 0 X z = ∑ ij : Analysis.Idx M,
        c ij * ((ij.1.1 : ℕ).descFactorial 1 : ℝ) * Analysis.monom ((ij.1.1 : ℕ) - 1) ij.1.2 z := by
      intro z
      change iteratedPartialDeriv (List.replicate 1 0) X z = _
      rw [hXsum, Analysis.iterPartial_finset_sum _ _ hsm]
      simp only [Analysis.iterPartial_zero_monom]
    simp only [hform]
    refine hkey (fun ij z ↦ c ij * ((ij.1.1 : ℕ).descFactorial 1 : ℝ) *
        Analysis.monom ((ij.1.1 : ℕ) - 1) ij.1.2 z)
      fun ij ↦ ?_
    set a : ℕ := (ij.1.1 : ℕ) with ha
    set b : ℕ := (ij.1.2 : ℕ)
    have hnn : 0 ≤ 8 * CX * ρ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by positivity
    by_cases hz : a = 0 ∨ Even (a + b)
    · have h0 : c ij * (a.descFactorial 1 : ℝ) = 0 := by
        rcases hz with h | h
        · rw [h]; simp
        · simp [hc, heven ij h]
      simp only [h0, zero_mul, sub_self, abs_zero]; exact hnn
    rw [not_or] at hz
    obtain ⟨ha0, hodd⟩ := hz
    by_cases h3 : a + b < 3
    · have hab : a = 1 ∧ b = 0 := by
        rcases Nat.even_or_odd (a + b) with h | h
        · exact absurd h hodd
        · obtain ⟨k, hk⟩ := h; omega
      rw [hab.1, hab.2]
      simp only [Nat.descFactorial_succ, tsub_zero, Nat.descFactorial_zero, mul_one, Nat.cast_one,
          Analysis.monom, Fin.isValue, tsub_self, pow_zero, PiLp.zero_apply, sub_self, abs_zero,
          one_div, pow_one, inv_pos, Nat.ofNat_pos, mul_nonneg_iff_of_pos_right, ge_iff_le]
      positivity
    · push Not at h3
      rw [hmon0 _ _ (by omega), mul_zero, sub_zero, abs_mul, abs_mul, Nat.descFactorial_one]
      have hcij : |c ij| * |(a : ℝ)| = |G ij| / (((a - 1).factorial : ℝ) * b.factorial) := by
        simp only [hc, abs_div, Nat.abs_cast]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (a.factorial : ℝ) * b.factorial)]
        have ha' : (a.factorial : ℝ) = a * ((a - 1).factorial : ℝ) := by
          rw [← Nat.cast_mul]; congr 1
          rcases a with _ | a
          · exact absurd rfl ha0
          · simp [Nat.factorial_succ]
        rw [ha']
        have hane : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
        field_simp
      calc |c ij| * |(a : ℝ)| * |Analysis.monom (a - 1) b y| ≤
            |G ij| / (((a - 1).factorial : ℝ) * b.factorial) * ρ ^ 2 := by
            rw [hcij]
            gcongr
            exact hmon _ _ (by omega)
        _ ≤ CX * (4 * ((1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ b)) * ρ ^ 2 := by
            gcongr; exact hcoef ij h3 _ _ (by positivity)
        _ = 8 * CX * ρ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by
            have : (1 / 2 : ℝ) ^ (a - 1) = 2 * (1 / 2 : ℝ) ^ a := by
              rcases a with _ | a
              · exact absurd rfl ha0
              · simp [pow_succ]; ring
            rw [this]; ring
  have hd1 : |pd 1 X y - pd 1 X 0| ≤ 32 * CX * ρ ^ 2 := by
    have hform : ∀ z, pd 1 X z = ∑ ij : Analysis.Idx M,
        c ij * ((ij.1.2 : ℕ).descFactorial 1 : ℝ) * Analysis.monom ij.1.1 ((ij.1.2 : ℕ) - 1) z := by
      intro z
      change iteratedPartialDeriv (List.replicate 1 1) X z = _
      rw [hXsum, Analysis.iterPartial_finset_sum _ _ hsm]
      simp only [Analysis.iterPartial_one_monom]
    simp only [hform]
    refine hkey (fun ij z ↦ c ij * ((ij.1.2 : ℕ).descFactorial 1 : ℝ) *
        Analysis.monom ij.1.1 ((ij.1.2 : ℕ) - 1) z)
      fun ij ↦ ?_
    set a : ℕ := (ij.1.1 : ℕ)
    set b : ℕ := (ij.1.2 : ℕ) with hb
    have hnn : 0 ≤ 8 * CX * ρ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by positivity
    by_cases hz : b = 0 ∨ Even (a + b)
    · have h0 : c ij * (b.descFactorial 1 : ℝ) = 0 := by
        rcases hz with h | h
        · rw [h]; simp
        · simp [hc, heven ij h]
      simp only [h0, zero_mul, sub_self, abs_zero]; exact hnn
    rw [not_or] at hz
    obtain ⟨hb0, hodd⟩ := hz
    by_cases h3 : a + b < 3
    · have hab : a = 0 ∧ b = 1 := by
        rcases Nat.even_or_odd (a + b) with h | h
        · exact absurd h hodd
        · obtain ⟨k, hk⟩ := h; omega
      rw [hab.1, hab.2]
      simp only [Nat.descFactorial_succ, tsub_zero, Nat.descFactorial_zero, mul_one, Nat.cast_one,
          Analysis.monom, Fin.isValue, pow_zero, tsub_self, PiLp.zero_apply, sub_self, abs_zero,
          one_div, pow_one, one_mul, inv_pos, Nat.ofNat_pos, mul_nonneg_iff_of_pos_right, ge_iff_le]
      positivity
    · push Not at h3
      rw [hmon0 _ _ (by omega), mul_zero, sub_zero, abs_mul, abs_mul, Nat.descFactorial_one]
      have hcij : |c ij| * |(b : ℝ)| = |G ij| / ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) := by
        simp only [hc, abs_div, Nat.abs_cast]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (a.factorial : ℝ) * b.factorial)]
        have hb' : (b.factorial : ℝ) = b * ((b - 1).factorial : ℝ) := by
          rw [← Nat.cast_mul]; congr 1
          rcases b with _ | b
          · exact absurd rfl hb0
          · simp [Nat.factorial_succ]
        rw [hb']
        have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
        field_simp
      calc |c ij| * |(b : ℝ)| * |Analysis.monom a (b - 1) y| ≤
            |G ij| / ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) * ρ ^ 2 := by
            rw [hcij]
            gcongr
            exact hmon _ _ (by omega)
        _ ≤ CX * (4 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - 1))) * ρ ^ 2 := by
            gcongr; exact hcoef ij h3 _ _ (by positivity)
        _ = 8 * CX * ρ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by
            have : (1 / 2 : ℝ) ^ (b - 1) = 2 * (1 / 2 : ℝ) ^ b := by
              rcases b with _ | b
              · exact absurd rfl hb0
              · simp [pow_succ]; ring
            rw [this]; ring
  have hL : ‖fderiv ℝ X y - fderiv ℝ X 0‖ ≤ 64 * CX * ρ ^ 2 := by
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have e0 : (fderiv ℝ X y - fderiv ℝ X 0) (e 0) = pd 0 X y - pd 0 X 0 := rfl
    have e1 : (fderiv ℝ X y - fderiv ℝ X 0) (e 1) = pd 1 X y - pd 1 X 0 := rfl
    rw [e0, e1]; linarith
  have hrt : (7 / 10 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hlow : 1 / 2 ≤ ‖fderiv ℝ X y‖ := by
    have h0 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖fderiv ℝ X 0‖ := hX.grad_lower
    have htri := norm_sub_norm_le (fderiv ℝ X 0) (fderiv ℝ X y)
    rw [norm_sub_rev] at htri
    linarith
  have hgs : ‖fderiv ℝ X y‖ ^ 2 ≤ 2 * gradSq X y := by
    have h := BoussinesqBlowup.norm_le_abs_apply_e_add (fderiv ℝ X y)
    have hn := norm_nonneg (fderiv ℝ X y)
    have hsq : ‖fderiv ℝ X y‖ ^ 2 ≤ (|fderiv ℝ X y (e 0)| + |fderiv ℝ X y (e 1)|) ^ 2 :=
      pow_le_pow_left₀ hn h 2
    unfold gradSq pd
    nlinarith [sq_nonneg (|fderiv ℝ X y (e 0)| - |fderiv ℝ X y (e 1)|), sq_abs (fderiv ℝ X y (e 0)),
      sq_abs (fderiv ℝ X y (e 1))]
  nlinarith [hlow, hgs, norm_nonneg (fderiv ℝ X y)]

/-- Above the explicit threshold the radius `kinr0` lies in `(0, 1]` and satisfies
`64 CX kinr0^2 ≤ 1/5`. -/
private theorem records_layer_kin_aux_small (p : LayerParams) (K : S4Const) {κ : ℝ}
    {B : Background} {Nprev C : ℝ}
    (hG : GaugeHyp κ p B K Nprev C) (habs : AbsExplicit p.β C p.N) :
    0 < kinr0 p ∧ kinr0 p ≤ 1 ∧ 64 * K.CX * kinr0 p ^ 2 ≤ 1 / 5 := by
  set P := p.gauge C
  have hPg : gaugeP C p.N = P := rfl
  have hγg : gammaStarGauge C p.N = 10 * P := rfl
  have hP1 : 1 ≤ P := K.P_one.trans hG.P
  have hN0 : 0 < p.N := p.N_pos
  set u := p.N ^ (-p.β)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hN0 _
  have hu8 : 2 * u ≤ 0.026 := habs.abs8
  have hell : p.ell = u ^ 2 := by
    change p.N ^ (-(2 * p.β)) = (p.N ^ (-p.β)) ^ 2
    rw [show (-(2 * p.β)) = (-p.β) * 2 by ring, Real.rpow_mul hN0.le, Real.rpow_two]
  have h3β : p.N ^ (-(3 * p.β)) = u ^ 3 := by
    rw [show (-(3 * p.β)) = (-p.β) * (3 : ℕ) by push_cast; ring,
        Real.rpow_mul hN0.le, Real.rpow_natCast]
  have h2β : p.N ^ (-(2 * p.β)) = u ^ 2 := by cas
  have hm4 : 4 ≤ mmax p.β := by
    unfold mmax
    have : 2 ≤ (Jβ p.β + 1) * (2 * Jβ p.β + 2) := by nlinarith
    omega
  have hA := habs.abs3 4 hm4
  rw [hPg, hγg, h3β, h2β] at hA
  have hγ : p.gammaStar ≤ 10 * P := hG.gammaStar.trans (by linarith)
  have hγ0 : 0 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar; have := hG.psi0_pos; positivity
  have hγ4 : p.gammaStar ^ 4 ≤ (10 * P) ^ 4 := pow_le_pow_left₀ hγ0 hγ 4
  have hCX : K.CX ≤ P := hG.CX
  have hCX0 : 0 ≤ K.CX := K.CX_pos.le
  have eA : P * (10 * P) ^ 4 * P * u ^ 3 * P = P ^ 3 * ((10 * P) ^ 4 * u ^ 3) := by ring
  rw [eA] at hA
  have hP3 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
  have hk : K.CX * (10 * P) ^ 4 * u ^ 3 ≤ u ^ 2 := by nlinarith
  have hr : kinr0 p = 8 * p.gammaStar ^ 2 * u ^ 2 := by unfold kinr0; rw [hell]
  have hsq : kinr0 p ^ 2 ≤ 64 * u ^ 3 := by
    rw [hr]
    have h1 : (8 * p.gammaStar ^ 2 * u ^ 2) ^ 2 = 64 * p.gammaStar ^ 4 * u ^ 4 := by ring
    rw [h1]
    have h2 : p.gammaStar ^ 4 * u ^ 4 ≤ (10 * P) ^ 4 * u ^ 4 := by gcongr
    have h3 : (10 * P) ^ 4 * u ^ 3 ≤ u ^ 2 := by
      calc (10 * P) ^ 4 * u ^ 3 = 1 * ((10 * P) ^ 4 * u ^ 3) := by ring
        _ ≤ P ^ 3 * ((10 * P) ^ 4 * u ^ 3) := by gcongr; exact one_le_pow₀ hP1
        _ ≤ u ^ 2 := hA
    nlinarith [h2, h3, hu0]
  have hmain : 64 * K.CX * kinr0 p ^ 2 ≤ 1 / 5 := by
    rw [hr]
    have h1 : 64 * K.CX * (8 * p.gammaStar ^ 2 * u ^ 2) ^ 2 =
        4096 * (K.CX * p.gammaStar ^ 4 * u ^ 3) * u := by ring
    rw [h1]
    have h2 : K.CX * p.gammaStar ^ 4 * u ^ 3 ≤ K.CX * (10 * P) ^ 4 * u ^ 3 := by gcongr
    have h3 : K.CX * p.gammaStar ^ 4 * u ^ 3 ≤ u ^ 2 := h2.trans hk
    have hu' : u ≤ 0.013 := by linarith
    calc 4096 * (K.CX * p.gammaStar ^ 4 * u ^ 3) * u ≤ 4096 * u ^ 2 * u := by gcongr
      _ = 4096 * u ^ 3 := by ring
      _ ≤ 4096 * (0.013 : ℝ) ^ 3 := by gcongr
      _ ≤ 1 / 5 := by norm_num
  have hpos : 0 < kinr0 p := by
    rw [hr]; have := hG.psi0_pos; unfold LayerParams.gammaStar; positivity
  refine ⟨hpos, ?_, hmain⟩
  have : kinr0 p ^ 2 ≤ 1 := hsq.trans (by nlinarith)
  nlinarith [hpos]

/-- The kinematic records of a built layer: Jacobians and amplitude propagators invertible with
norms at most `γ⋆` and `kinR`, the phase gradient with `|∇X|^2 ≥ 1/8` on the disc of radius `kinr0`,
and a wave vector of length at least `1 / sqrt 2`. -/
theorem records_layer_kin {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    {Nprev C : ℝ} (hS : S4Hyp R p K) (hA : AmpBound p R) (hG : GaugeHyp κ p B K Nprev C)
    (habs : AbsExplicit p.β C p.N) :
    ∀ t ∈ Icc B.tIn B.τ,
      ‖R.Xt t‖ ≤ kinR p C ∧
      (∀ s ∈ Icc B.tIn B.τ, IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧
        ‖R.Phi t s‖ ≤ p.gammaStar ∧ ‖Ring.inverse (R.Phi t s)‖ ≤ p.gammaStar) ∧
      (IsUnit (R.Rhat t B.tIn) ∧ Ring.inverse (R.Rhat t B.tIn) = R.Rhat B.tIn t ∧
        ‖R.Rhat t B.tIn‖ ≤ kinR p C ∧ ‖Ring.inverse (R.Rhat t B.tIn)‖ ≤ kinR p C) ∧
      (∀ x ∈ ball (0 : R2) (kinr0 p), 1 / 8 ≤ gradSq (R.X t) x) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ := by
  intro t ht
  have h1 := Xt_le_gauge p R K hS hG t ht
  have h2 := records_layer_kin_aux_Phi p R K hS t ht
  obtain ⟨h3u, h3i, h3f, h3b⟩ := records_layer_kin_aux_Rhat p R K hS hA hG t ht
  have h5 := records_layer_kin_aux_xiN p R K hS t ht
  obtain ⟨hr0, hr1, hsm⟩ := records_layer_kin_aux_small p K hG habs
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have hℓ' : 0 < p.gammaStar * p.ell := by
    unfold LayerParams.gammaStar LayerParams.ell
    exact mul_pos (by positivity)
        (Real.rpow_pos_of_pos (by unfold LayerParams.N; exact Real.exp_pos _) _)
  have h4 := records_layer_kin_aux_nondeg (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell)
      (hS.phaseHX t ht)
    K.CX_pos.le hℓ' (kinr0 p) hr0 hr1 hsm
  refine ⟨h1.trans (le_max_left _ _), h2,
      ⟨h3u, h3i, h3f.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h3b.trans ((le_max_right _ _).trans (le_max_right _ _))⟩, h4, h5⟩

/-- On a matching recipe the tower's phase is the polynomial of the recipe, its jet is the recipe's
phase jet, and its one-time propagators are the recipe's. -/
theorem records_layer_kin_tower {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ) (s' : ℝ)
    (R : RecipeKin κ (T'.P m).M (T'.bg m s')) (hkin : T'.IsKinOn m s' R) :
    ∀ s'' ∈ Icc (T'.tIn m) s',
      (∀ x, T'.X m s'' x = Analysis.Poly.eval (R.Xt s'') x) ∧
      Analysis.jet (T'.P m).M (T'.X m s'') = R.Xt s'' ∧
      T'.Phi m s'' (T'.tIn m) = R.Phi s'' (T'.tIn m) ∧
      T'.Rhat m s'' (T'.tIn m) = R.Rhat s'' (T'.tIn m) := by
  intro s'' hs''
  have htin : T'.tIn m ∈ Icc (T'.tIn m) s' := ⟨le_rfl, hs''.1.trans hs''.2⟩
  have hX : ∀ x, T'.X m s'' x = Analysis.Poly.eval (R.Xt s'') x :=
    fun x ↦ (hkin.X_eq s'' hs'' x).symm
  refine ⟨hX, ?_, (hkin.Phi_eq _ htin _ hs'').symm, (hkin.Rhat_eq _ htin _ hs'').symm⟩
  rw [show T'.X m s'' = Analysis.Poly.eval (R.Xt s'') from funext hX]
  exact Analysis.D3_1_jet_eval _ _

/-- The amplitude generator `σ ampGen a b` of a layer has norm at most `4 gauge^3`. -/
private theorem records_layer_regData_aux_gen {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B)
    (K : S4Const) {Nprev C : ℝ} (hS : S4Hyp R p K) (hG : GaugeHyp κ p B K Nprev C) :
    ∀ τ ∈ Icc B.tIn B.τ, ‖B.sigma κ • ampGen (aCoef B R.Xt τ) (bCoef R.Xt τ)‖ ≤
      4 * p.gauge C ^ 3 := by
  have hg1 : 1 ≤ p.gauge C := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge C := zero_le_one.trans hg1
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have hGbd : ∀ τ ∈ Icc B.tIn B.τ, ‖B.G τ‖ ≤ 2 * K.P ^ 2 := by
    intro τ hτ
    have hTh := hS.taylorTh τ hτ 1 (by omega)
    have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
    have hb : 0 ≤ K.P ^ (1 + 1) := by have := K.P_one; positivity
    have hpd : ∀ i : Fin 2, |pd i (B.Th τ) 0| ≤ K.P ^ 2 := fun i ↦ by
      have := Evolution.abs_iterPartial_le_of_cnormOn hb hTh [i] (by simp) 0 h0
      exact this
    calc ‖B.G τ‖ ≤ |B.G τ 0| + |B.G τ 1| := (Evolution.Tower.tower_field_aux_vec (B.G τ)).2
      _ = |pd 0 (B.Th τ) 0| + |pd 1 (B.Th τ) 0| := by simp [Background.G, e]
      _ ≤ K.P ^ 2 + K.P ^ 2 := add_le_add (hpd 0) (hpd 1)
      _ = 2 * K.P ^ 2 := by ring
  intro τ hτ
  obtain ⟨hξlo, hξhi⟩ := hS.stretch τ hτ
  have hξpos : 0 < ‖xiN R.Xt τ‖ := lt_of_lt_of_le (by positivity) hξlo
  have hAf := hG.Aflat
  have ha : |aCoef B R.Xt τ| ≤ 2 * (2 * K.P ^ 2) := by
    unfold aCoef
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖xiN R.Xt τ‖),
        abs_of_nonneg (zero_le_one.trans hAf.1)]
    have hden : 0 < ‖xiN R.Xt τ‖ ^ 2 * B.Aflat := by have := hAf.1; positivity
    rw [div_le_iff₀ hden]
    have hξinv2 : 1 ≤ 2 * ‖xiN R.Xt τ‖ := by
      have hrt : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
      have h12 : (1 / 2 : ℝ) ≤ ‖xiN R.Xt τ‖ := hrt.trans hξlo
      calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ 2 * ‖xiN R.Xt τ‖ := by gcongr
    calc |inner ℝ (perp (xiN R.Xt τ)) (B.G τ)| ≤
          ‖perp (xiN R.Xt τ)‖ * ‖B.G τ‖ := abs_real_inner_le_norm _ _
      _ = ‖xiN R.Xt τ‖ * ‖B.G τ‖ := by rw [(Evolution.aFun_lipschitz_aux_perp _ 0).1]
      _ ≤ ‖xiN R.Xt τ‖ * (2 * K.P ^ 2) := by gcongr; exact hGbd τ hτ
      _ = ‖xiN R.Xt τ‖ * (2 * K.P ^ 2) * 1 * 1 := by ring
      _ ≤ ‖xiN R.Xt τ‖ * (2 * K.P ^ 2) * (2 * ‖xiN R.Xt τ‖) * B.Aflat := by gcongr; exact hAf.1
      _ = 2 * (2 * K.P ^ 2) * (‖xiN R.Xt τ‖ ^ 2 * B.Aflat) := by ring
  have hb : |bCoef R.Xt τ| ≤ 6.5 / p.psi0 := by
    unfold bCoef
    exact ((Evolution.coord_sub_le (xiN R.Xt τ) (xiN R.Xt τ) 0).2).trans hξhi
  have hσ : |B.sigma κ| ≤ p.gauge C := by
    unfold Background.sigma
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge C * p.gauge C) :=
          Real.sqrt_le_sqrt (mul_le_mul hG.kappa.2.1 hAf.2 (zero_le_one.trans hAf.1) hg0)
      _ = p.gauge C := Real.sqrt_mul_self hg0
  have hP : K.P ≤ p.gauge C := hG.P
  have hψg : 1 / p.psi0 ≤ p.gauge C / 10 := by
    have := hG.gammaStar; unfold LayerParams.gammaStar at this
    rw [div_le_div_iff₀ hψ (by norm_num)]; rw [div_le_iff₀ hψ] at this; linarith
  rw [norm_smul, Real.norm_eq_abs, ampGen_opNorm]
  have hmax : max |aCoef B R.Xt τ| |bCoef R.Xt τ| ≤ 4 * p.gauge C ^ 2 := by
    refine max_le (ha.trans ?_) (hb.trans ?_)
    · nlinarith [K.P_one]
    · calc 6.5 / p.psi0 = 6.5 * (1 / p.psi0) := by ring
        _ ≤ 6.5 * (p.gauge C / 10) := by gcongr
        _ ≤ 4 * p.gauge C ^ 2 := by nlinarith
  calc |B.sigma κ| * max |aCoef B R.Xt τ| |bCoef R.Xt τ| ≤ p.gauge C * (4 * p.gauge C ^ 2) :=
        mul_le_mul hσ hmax (le_max_of_le_left (abs_nonneg _)) hg0
    _ = 4 * p.gauge C ^ 3 := by ring

/-- A built layer supplies the regularity data `Evolution.RegData` of the recipe regularity with the
bounds `kinR`, `γ⋆`, `1/8` and `kinr0`. -/
theorem records_layer_regData {κ : ℝ} {B : Background} (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ p.M B)
    (K : S4Const) {Nprev C : ℝ} (hS : S4Hyp R p K) (hA : AmpBound p R)
    (hG : GaugeHyp κ p B K Nprev C)
    (hGl : S4GlobalHyp B p K) (habs : AbsExplicit p.β C p.N) :
    Evolution.RegData Pr p κ B R.kd B.τ (max (kinR p C) (p.gauge C ^ (p.M + 2))) p.gammaStar (1 / 8)
      (kinr0 p) := by
  set Rc : ℝ := max (kinR p C) (p.gauge C ^ (p.M + 2))
  have hwf := hS.wf
  have hg1 : 1 ≤ p.gauge C := K.P_one.trans hG.P
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hψ]; linarith [hG.psi0_le]
  have hell : 0 < p.ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hkin := records_layer_kin p R K hS hA hG habs
  have hDc := continuousOn_D B hwf
  have hprops := piece_smooth_auxProps R hwf hG.Aflat.1 (fun t ht ↦ (hS.stretch t ht).1)
  obtain ⟨hThF, hUF, hOmF, -, -, -, -⟩ := piece_smooth_auxBg hwf
  have hMle : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have hgen := records_layer_regData_aux_gen p R K hS hG
  have hRh := Evolution.linPropagator_opNorm_le _ B.tIn B.τ (4 * p.gauge C ^ 3) hgen R.Rhat R.prop
  have hkinR_exp : Real.exp (4 * p.gauge C ^ 4) ≤ Rc :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hrt : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hjcont : ∀ (f : ℝ → R2 → ℝ),
      (∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (f qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) →
      ∀ a b : ℕ, ContinuousOn (fun t ↦ Analysis.mixedPartial a b (f t) 0) (Icc B.tIn B.τ) := by
    intro f hf a b
    exact (hf _).comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, mem_univ _⟩)
  have hjbd : ∀ (f : R2 → ℝ) (k : ℕ), k ≤ p.M → Analysis.cnorm k f ≤
      ENNReal.ofReal (K.P ^ (k + 1)) →
      ∀ a b : ℕ, a + b = k → |Analysis.mixedPartial a b f 0| ≤ Rc := by
    intro f k hk hcn a b hab
    have hPk : 0 ≤ K.P ^ (k + 1) := by have := K.P_one; positivity
    have h1 := Analysis.abs_iterPartial_le_of_cnorm_le hPk hcn
        (List.replicate a 0 ++ List.replicate b 1)
      (by simp [hab]) 0
    refine h1.trans ?_
    calc K.P ^ (k + 1) ≤ p.gauge C ^ (k + 1) := pow_le_pow_left₀ (zero_le_one.trans K.P_one) hG.P _
      _ ≤ p.gauge C ^ (p.M + 2) := pow_le_pow_right₀ hg1 (by omega)
      _ ≤ Rc := le_max_right _ _
  exact
    { tIn_le := hwf.tIn_lt.le
      κ_pos := hG.kappa.1
      Aflat := hG.Aflat.1
      R_nonneg := le_max_of_le_right (by positivity)
      γ_one := hγ1
      c_pos := by norm_num
      radii := by cas
      Xt_cont := piece_smooth_auxXt R
      Xt_bd := fun t ht ↦ ((hkin t ht).1).trans (le_max_left _ _)
      Phi_cont := hprops.1
      Phi_bd := fun s hs t ht ↦ ((hkin s hs).2.1 t ht).2.2.1
      Phi_id := fun t ht ↦ R.flow.init t ht
      Phi_cocycle := fun s hs t ht u hu ↦
        linPropagator_cocycle (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow u hu t ht s hs
      Rhat_cont := hprops.2
      Rhat_bd := fun s hs t ht ↦ by
        refine (hRh t ht s hs).trans ((Real.exp_le_exp.2 ?_).trans hkinR_exp)
        have hspan : |s - t| ≤ p.gauge C := by
          rw [abs_sub_le_iff]; constructor <;>
              linarith [hs.1, hs.2, ht.1, ht.2, hS.eraLength, hG.Tera]
        calc 4 * p.gauge C ^ 3 * |s - t| ≤ 4 * p.gauge C ^ 3 * p.gauge C := by gcongr
          _ = 4 * p.gauge C ^ 4 := by ring
      nondeg := fun t ht x hx ↦ (hkin t ht).2.2.2.1 x hx
      xiN_bd := fun t ht ↦ hrt.trans (hkin t ht).2.2.2.2
      jTh_cont := fun a b _ ↦ hjcont B.Th hThF.2 a b
      jU_cont := fun i a b _ ↦ hjcont (fun t x ↦ B.U t x i) (hUF i).2 a b
      jOm_cont := fun a b _ ↦ hjcont B.Om hOmF.2 a b
      jets_bd := fun t ht a b hab ↦
        ⟨hjbd (B.Th t) (a + b) hab (hGl.thGlobal t ht (a + b) (hab.trans hMle)) a b rfl,
          fun i ↦ hjbd (fun x ↦ B.U t x i) (a + b) hab
            (hGl.uGlobal t ht i (a + b) (hab.trans hMle)) a b rfl,
          hjbd (B.Om t) (a + b) hab (hGl.omGlobal t ht (a + b) (hab.trans hMle)) a b rfl⟩ }

/-- The propagator of a bounded linear equation composed with its reverse is the identity. -/
private theorem child_kin_bounds_aux_inv (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, (Φ s t).comp (Φ t s) = ContinuousLinearMap.id ℝ R2 := by
  intro s hs t ht
  apply ContinuousLinearMap.ext
  intro y
  set D : ℝ → R2 := fun τ ↦ Φ τ s y - Φ τ t (Φ t s y) with hDdef
  have hDY : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt D (A τ (D τ)) (Icc t0 t1) τ := by
    intro τ hτ
    have h1 := (ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn s hs τ hτ)
    have h2 := (ContinuousLinearMap.apply ℝ R2 (Φ t s y)).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn t ht τ hτ)
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    simp [hDdef, map_sub]
  have hDt : D t = 0 := by simp [hDdef, hΦ.init t ht]
  have hb := Evolution.linODE_norm_le_exp_mul_norm A t0 t1 K hAK D hDY t ht s hs
  rw [hDt, norm_zero, mul_zero] at hb
  have hDs : D s = 0 := norm_le_zero_iff.1 hb
  have : Φ s s y - Φ s t (Φ t s y) = 0 := hDs
  rw [hΦ.init s hs, sub_eq_zero] at this
  simpa using this.symm

/-- The propagator of a bounded linear equation is invertible with inverse the reversed propagator.
-/
theorem child_kin_bounds_aux_unit (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ t ∈ Icc t0 t1, ∀ s ∈ Icc t0 t1, IsUnit (Φ t s) ∧ Ring.inverse (Φ t s) = Φ s t := by
  intro t ht s hs
  have h1 : (Φ t s).comp (Φ s t) = ContinuousLinearMap.id ℝ R2 :=
    child_kin_bounds_aux_inv A t0 t1 K hAK Φ hΦ t ht s hs
  have h2 : (Φ s t).comp (Φ t s) = ContinuousLinearMap.id ℝ R2 :=
    child_kin_bounds_aux_inv A t0 t1 K hAK Φ hΦ s hs t ht
  have hu : IsUnit (Φ t s) :=
    isUnit_iff_exists.2 ⟨Φ s t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hab : Φ t s * Φ s t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
  refine ⟨hu, ?_⟩
  calc Ring.inverse (Φ t s) = Ring.inverse (Φ t s) * (Φ t s * Φ s t) := by rw [hab, mul_one]
    _ = Φ s t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- A priori bounds on the kinematics of the child from the size `KD` of its background gradient and
the length of the era: the Jacobians and amplitude propagators and their inverses grow at most
exponentially in `KD Tlen`. -/
theorem child_kin_bounds {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (hM : 1 ≤ M)
    (hera : B.tIn ≤ B.τ) (KD Tlen : ℝ) (hKD : 0 ≤ KD) (hD : ∀ t ∈ Icc B.tIn B.τ, ‖B.D t‖ ≤ KD)
    (hlen : B.τ - B.tIn ≤ Tlen) (h0 : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0)
    (hd : ∀ t ∈ Icc B.tIn B.τ, DifferentiableAt ℝ (B.U t) 0) :
    (∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ,
      IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧
      ‖R.Phi t s‖ ≤ Real.exp (KD * Tlen)) ∧
    (∀ t ∈ Icc B.tIn B.τ,
      Real.exp (-(KD * Tlen)) * ‖xiN R.Xt B.tIn‖ ≤ ‖xiN R.Xt t‖ ∧
        ‖xiN R.Xt t‖ ≤ Real.exp (KD * Tlen) * ‖xiN R.Xt B.tIn‖) ∧
    (∀ (KG Kσ : ℝ), 0 ≤ KG → 0 ≤ Kσ → (∀ t ∈ Icc B.tIn B.τ, ‖B.G t‖ ≤ KG) → 1 ≤ B.Aflat →
      κ * B.Aflat ≤ Kσ ^ 2 →
      0 < ‖xiN R.Xt B.tIn‖ →
      ∀ t ∈ Icc B.tIn B.τ, IsUnit (R.Rhat t B.tIn) ∧ Ring.inverse (R.Rhat t B.tIn) =
        R.Rhat B.tIn t ∧
        ‖R.Rhat t B.tIn‖ ≤ Real.exp (Kσ * (KG * Real.exp (2 * (KD * Tlen)) / ‖xiN R.Xt B.tIn‖ +
          Real.exp (KD * Tlen) * ‖xiN R.Xt B.tIn‖) * Tlen) ∧
        ‖Ring.inverse (R.Rhat t B.tIn)‖ ≤
          Real.exp (Kσ * (KG * Real.exp (2 * (KD * Tlen)) / ‖xiN R.Xt B.tIn‖ +
          Real.exp (KD * Tlen) * ‖xiN R.Xt B.tIn‖) * Tlen)) := by
  have hunit := child_kin_bounds_aux_unit (fun t ↦ B.D t) B.tIn B.τ KD hD R.Phi R.flow
  have hgr := Evolution.linPropagator_opNorm_le (fun t ↦ B.D t) B.tIn B.τ KD hD R.Phi R.flow
  have hspan : ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, |t - s| ≤ Tlen := fun t ht s hs ↦ by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hPhi : ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ Real.exp (KD * Tlen) :=
    fun t ht s hs ↦
    (hgr s hs t ht).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan t ht s hs) hKD))
  have htin : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hera⟩
  set A' : ℝ → (R2 →L[ℝ] R2) :=
    fun τ ↦ -(ContinuousLinearMap.adjoint (B.D τ) : R2 →L[ℝ] R2) with hA'
  have hxiODE : ∀ τ ∈ Icc B.tIn B.τ,
      HasDerivWithinAt (fun s ↦ xiN R.Xt s) (A' τ (xiN R.Xt τ)) (Icc B.tIn B.τ) τ := by
    intro τ hτ
    have h := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 R.Xt R.phase.solves τ hτ
    rw [linField_jacobianAtZero_eq_neg_adjoint B τ (hd τ hτ)] at h
    refine h.congr_deriv ?_
    simp [hA', Layer.xiN]
  have hA'K : ∀ τ ∈ Icc B.tIn B.τ, ‖A' τ‖ ≤ KD := fun τ hτ ↦ by cas
  have hξgr := Evolution.linODE_norm_le_exp_mul_norm A' B.tIn B.τ KD hA'K
      (fun s ↦ xiN R.Xt s) hxiODE
  have hE1 : 0 < Real.exp (KD * Tlen) := Real.exp_pos _
  have hxi : ∀ t ∈ Icc B.tIn B.τ, Real.exp (-(KD * Tlen)) * ‖xiN R.Xt B.tIn‖ ≤ ‖xiN R.Xt t‖ ∧
      ‖xiN R.Xt t‖ ≤ Real.exp (KD * Tlen) * ‖xiN R.Xt B.tIn‖ := by
    intro t ht
    have hup := (hξgr B.tIn htin t ht).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan t ht B.tIn htin) hKD))
        (norm_nonneg _))
    have hlo := (hξgr t ht B.tIn htin).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan B.tIn htin t ht) hKD))
        (norm_nonneg _))
    refine ⟨?_, hup⟩
    rw [Real.exp_neg, inv_mul_le_iff₀ hE1]
    exact hlo
  refine ⟨fun t ht s hs ↦ ⟨(hunit t ht s hs).1, (hunit t ht s hs).2, hPhi t ht s hs⟩, hxi, ?_⟩
  intro KG Kσ hKG hKσ hGb hAf hσ hd0 t ht
  set Kab : ℝ := KG * Real.exp (2 * (KD * Tlen)) / ‖xiN R.Xt B.tIn‖ + Real.exp (KD * Tlen) *
      ‖xiN R.Xt B.tIn‖
  have hAgen : ∀ τ ∈ Icc B.tIn B.τ,
      ‖B.sigma κ • ampGen (aCoef B R.Xt τ) (bCoef R.Xt τ)‖ ≤ Kσ * Kab := by
    intro τ hτ
    obtain ⟨hξlo, hξhi⟩ := hxi τ hτ
    have hξpos : 0 < ‖xiN R.Xt τ‖ := lt_of_lt_of_le (by positivity) hξlo
    have hKT : 0 ≤ KD * Tlen := mul_nonneg hKD ((abs_nonneg _).trans (hspan t ht B.tIn htin))
    have hEone : 1 ≤ Real.exp (KD * Tlen) := Real.one_le_exp hKT
    have hq : ‖xiN R.Xt B.tIn‖ ≤ Real.exp (KD * Tlen) * ‖xiN R.Xt τ‖ := by
      have h := hξlo
      rw [Real.exp_neg, inv_mul_le_iff₀ hE1] at h
      exact h
    have ha : |aCoef B R.Xt τ| ≤ KG * Real.exp (2 * (KD * Tlen)) / ‖xiN R.Xt B.tIn‖ := by
      unfold aCoef
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖xiN R.Xt τ‖),
          abs_of_nonneg (zero_le_one.trans hAf)]
      have hden : 0 < ‖xiN R.Xt τ‖ ^ 2 * B.Aflat := by positivity
      rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hd0]
      calc |inner ℝ (perp (xiN R.Xt τ)) (B.G τ)| * ‖xiN R.Xt B.tIn‖
          ≤ (‖perp (xiN R.Xt τ)‖ * ‖B.G τ‖) * ‖xiN R.Xt B.tIn‖ := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = ‖xiN R.Xt τ‖ * ‖B.G τ‖ * ‖xiN R.Xt B.tIn‖ := by
          rw [(Evolution.aFun_lipschitz_aux_perp _ 0).1]
        _ ≤ ‖xiN R.Xt τ‖ * KG * (Real.exp (KD * Tlen) * ‖xiN R.Xt τ‖) := by gcongr; exact hGb τ hτ
        _ = KG * Real.exp (KD * Tlen) * ‖xiN R.Xt τ‖ ^ 2 * 1 * 1 := by ring
        _ ≤ KG * Real.exp (KD * Tlen) * ‖xiN R.Xt τ‖ ^ 2 * Real.exp (KD * Tlen) *
            B.Aflat := by gcongr
        _ = KG * Real.exp (2 * (KD * Tlen)) * (‖xiN R.Xt τ‖ ^ 2 * B.Aflat) := by
            rw [show 2 * (KD * Tlen) = KD * Tlen + KD * Tlen by ring, Real.exp_add]; ring
    have hb : |bCoef R.Xt τ| ≤ Real.exp (KD * Tlen) * ‖xiN R.Xt B.tIn‖ := by
      unfold bCoef
      exact ((Evolution.coord_sub_le (xiN R.Xt τ) (xiN R.Xt τ) 0).2).trans hξhi
    have hσ' : |B.sigma κ| ≤ Kσ := by
      unfold Background.sigma
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (Kσ ^ 2) := Real.sqrt_le_sqrt hσ
        _ = Kσ := Real.sqrt_sq hKσ
    rw [norm_smul, Real.norm_eq_abs, ampGen_opNorm]
    have hmax : max |aCoef B R.Xt τ| |bCoef R.Xt τ| ≤ Kab :=
      max_le (ha.trans (le_add_of_nonneg_right (by positivity)))
        (hb.trans (le_add_of_nonneg_left (by positivity)))
    exact mul_le_mul hσ' hmax (le_max_of_le_left (abs_nonneg _)) hKσ
  obtain ⟨hu, hinv⟩ := child_kin_bounds_aux_unit _ B.tIn B.τ (Kσ * Kab) hAgen R.Rhat R.prop
      t ht B.tIn htin
  have hgron := Evolution.linPropagator_opNorm_le _ B.tIn B.τ (Kσ * Kab) hAgen R.Rhat R.prop
  have hKab0 : 0 ≤ Kσ * Kab := by positivity
  have hb1 : ‖R.Rhat t B.tIn‖ ≤ Real.exp (Kσ * Kab * Tlen) :=
    (hgron B.tIn htin t ht).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan t ht B.tIn htin) hKab0))
  have hb2 : ‖R.Rhat B.tIn t‖ ≤ Real.exp (Kσ * Kab * Tlen) :=
    (hgron t ht B.tIn htin).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan B.tIn htin t ht) hKab0))
  exact ⟨hu, hinv, hb1, by rw [hinv]; exact hb2⟩

/-- The perpendicular of a differentiable path has the perpendicular derivative. -/
private theorem childC_deriv_bound_aux_perp {s : Set ℝ} {t : ℝ} {ξ : ℝ → R2} {ξ' : R2}
    (hξ : HasDerivWithinAt ξ ξ' s t) :
    HasDerivWithinAt (fun u ↦ perp (ξ u)) (perp ξ') s t := by
  have h0 : HasDerivWithinAt (fun u ↦ ξ u 0) (ξ' 0) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have h1 : HasDerivWithinAt (fun u ↦ ξ u 1) (ξ' 1) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivWithinAt t hξ
  change HasDerivWithinAt (fun u ↦ (-(ξ u 1)) • e 0 + (ξ u 0) • e 1)
      ((-(ξ' 1)) • e 0 + (ξ' 0) • e 1) s t
  exact (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))

/-- The child tilt `ψ0 ⟨ξ, η⟩ / ⟨ξ^⊥, η⟩` is differentiable with slope at most
`ψ0 (Kξ + Kη) (‖ξ‖ ‖η‖ / λ)(1 + ‖ξ‖ ‖η‖ / λ)` when the cross component stays above `λ > 0` and each
vector changes at relative rate at most `Kξ`, `Kη`. -/
theorem childC_deriv_bound {s : Set ℝ} {t : ℝ} {ξ η : ℝ → R2} {ξ' η' : R2} (ψ₀ lam Kξ Kη : ℝ)
    (hξ : HasDerivWithinAt ξ ξ' s t) (hη : HasDerivWithinAt η η' s t)
    (hlev : lam ≤ inner ℝ (perp (ξ t)) (η t)) (hlam : 0 < lam)
    (hξ' : ‖ξ'‖ ≤ Kξ * ‖ξ t‖) (hη' : ‖η'‖ ≤ Kη * ‖η t‖) (hψ : 0 ≤ ψ₀) :
    ∃ C' : ℝ, HasDerivWithinAt (fun u ↦
      ψ₀ * inner ℝ (ξ u) (η u) / inner ℝ (perp (ξ u)) (η u)) C' s t ∧
      |C'| ≤ ψ₀ * (Kξ + Kη) * (‖ξ t‖ * ‖η t‖ / lam) * (1 + ‖ξ t‖ * ‖η t‖ / lam) := by
  set N : ℝ → ℝ := fun u ↦ inner ℝ (ξ u) (η u) with hN
  set Dn : ℝ → ℝ := fun u ↦ inner ℝ (perp (ξ u)) (η u)
  set N' : ℝ := inner ℝ ξ' (η t) + inner ℝ (ξ t) η' with hN'
  set Dn' : ℝ := inner ℝ (perp ξ') (η t) + inner ℝ (perp (ξ t)) η' with hDn'
  have hNd : HasDerivWithinAt N N' s t :=
    (hξ.inner ℝ hη).congr_deriv (by rw [hN', add_comm])
  have hDd : HasDerivWithinAt Dn Dn' s t :=
    ((childC_deriv_bound_aux_perp hξ).inner ℝ hη).congr_deriv (by rw [hDn', add_comm])
  have hDpos : 0 < Dn t := hlam.trans_le hlev
  have hDne : Dn t ≠ 0 := ne_of_gt hDpos
  have hquot : HasDerivWithinAt (fun u ↦ ψ₀ * N u / Dn u)
      (ψ₀ * ((N' * Dn t - N t * Dn') / Dn t ^ 2)) s t := by
    have h := (hNd.div hDd hDne).const_mul ψ₀
    refine h.congr (fun u _ ↦ ?_) ?_ <;> simp [mul_div_assoc]
  refine ⟨ψ₀ * ((N' * Dn t - N t * Dn') / Dn t ^ 2), hquot, ?_⟩
  set P : ℝ := ‖ξ t‖ * ‖η t‖ with hP
  set S : ℝ := (Kξ + Kη) * P with hS
  have hP0 : 0 ≤ P := by positivity
  have hJ : ∀ v : R2, ‖perp v‖ = ‖v‖ := fun v ↦ (Evolution.aFun_lipschitz_aux_perp v 0).1
  have hNabs : |N t| ≤ P := by
    simp only [hN]; exact (abs_real_inner_le_norm _ _)
  have hN'abs : |N'| ≤ S := by
    calc |N'| ≤ |inner ℝ ξ' (η t)| + |inner ℝ (ξ t) η'| := abs_add_le _ _
      _ ≤ ‖ξ'‖ * ‖η t‖ + ‖ξ t‖ * ‖η'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ Kξ * ‖ξ t‖ * ‖η t‖ + ‖ξ t‖ * (Kη * ‖η t‖) := by gcongr
      _ = S := by simp only [hS, hP]; ring
  have hDn'abs : |Dn'| ≤ S := by
    calc |Dn'| ≤ |inner ℝ (perp ξ') (η t)| + |inner ℝ (perp (ξ t)) η'| := abs_add_le _ _
      _ ≤ ‖perp ξ'‖ * ‖η t‖ + ‖perp (ξ t)‖ * ‖η'‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = ‖ξ'‖ * ‖η t‖ + ‖ξ t‖ * ‖η'‖ := by rw [hJ, hJ]
      _ ≤ Kξ * ‖ξ t‖ * ‖η t‖ + ‖ξ t‖ * (Kη * ‖η t‖) := by gcongr
      _ = S := by simp only [hS, hP]; ring
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hN'abs
  have hnum : |N' * Dn t - N t * Dn'| ≤ S * Dn t + P * S := by
    calc |N' * Dn t - N t * Dn'| ≤ |N' * Dn t| + |N t * Dn'| := abs_sub _ _
      _ = |N'| * Dn t + |N t| * |Dn'| := by rw [abs_mul, abs_mul, abs_of_pos hDpos]
      _ ≤ S * Dn t + P * S := by gcongr
  have hD2 : 0 < Dn t ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg hψ, abs_div, abs_of_pos hD2]
  have hfrac : |N' * Dn t - N t * Dn'| / Dn t ^ 2 ≤ S / lam + P * S / lam ^ 2 := by
    rw [div_le_iff₀ hD2]
    have h1 : S * Dn t ≤ S / lam * Dn t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      calc S * Dn t * lam ≤ S * Dn t * Dn t := by gcongr
        _ = S * Dn t ^ 2 := by ring
    have h2 : P * S ≤ P * S / lam ^ 2 * Dn t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : lam ^ 2 ≤ Dn t ^ 2 := pow_le_pow_left₀ hlam.le hlev 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc |N' * Dn t - N t * Dn'| ≤ S * Dn t + P * S := hnum
      _ ≤ S / lam * Dn t ^ 2 + P * S / lam ^ 2 * Dn t ^ 2 := add_le_add h1 h2
      _ = (S / lam + P * S / lam ^ 2) * Dn t ^ 2 := by ring
  calc ψ₀ * (|N' * Dn t - N t * Dn'| / Dn t ^ 2) ≤ ψ₀ * (S / lam + P * S / lam ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac hψ
    _ = ψ₀ * (Kξ + Kη) * (P / lam) * (1 + P / lam) := by ring

/-- Truncated transport by a field whose jets up to order `M` are at most `KU` is a bounded operator
on phase jets, with norm at most `2 (M + 1)^2 (M!)^2 KU`. -/
theorem child_Xt_bound_aux_op (M : ℕ) (u : ℝ → R2 → R2) (t : ℝ) (KU : ℝ) (hKU0 : 0 ≤ KU)
    (hv : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ M → |Analysis.mixedPartial a b (fun x ↦ u t x q) 0| ≤ KU)
    (G : Analysis.Poly M) :
    ‖Analysis.truncField M M u t G‖ ≤ 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * ‖G‖ := by
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have hcoeff : ∀ c d : ℕ, |G.coeff c d| ≤ ‖G‖ := by
    intro c d
    unfold Analysis.Poly.coeff
    split_ifs with h
    · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm G _ :)
    · rw [abs_zero]; exact hG0
  have htj : ∀ (q : Fin 2) (a b : ℕ), |Analysis.truncJet M (u t) q a b| ≤ KU := by
    intro q a b
    unfold Analysis.truncJet Analysis.vjet
    split_ifs with h
    · exact hv q a b h
    · rw [abs_zero]; exact hKU0
  set CM : ℝ := (M.factorial : ℝ) ^ 2 * KU * ‖G‖ with hCM
  have hterm : ∀ (q : Fin 2) (i j a b : ℕ) (c d : ℕ), i ≤ M → j ≤ M →
      |Analysis.truncJet M (u t) q a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
        G.coeff c d / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤ CM := by
    intro q i j a b c d hi hj
    have hfa : (1 : ℝ) ≤ (Nat.factorial a : ℝ) * Nat.factorial b := by
      have h1 : 1 ≤ a.factorial * b.factorial := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast h1
    have hfd : (1 : ℝ) ≤ (Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b) := by
      have h1 : 1 ≤ (i - a).factorial * (j - b).factorial :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast h1
    have hF : (Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b) ≤
        (Nat.factorial i : ℝ) * Nat.factorial j := div_le_self (by positivity) hfa
    have hF0 : 0 ≤ (Nat.factorial i : ℝ) * Nat.factorial j /
        (Nat.factorial a * Nat.factorial b) := by positivity
    have hij : (Nat.factorial i : ℝ) * Nat.factorial j ≤ (M.factorial : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hi) (Nat.factorial_le hj)
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hF0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))]
    calc |Analysis.truncJet M (u t) q a b| *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          |G.coeff c d| / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))
        ≤ |Analysis.truncJet M (u t) q a b| *
              ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          |G.coeff c d| := div_le_self (by positivity) hfd
      _ ≤ KU * (M.factorial : ℝ) ^ 2 * ‖G‖ := by
          apply mul_le_mul (mul_le_mul (htj q a b) (hF.trans hij) hF0 hKU0)
              (hcoeff c d) (abs_nonneg _)
            (by positivity)
      _ = CM := by simp only [hCM]; ring
  have hsum : ∀ (q : Fin 2) (i j : ℕ) (f : ℕ → ℕ → ℕ × ℕ), i ≤ M → j ≤ M →
      |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        Analysis.truncJet M (u t) q a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          G.coeff (f a b).1 (f a b).2 / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
      ((M : ℝ) + 1) ^ 2 * CM := by
    intro q i j f hi hj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Finset.range (i + 1), |∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet M (u t) q a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            G.coeff (f a b).1 (f a b).2 / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))|
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ _ ∈ Finset.range (j + 1), CM := by
          refine Finset.sum_le_sum fun a _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          exact hterm q i j a b _ _ hi hj
      _ = ((i : ℝ) + 1) * (((j : ℝ) + 1) * CM) := by norm_num
      _ ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) * CM) := by
          have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
          have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
          gcongr
      _ = ((M : ℝ) + 1) ^ 2 * CM := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ij ↦ ?_
  have hi : (ij.1.1 : ℕ) ≤ M := by have := ij.2; omega
  have hj : (ij.1.2 : ℕ) ≤ M := by have := ij.2; omega
  rw [Real.norm_eq_abs]
  change |(-(∑ a ∈ Finset.range ((ij.1.1 : ℕ) + 1), ∑ b ∈ Finset.range ((ij.1.2 : ℕ) + 1),
      Analysis.truncJet M (u t) 0 a b *
        ((Nat.factorial (ij.1.1 : ℕ) : ℝ) * Nat.factorial (ij.1.2 : ℕ) /
          (Nat.factorial a * Nat.factorial b)) *
        G.coeff ((ij.1.1 : ℕ) - a + 1) ((ij.1.2 : ℕ) - b) /
          ((Nat.factorial ((ij.1.1 : ℕ) - a) : ℝ) * Nat.factorial ((ij.1.2 : ℕ) - b))) -
    (∑ a ∈ Finset.range ((ij.1.1 : ℕ) + 1), ∑ b ∈ Finset.range ((ij.1.2 : ℕ) + 1),
      Analysis.truncJet M (u t) 1 a b *
        ((Nat.factorial (ij.1.1 : ℕ) : ℝ) * Nat.factorial (ij.1.2 : ℕ) /
          (Nat.factorial a * Nat.factorial b)) *
        G.coeff ((ij.1.1 : ℕ) - a) ((ij.1.2 : ℕ) - b + 1) /
          ((Nat.factorial ((ij.1.1 : ℕ) - a) : ℝ) * Nat.factorial ((ij.1.2 : ℕ) - b))))| ≤ _
  have h1 := hsum 0 (ij.1.1 : ℕ)
      (ij.1.2 : ℕ) (fun a b ↦ ((ij.1.1 : ℕ) - a + 1, (ij.1.2 : ℕ) - b)) hi hj
  have h2 := hsum 1 (ij.1.1 : ℕ)
      (ij.1.2 : ℕ) (fun a b ↦ ((ij.1.1 : ℕ) - a, (ij.1.2 : ℕ) - b + 1)) hi hj
  calc _ ≤ ((M : ℝ) + 1) ^ 2 * CM + ((M : ℝ) + 1) ^ 2 * CM := by
        refine (abs_sub _ _).trans (add_le_add ?_ h2)
        rw [abs_neg]; exact h1
    _ = 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * ‖G‖ := by simp only [hCM]; ring

/-- Gronwall bound on the child's phase jet: it grows at most by `exp (2 (M + 1)^2 (M!)^2 KU Tlen)`.
-/
theorem child_Xt_bound {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (KU Tlen : ℝ)
    (hKU0 : 0 ≤ KU)
    (hKU : ∀ t ∈ Icc B.tIn B.τ, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ M →
      |Analysis.mixedPartial a b (fun x ↦ B.U t x q) 0| ≤ KU)
    (hlen : B.τ - B.tIn ≤ Tlen) :
    ∀ t ∈ Icc B.tIn B.τ,
      ‖R.Xt t‖ ≤ Real.exp (2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * Tlen) *
          ‖R.Xt B.tIn‖ := by
  intro t ht
  set Kop : ℝ := 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU with hKop
  have hKop0 : 0 ≤ Kop := by positivity
  have hcont : ContinuousOn R.Xt (Icc B.tIn B.τ) :=
    fun s hs ↦ (R.phase.solves s hs).continuousWithinAt
  have hder : ∀ x ∈ Ico B.tIn B.τ,
      HasDerivWithinAt R.Xt (Analysis.truncField M M B.U x (R.Xt x)) (Ici x) x := by
    intro x hx
    have h := R.phase.solves x ⟨hx.1, hx.2.le⟩
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
  have hbound : ∀ x ∈ Ico B.tIn B.τ, ‖Analysis.truncField M M B.U x (R.Xt x)‖ ≤
      Kop * ‖R.Xt x‖ + 0 := by
    intro x hx
    rw [add_zero]
    exact child_Xt_bound_aux_op M B.U x KU hKU0 (hKU x ⟨hx.1, hx.2.le⟩) (R.Xt x)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder le_rfl hbound t ht
  rw [gronwallBound_ε0] at hg
  refine hg.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc Kop * (t - B.tIn) ≤ Kop * Tlen := by cas
    _ = 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * Tlen := by simp only [hKop]

/-- The child's tilt computed from any gradient size between `0.81` and `1` times `Aflat k` is at
most `1/100`. -/
theorem stepFacts_suppliers_aux_psiHi {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hSR : T.StateRed k)
    (c : ℝ) (hc9 : 0.81 ≤ c) (hc1 : c ≤ 1) :
    T.steerSched (k + 1) * (κ * (c * T.Aflat k)) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hApos : ∀ i, i ≤ k → 0 < T.Aflat i := hSR.Aflat_pos
  have hA0 : T.Aflat 0 = T.base.A0 := by
    have hΘ : T.Theta 0 (T.t 0) = T.base.Theta0 := by simp [TowerData.Theta]
    have hN : T.N 0 = T.base.N0 := by simp [TowerData.N]
    have hξ : ‖T.xiN 0 (T.t 0)‖ = 1 := by
      have h1 : T.xiN 0 (T.t 0) = frameE2 (T.ψ (T.t 0)) := by simp [TowerData.xiN]
      rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hc : frameE2 (T.ψ (T.t 0)) 0 = -Real.sin (T.ψ (T.t 0)) ∧ frameE2 (T.ψ (T.t 0)) 1 =
          Real.cos (T.ψ (T.t 0)) := by
        constructor <;> simp [frameE2, e]
      rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          Real.sin_sq_add_cos_sq, Real.sqrt_one]
    change |T.Theta 0 (T.t 0)| * ‖T.N 0 • T.xiN 0 (T.t 0)‖ = T.base.A0
    have hN0 : T.base.N0 ≠ 0 := T.base.N0_pos.ne'
    rw [hΘ, hN, norm_smul, hξ, mul_one, BaseParams.Theta0, abs_neg, abs_div,
        abs_of_pos T.base.N0_pos,
      Real.norm_of_nonneg T.base.N0_pos.le, abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge)]
    field_simp
  have hstep : ∀ n, n + 1 ≤ k → T.Aflat n ≤ T.Aflat (n + 1) := by
    intro n hn
    have hρ := hSR.S7_rho (n + 1) (by omega) hn
    unfold TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ (hApos n (by omega))] at hρ
    nlinarith [hApos n (by omega)]
  have hmono : ∀ i, i ≤ k → T.Aflat 0 ≤ T.Aflat i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n hi)
  have hκA : (1e5 : ℝ) ≤ κ * T.Aflat k := by
    have h := hmono k le_rfl; rw [hA0] at h
    exact hSR.S7_base.trans (mul_le_mul_of_nonneg_left h hκ.le)
  have hc0 : 0 < c := by linarith
  set a : ℝ := κ * (c * T.Aflat k) with ha
  have ha_ge : (8.1e4 : ℝ) ≤ a := by rw [ha]; nlinarith [hApos k le_rfl, hκ]
  have ha0 : 0 < a := by linarith
  have hcube : a ^ (-(1 / 3 : ℝ)) ≤ 1 / 40 := by
    rw [Real.rpow_neg ha0.le]
    have h2 : (40 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      have h40 : (40 : ℝ) = ((64000 : ℝ)) ^ (1 / 3 : ℝ) := by norm_num
      rw [h40]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using h2
  unfold TowerData.steerSched Schedule.steerR
  split
  · have hs : (1.4 : ℝ) ≤ Real.sqrt 2 := by cega
    have hθ : 0.45 / Real.sqrt 2 ≤ (0.33 : ℝ) := by cega
    calc 0.45 / Real.sqrt 2 * a ^ (-(1 / 3 : ℝ)) ≤ 0.33 * (1 / 40) :=
        mul_le_mul hθ hcube (Real.rpow_nonneg ha0.le _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · rw [Nat.add_sub_cancel]
    have hfrak : T.frakA k = κ * T.Aflat k := rfl
    have hκA0 : 0 < κ * T.Aflat k := mul_pos hκ (hApos k le_rfl)
    have hρ : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
    have hρ0 : 0 < T.rho k := by linarith
    have hsplit : a ^ (-(1 / 3 : ℝ)) = (κ * T.Aflat k) ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [ha, show κ * (c * T.Aflat k) = (κ * T.Aflat k) * c by ring, Real.mul_rpow hκA0.le hc0.le]
    have hcancel : (κ * T.Aflat k) ^ (1 / 3 : ℝ) * (κ * T.Aflat k) ^ (-(1 / 3 : ℝ)) = 1 := by cas
    have hcpow : c ^ (-(1 / 3 : ℝ)) ≤ 2 := by cega
    have hρpow : T.rho k ^ (-(1 / 2 : ℝ)) ≤ 1e-5 := by
      rw [Real.rpow_neg hρ0.le, ← Real.sqrt_eq_rpow,
          inv_le_comm₀ (Real.sqrt_pos.2 hρ0) (by norm_num)]
      have : Real.sqrt 1e10 = (1e5 : ℝ) := by norm_num
      rw [show ((1e-5 : ℝ))⁻¹ = 1e5 by norm_num, ← this]
      exact Real.sqrt_le_sqrt hρ
    rw [hfrak, hsplit]
    have hre : 55.2 * (κ * T.Aflat k) ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) *
        ((κ * T.Aflat k) ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) =
        55.2 * ((κ * T.Aflat k) ^ (1 / 3 : ℝ) * (κ * T.Aflat k) ^ (-(1 / 3 : ℝ))) *
          (c ^ (-(1 / 3 : ℝ)) * T.rho k ^ (-(1 / 2 : ℝ))) := by ring
    rw [hre, hcancel, mul_one]
    have hprod : c ^ (-(1 / 3 : ℝ)) * T.rho k ^ (-(1 / 2 : ℝ)) ≤ 2 * 1e-5 :=
      mul_le_mul hcpow hρpow (Real.rpow_nonneg hρ0.le _) (by norm_num)
    nlinarith [hprod, mul_nonneg (Real.rpow_nonneg hc0.le (-(1/3 : ℝ)))
        (Real.rpow_nonneg hρ0.le (-(1/2 : ℝ)))]

/-- The child's tilt computed from `e^(-1e-6) Aflat k` is at most `1/100`. -/
theorem stepFacts_suppliers_aux_psiHi_exp {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hSR : T.StateRed k)
    : T.steerSched (k + 1) * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) ^
      (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  exact stepFacts_suppliers_aux_psiHi T k hk hSR _
      (by have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith) (Real.exp_le_one_iff.2 (by norm_num))

/-- A bound on the initial slope `σv` of the over-tilt at the crossing from bounds on the child tilt
and its derivative. -/
theorem stepFacts_suppliers_aux_slope_core {C : ℝ → ℝ} {t₀ ϖ ψ₀ sv σv C' KC Cmax : ℝ}
    (hϖ : 0 < ϖ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hKC : 0 ≤ KC) (hCmax : 0 ≤ Cmax)
    (hC : HasDerivWithinAt C C' (Set.Iic (t₀ + sv / ϖ)) (t₀ + sv / ϖ)) (hC' : |C'| ≤ KC)
    (hCval : |C (t₀ + sv / ϖ)| ≤ Cmax)
    (hβ : HasDerivWithinAt (fun s ↦
      overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ))) σv (Set.Iic sv) sv) :
    |σv| ≤ KC / ϖ * (4 / 3) + Cmax * (Real.exp (-4) / flatZ) * 2 := by
  set p : ℝ := flatStep sv with hp
  set d : ℝ := deriv flatStep sv with hd
  have hp01 : 0 ≤ p ∧ p ≤ 1 := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hd0 : 0 ≤ d := ReducedSystem.flatStep_monotone.2 sv
  have hd1 : d ≤ Real.exp (-4) / flatZ := ReducedSystem.flatStep_deriv_le sv
  have hu0 : 0 ≤ ψ₀ * p := mul_nonneg hψ.le hp01.1
  have hu1 : ψ₀ * p ≤ 1 / 100 := by nlinarith [hp01.2]
  have hcos : (3 / 4 : ℝ) ≤ Real.cos (ψ₀ * p) := by cas
  have hcos0 : 0 < Real.cos (ψ₀ * p) := by linarith
  have hsin0 : 0 ≤ Real.sin (ψ₀ * p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
  have hsin1 : Real.sin (ψ₀ * p) ≤ ψ₀ * p := Real.sin_le hu0
  have htan : Real.tan (ψ₀ * p) = Real.sin (ψ₀ * p) / Real.cos (ψ₀ * p) := Real.tan_eq_sin_div_cos _
  have htan0 : 0 ≤ Real.tan (ψ₀ * p) := by rw [htan]; exact div_nonneg hsin0 hcos0.le
  have htan1 : Real.tan (ψ₀ * p) / ψ₀ ≤ 4 / 3 := by
    rw [div_le_iff₀ hψ, htan, div_le_iff₀ hcos0]
    nlinarith [hp01.2]
  have hsec : 1 / Real.cos (ψ₀ * p) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ha : HasDerivWithinAt (fun s : ℝ ↦ t₀ + s / ϖ) (1 / ϖ) (Set.Iic sv) sv := by cas
  have hmaps : Set.MapsTo (fun s : ℝ ↦ t₀ + s / ϖ) (Set.Iic sv) (Set.Iic (t₀ + sv / ϖ)) := by
    intro s hs
    change t₀ + s / ϖ ≤ t₀ + sv / ϖ
    have := div_le_div_of_nonneg_right (show s ≤ sv from hs) hϖ.le
    linarith
  have hCa : HasDerivWithinAt (fun s : ℝ ↦ C (t₀ + s / ϖ)) (C' * (1 / ϖ)) (Set.Iic sv) sv :=
    hC.comp sv ha hmaps
  have hfs : HasDerivAt flatStep d sv := by
    rw [hd]; exact ((ReducedSystem.flatStep_contDiff.differentiable (by simp)) sv).hasDerivAt
  have htanD : HasDerivAt (fun s : ℝ ↦ Real.tan (ψ₀ * flatStep s))
      (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d)) sv := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ψ₀ * flatStep s) (ψ₀ * d) sv := hfs.const_mul ψ₀
    exact (Real.hasDerivAt_tan hcos0.ne').comp sv h1
  have hmine : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ)))
      ((C' * (1 / ϖ) * Real.tan (ψ₀ * flatStep sv) +
        C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀) (Set.Iic sv) sv := by
    have hfun : (fun s ↦ overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ))) =
        fun s ↦ C (t₀ + s / ϖ) * Real.tan (ψ₀ * flatStep s) / ψ₀ := by rfl
    rw [hfun]
    exact (hCa.mul htanD.hasDerivWithinAt).div_const ψ₀
  have huniq : σv = (C' * (1 / ϖ) * Real.tan (ψ₀ * flatStep sv) +
      C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀ :=
    (uniqueDiffOn_Iic sv sv Set.self_mem_Iic).eq_deriv _ hβ hmine
  rw [huniq, ← hp]
  have e1 :
      (C' * (1 / ϖ) * Real.tan (ψ₀ * p) +
        C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀ =
      C' / ϖ * (Real.tan (ψ₀ * p) / ψ₀) + C (t₀ + sv / ϖ) * d * (1 / Real.cos (ψ₀ * p) ^ 2) := by
    grind
  rw [e1]
  have hA : |C' / ϖ * (Real.tan (ψ₀ * p) / ψ₀)| ≤ KC / ϖ * (4 / 3) := by
    rw [abs_mul, abs_div, abs_of_pos hϖ, abs_of_nonneg (div_nonneg htan0 hψ.le)]
    exact mul_le_mul (div_le_div_of_nonneg_right hC' hϖ.le) htan1 (div_nonneg htan0 hψ.le)
        (div_nonneg hKC hϖ.le)
  have hB : |C (t₀ + sv / ϖ) * d * (1 / Real.cos (ψ₀ * p) ^ 2)| ≤
      Cmax * (Real.exp (-4) / flatZ) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.cos (ψ₀ * p) ^ 2)]
    exact mul_le_mul (mul_le_mul hCval hd1 hd0 hCmax) hsec (by positivity)
      (mul_nonneg hCmax (div_nonneg (Real.exp_pos _).le ReducedSystem.flatZ_pos.le))
  exact (abs_add_le _ _).trans (add_le_add hA hB)

/-- A tower that agrees with `T` up to stage `k` has the same times, parameters, frequencies, flat
values, rates and jet errors for the layers up to `k`. -/
theorem stepFacts_suppliers_aux_agree_all {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) (Cε : ℝ → ℝ) :
    ∀ i, i ≤ k → T'.t i = T.t i ∧ T'.P i = T.P i ∧ T'.N i = T.N i ∧ T'.Aflat i = T.Aflat i ∧
      T'.sigmaFlat i = T.sigmaFlat i ∧ T'.epsJ Cε i = T.epsJ Cε i := by
  intro i hi
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hA.times m hm).1
  have hP : T'.P i = T.P i := (hA.params i hi).1
  have hN : ∀ j, j ≤ k → T'.N j = T.N j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · simp [TowerData.N, h0, hA.base]
    · simp [TowerData.N, hpos.ne', (hA.params j hj).1]
  have htIn : T'.tIn i = T.tIn i := ht (i - 1) (by omega)
  have htIn_le : T.tIn i ≤ T.t k := hmonoT (i - 1) k (by omega) le_rfl
  have hti_le : T.t i ≤ T.t k := hmonoT i k hi le_rfl
  have hX : T'.X i (T.t i) = T.X i (T.t i) := (hA.fields i hi (T.t i) hti_le).2.2.2
  have hxiN : T'.xiN i (T.t i) = T.xiN i (T.t i) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [TowerData.xiN, hA.control (T.t 0) hti_le]
    · simp [TowerData.xiN, hpos.ne', hX]
  have hRhat : T'.Rhat i (T.t i) (T.tIn i) = T.Rhat i (T.t i) (T.tIn i) :=
    (hA.kin i hi (T.tIn i) htIn_le (T.t i) hti_le).2
  have hΘ : T'.Theta i (T.t i) = T.Theta i (T.t i) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [TowerData.Theta, hA.base]
    · have hgrowth : T'.growth i (T.t i) = T.growth i (T.t i) := by
        change T'.Rhat i (T.t i) (T'.tIn i) (e 0) 0 = T.Rhat i (T.t i) (T.tIn i) (e 0) 0
        rw [htIn, hRhat]
      have hramp : T'.ramp i (T.t i) = T.ramp i (T.t i) := by
        change Pr.wb (T'.N (i - 1) * (T.t i - T'.tIn i)) = Pr.wb (T.N (i - 1) * (T.t i - T.tIn i))
        rw [hN (i - 1) (by omega), htIn]
      simp [TowerData.Theta, hpos.ne', hP, hgrowth, hramp]
  have hAflat : T'.Aflat i = T.Aflat i := by
    change T'.Agrad i (T'.t i) = T.Agrad i (T.t i)
    rw [ht i hi]
    change |T'.Theta i (T.t i)| * ‖T'.N i • T'.xiN i (T.t i)‖ =
        |T.Theta i (T.t i)| * ‖T.N i • T.xiN i (T.t i)‖
    rw [hΘ, hN i hi, hxiN]
  refine ⟨ht i hi, hP, hN i hi, hAflat, by unfold TowerData.sigmaFlat; rw [hAflat], ?_⟩
  unfold TowerData.epsJ TowerData.gaugeJ
  rw [hN i hi, hP]

end Tower
end BoussinesqBlowup
