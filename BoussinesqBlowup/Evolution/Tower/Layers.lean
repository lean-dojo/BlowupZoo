/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Layer.Regularity.RecipeRegPieces
import BoussinesqBlowup.Layer.Regularity.RawCongr
public import BoussinesqBlowup.TowerData.Base
public import BoussinesqBlowup.Kit.Volterra
import BoussinesqBlowup.TowerEstimates.Reduced
import PDE.FDeriv.PartialDeriv
import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv.Energy
import CAS.CEGA
import BoussinesqBlowup.Lit.PotentialTheory
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The tower state and its layers

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `steeringProfile_core_jets`: On the disc of radius `2` the stirrer profile has `∇^⊥H (x) = x^⊥`
  and `ΔH = 2`, so its jets at the origin are linear and constant.
* `tower_layers_reg_aux_regMono`: The regularity data stay valid with a larger bound `R`.
* `tower_layers_reg_aux_kin`: Two-time propagators rebuilt from a continuous invertible family are
  continuous, bounded by `γ^2`, and satisfy the cocycle law.
* `tower_layers_reg_aux_sumApply`: A coordinate of a finite sum of vectors.
* `tower_layers_reg_aux_innerFrame`: `⟨N e₂'(a), x⟩` in coordinates.
* `tower_layers_lip_aux_opNorm2`: A matrix norm is at most the sum of its entries.
* `tower_layers_lip_aux_kinLip`: Two-time propagators rebuilt from close invertible families are
  close, up to `γ^3 + γ`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

variable (κ : ℝ) (Pr : Profiles)

/-- On the disc of radius `2` the stirrer profile has `∇^⊥H (x) = x^⊥` and `ΔH = 2`, so its jets at
the origin are linear and constant. -/
theorem steeringProfile_core_jets :
    (∀ x ∈ ball (0 : R2) 2, perpGrad Pr.H x = perp x ∧ lap Pr.H x = 2) ∧
    (∀ v : R2, fderiv ℝ (perpGrad Pr.H) 0 v = perp v) ∧
    (∀ (i : Fin 2) (a b : ℕ), a + b ≠ 1 →
      Analysis.mixedPartial a b (fun x ↦ perpGrad Pr.H x i) 0 = 0) ∧
    (∀ (a b : ℕ), a + b ≠ 0 → Analysis.mixedPartial a b (fun x ↦ lap Pr.H x) 0 = 0) := by
  obtain ⟨-, -, hcore, hj⟩ := steering_invisible_aux_jets Pr
  have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
  obtain ⟨Lp, hLp⟩ : ∃ Lp : R2 →L[ℝ] R2, Lp =
      -((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)) +
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := ⟨_, rfl⟩
  have hLapply : ∀ x : R2, Lp x = perp x := fun x ↦ by
    rw [hLp]; simp [perp]
  have hL : (fun x : R2 ↦ perp x) = fun x ↦ Lp x := funext fun x ↦ (hLapply x).symm
  have hperp : HasFDerivAt (fun x : R2 ↦ perp x) Lp 0 := by rw [hL]; exact Lp.hasFDerivAt
  have hev : (fun x ↦ perpGrad Pr.H x) =ᶠ[𝓝 0] fun x ↦ perp x :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun y hy ↦ (hcore y hy).1
  refine ⟨hcore, fun v ↦ ?_, hj⟩
  rw [show perpGrad Pr.H = fun x ↦ perpGrad Pr.H x from rfl, hev.fderiv_eq, hperp.fderiv]
  exact hLapply v

/-- The regularity data stay valid with a larger bound `R`. -/
theorem tower_layers_reg_aux_regMono {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M} {τ R R' γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (hR : R ≤ R') :
    RegData Pr p κ B D τ R' γ c r₀ where
  tIn_le := h.tIn_le
  κ_pos := h.κ_pos
  Aflat := h.Aflat
  R_nonneg := h.R_nonneg.trans hR
  γ_one := h.γ_one
  c_pos := h.c_pos
  radii := h.radii
  Xt_cont := h.Xt_cont
  Xt_bd := fun t ht ↦ (h.Xt_bd t ht).trans hR
  Phi_cont := h.Phi_cont
  Phi_bd := h.Phi_bd
  Phi_id := h.Phi_id
  Phi_cocycle := h.Phi_cocycle
  Rhat_cont := h.Rhat_cont
  Rhat_bd := fun s hs t ht ↦ (h.Rhat_bd s hs t ht).trans hR
  nondeg := h.nondeg
  xiN_bd := h.xiN_bd
  jTh_cont := h.jTh_cont
  jU_cont := h.jU_cont
  jOm_cont := h.jOm_cont
  jets_bd := fun t ht a b hab ↦
    ⟨(h.jets_bd t ht a b hab).1.trans hR, fun i ↦ ((h.jets_bd t ht a b hab).2.1 i).trans hR,
      (h.jets_bd t ht a b hab).2.2.trans hR⟩

/-- Two-time propagators rebuilt from a continuous invertible family are continuous, bounded by
`γ^2`, and satisfy the cocycle law. -/
theorem tower_layers_reg_aux_kin (Y : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ) (γ : ℝ) (hY : ContinuousOn Y I)
    (hU : ∀ t ∈ I, IsUnit (Y t)) (hb : ∀ t ∈ I, ‖Y t‖ ≤ γ)
    (hbi : ∀ t ∈ I, ‖Ring.inverse (Y t)‖ ≤ γ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (I ×ˢ I) ∧
    (∀ s ∈ I, ∀ t ∈ I, ‖(Y s).comp (Ring.inverse (Y t))‖ ≤ γ * γ) ∧
    (∀ t ∈ I, (Y t).comp (Ring.inverse (Y t)) = ContinuousLinearMap.id ℝ R2) ∧
    (∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I,
      ((Y s).comp (Ring.inverse (Y t))).comp ((Y t).comp (Ring.inverse (Y u))) =
      (Y s).comp (Ring.inverse (Y u))) := by
  refine ⟨?_, fun s hs t ht ↦ ?_, fun t ht ↦ ?_, fun s _ t ht u _ ↦ ?_⟩
  · have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ Y z.1) (I ×ˢ I) := hY.comp continuousOn_fst
        fun z hz ↦ hz.1
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (I ×ˢ I) :=
      inverse_continuousOn.comp (hY.comp continuousOn_snd fun z hz ↦ hz.2) fun z hz ↦ hU z.2 hz.2
    exact h1.clm_comp h2
  · have hγ : 0 ≤ γ := (norm_nonneg _).trans (hb t ht)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hb s hs) (hbi t ht) (norm_nonneg _) hγ)
  · rw [← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ (hU t ht)]; rfl
  · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, mul_assoc, ← mul_assoc (Ring.inverse (Y t)),
        Ring.inverse_mul_cancel _ (hU t ht),
      one_mul]

/-- A coordinate of a finite sum of vectors. -/
theorem tower_layers_reg_aux_sumApply (s : Finset ℕ) (v : ℕ → R2) (q : Fin 2) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by norm_num

/-- `⟨N e₂'(a), x⟩` in coordinates. -/
theorem tower_layers_reg_aux_innerFrame (N a : ℝ) (x : R2) :
    inner ℝ (N • frameE2 a) x = N * (-Real.sin a * x 0 + Real.cos a * x 1) := by
  simp [frameE2, e, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left]
  ring

/-- A matrix norm is at most the sum of its entries. -/
theorem tower_layers_lip_aux_opNorm2 (L : R2 →L[ℝ] R2) :
    ‖L‖ ≤ ∑ j : Fin 2, ∑ q : Fin 2, |L (e j) q| :=
  L.norm_le_sum_norm_apply_single.trans (Finset.sum_le_sum fun j _ ↦
    PiLp.norm_le_sum_norm (L (e j)))

/-- Two-time propagators rebuilt from close invertible families are close, up to `γ^3 + γ`. -/
theorem tower_layers_lip_aux_kinLip (Y₁ Y₂ : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ) (γ C : ℝ)
    (hU₁ : ∀ t ∈ I, IsUnit (Y₁ t)) (hU₂ : ∀ t ∈ I, IsUnit (Y₂ t))
    (hb₁ : ∀ t ∈ I, ‖Y₁ t‖ ≤ γ) (hbi₁ : ∀ t ∈ I, ‖Ring.inverse (Y₁ t)‖ ≤ γ)
    (hbi₂ : ∀ t ∈ I, ‖Ring.inverse (Y₂ t)‖ ≤ γ) (hC : ∀ t ∈ I, ‖Y₁ t - Y₂ t‖ ≤ C) :
    ∀ s ∈ I, ∀ t ∈ I, ‖(Y₁ s).comp (Ring.inverse (Y₁ t)) - (Y₂ s).comp (Ring.inverse (Y₂ t))‖ ≤
      (γ ^ 3 + γ) * C := by
  intro s hs t ht
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hb₁ s hs)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s hs)
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
  refine (comp_sub_comp_le _ _ _ _).trans ?_
  have h1 : ‖Ring.inverse (Y₁ t) - Ring.inverse (Y₂ t)‖ ≤ γ ^ 2 * C :=
    (inverse_sub_le _ _ γ (hU₁ t ht) (hU₂ t ht) (hbi₁ t ht) (hbi₂ t ht)).trans
      (mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg _))
  calc ‖Y₁ s‖ * ‖Ring.inverse (Y₁ t) - Ring.inverse (Y₂ t)‖ + ‖Y₁ s - Y₂ s‖ * ‖Ring.inverse (Y₂ t)‖
      ≤ γ * (γ ^ 2 * C) + C * γ := by
        gcongr
        · exact hb₁ s hs
        · exact hC s hs
        · exact hbi₂ t ht
    _ = (γ ^ 3 + γ) * C := by ring

end Tower
end Evolution
end BoussinesqBlowup
