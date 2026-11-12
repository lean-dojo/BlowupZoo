/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Force.Total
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Envelope of the insertion force

The insertion force of a layer is smooth and supported in the ball of radius `γ* ℓ`, with the
derivative bounds that the corrector uses (`insertionForce_env`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The insertion force of a layer is smooth, supported in the ball of radius `γ* ℓ`, with the
derivative bounds used for the corrector. -/
theorem LayerKin.insertionForce_env (Pr : Profiles) (Cg : ℝ) (Kd : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams) (K : LayerKin) (Kc : S4Const) (Nprev : ℝ),
      K.RecipeBounds p Kc Nprev Cg →
      (∀ t ∈ Icc K.B.tIn K.B.τ, 0 ≤ K.growth t) → ∀ t ∈ Icc K.B.tIn K.B.τ,
        ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((K.insertionForce Pr p Nprev).om.g l q t) ∧
        tsupport ((K.insertionForce Pr p Nprev).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((K.insertionForce Pr p Nprev).om.g l q t) y| ≤
            K.B.nu K.κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (K.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hcn0 : 0 ≤ Analysis.cn Kd Pr.f := ENNReal.toReal_nonneg
  set C : ℝ := max (2 * 2 ^ Kd * Analysis.cn Kd Pr.f) (max (|Cg| * (Kd + 2)) 1)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcnC : 2 * 2 ^ Kd * Analysis.cn Kd Pr.f ≤ C := le_max_left _ _
  have hCgC : |Cg| * (Kd + 2) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C, hC1, ?_⟩
  intro p K Kc Nprev hK hgr0 t ht l q hl
  have hG := hK.gauge
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 hK.tIn_lt.le
  have hc := fun x ↦
    K.smulTime_solOp_seedMode_coef Pr p (rampDeriv Pr K.B Nprev)
      (P := K.insertionForce Pr p Nprev) rfl t x
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hLpos : 0 < Real.log p.N := by linarith
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hK.deform K.B.tIn htIn K.B.tIn htIn
    rwa [K.flow.init K.B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hγL : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hNpL : Nprev ≤ Real.log p.N ^ Cg := hG.Nprev.2
  have hNp0 : 0 < Nprev := by linarith [hG.Nprev.1]
  have hCR : Kc.CR' ≤ Real.log p.N ^ Cg := hG.CR'
  have hgr : 0 ≤ K.growth t := hgr0 t ht
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hν : 0 ≤ K.B.nu K.κ p.N := by unfold Background.nu; positivity
  have hLC : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg hlog0 _
  have hNe0 : 0 ≤ p.N ^ (1 + 6 * p.β * Kd) := Real.rpow_nonneg hNpos.le _
  have hRHS : 0 ≤ K.B.nu K.κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) *
      (K.growth t * p.thetaSeed) *
      p.N ^ (1 + 6 * p.β * Kd) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hν (by positivity)) (mul_nonneg (by linarith) hLC))
      (mul_nonneg hgr hΘ.le)) hNe0
  by_cases h10 : (l, q) = (1, (0 : Fin 2))
  swap
  · have hz : (K.insertionForce Pr p Nprev).om.g l q t = fun _ ↦ 0 :=
      funext fun x ↦ ((hc x).2.2.1 l q h10).2
    rw [hz]
    refine ⟨contDiff_const, ?_, ?_⟩
    · have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := (tsupport_eq_empty_iff).2 rfl
      rw [this]; exact empty_subset _
    · intro v hv y _
      have h := abs_iteratedPartialDeriv_le_of_cnorm_le
          (cnorm_zero_fun_le Kd (ENNReal.ofReal 0)) v hv y
      rw [max_self] at h
      exact h.trans hRHS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
  set cω : ℝ := -(rampDeriv Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t) with hcω
  have hg : (K.insertionForce Pr p Nprev).om.g 1 0 t =
      fun x ↦ cω * Pr.f (p.ell⁻¹ • K.Phi K.B.tIn t x) := by
    funext x
    rw [(hc x).2.1]
    change _ = -(rampDeriv Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t) *
        Pr.f (p.ell⁻¹ • K.backLabel t K.B.tIn x)
    ring
  have hfA : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Pr.f (p.ell⁻¹ • K.Phi K.B.tIn t x)) :=
    hf.comp ((K.Phi K.B.tIn t).contDiff.const_smul p.ell⁻¹)
  rw [hg]
  refine ⟨contDiff_const.mul hfA, ?_, ?_⟩
  · have hseed := K.seed_tsupport_subset_ball Pr p hK.tIn_lt hK.D_cont hK.deform ht
    have hcl :
        IsClosed {x | K.backLabel t K.B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))} :=
      (isClosed_tsupport _).preimage (K.Phi K.B.tIn t).continuous
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans hseed
    have hfx : Pr.f (p.ell⁻¹ • K.Phi K.B.tIn t x) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    change K.backLabel t K.B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    exact subset_tsupport _ (by rw [Function.mem_support]; exact hfx)
  · intro v hv y _
    have hlam : p.ell⁻¹ = p.N ^ (2 * p.β) := by
      unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
    have hlam1 : 1 ≤ p.ell⁻¹ := by
      rw [hlam]; exact Real.one_le_rpow hN1 (by linarith [p.β_pos])
    have hlamK : (p.ell⁻¹) ^ Kd ≤ p.N ^ (1 + 6 * p.β * Kd) := by
      rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hβ0 := p.β_pos
      nlinarith
    have hAΦ : ‖K.Phi K.B.tIn t‖ ≤ p.gammaStar := hK.deform t ht K.B.tIn htIn
    have hcore := cnorm_const_mul_comp_dilate_le hf hfc Kd (K.Phi K.B.tIn t)
        (by linarith) hAΦ hlam1 cω
    have hpt := abs_iteratedPartialDeriv_le_of_cnorm_le hcore v hv y
    refine hpt.trans (max_le ?_ hRHS)
    have hg1 : K.growth K.B.tIn = 1 := by
      change (K.Rhat K.B.tIn K.B.tIn (e 0)) 0 = 1
      rw [K.prop.init K.B.tIn htIn]; simp [e]
    have hRh : ‖K.Rhat t K.B.tIn‖ ≤ Kc.CR' * K.growth t := by
      have h := hK.propagator K.B.tIn htIn t ht ht.1
      rwa [hg1, mul_one] at h
    have hW : |K.whatD t| ≤ Kc.CR' * K.growth t := by
      have h1 : |K.whatD t| ≤ ‖K.Rhat t K.B.tIn (e 0)‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (K.Rhat t K.B.tIn (e 0)) 1
      have h2 : ‖K.Rhat t K.B.tIn (e 0)‖ ≤ ‖K.Rhat t K.B.tIn‖ := by
        have := (K.Rhat t K.B.tIn).le_opNorm (e 0)
        rwa [show ‖e 0‖ = 1 by simp [e], mul_one] at this
      linarith
    obtain ⟨hr0, hr2, -⟩ := rampDeriv_bound Pr K.B Nprev hNp0 t
    have hW' : |K.whatD t| ≤ Real.log p.N ^ Cg * K.growth t :=
      hW.trans (mul_le_mul_of_nonneg_right hCR hgr)
    have hcωb : |cω| ≤ 2 * Real.log p.N ^ Cg * K.B.nu K.κ p.N * p.thetaSeed *
        (Real.log p.N ^ Cg * K.growth t) := by
      rw [hcω, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ rampDeriv Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed)]
      calc rampDeriv Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * |K.whatD t|
          ≤ (2 * Nprev) * K.B.nu K.κ p.N * p.thetaSeed *
            (Real.log p.N ^ Cg * K.growth t) := by gcongr
        _ ≤ (2 * Real.log p.N ^ Cg) * K.B.nu K.κ p.N * p.thetaSeed *
            (Real.log p.N ^ Cg * K.growth t) := by gcongr
        _ = _ := by ring
    have hγm : p.gammaStar ^ Kd ≤ Real.log p.N ^ (Cg * Kd) := by
      calc p.gammaStar ^ Kd ≤ (Real.log p.N ^ Cg) ^ Kd := pow_le_pow_left₀ hγ0 hγL Kd
        _ = Real.log p.N ^ (Cg * Kd) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    have h2K : (2 * p.gammaStar) ^ Kd ≤ 2 ^ Kd * Real.log p.N ^ (Cg * Kd) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hγm (by positivity)
    have hLsum : Real.log p.N ^ Cg * Real.log p.N ^ Cg * Real.log p.N ^ (Cg * Kd) =
        Real.log p.N ^ (Cg * (Kd + 2)) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1; ring
    have hexp : Cg * (Kd + 2) ≤ C := by
      have : Cg * (Kd + 2) ≤ |Cg| * (Kd + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      linarith
    have hLle : Real.log p.N ^ (Cg * (Kd + 2)) ≤ Real.log p.N ^ C :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hexp
    have hmid : (2 * 2 ^ Kd * Analysis.cn Kd Pr.f) *
        (Real.log p.N ^ Cg * Real.log p.N ^ Cg * Real.log p.N ^ (Cg * Kd)) ≤
          C * Real.log p.N ^ C := by
      rw [hLsum]
      exact mul_le_mul hcnC hLle (Real.rpow_nonneg hlog0 _) (by linarith)
    calc |cω| * ((2 * p.gammaStar) ^ Kd * ((p.ell⁻¹) ^ Kd * Analysis.cn Kd Pr.f))
        ≤ (2 * Real.log p.N ^ Cg * K.B.nu K.κ p.N * p.thetaSeed *
          (Real.log p.N ^ Cg * K.growth t)) *
            ((2 ^ Kd * Real.log p.N ^ (Cg * Kd)) *
              (p.N ^ (1 + 6 * p.β * Kd) * Analysis.cn Kd Pr.f)) :=
          mul_le_mul hcωb (mul_le_mul h2K (mul_le_mul_of_nonneg_right hlamK hcn0) (by positivity)
            (by positivity)) (by positivity) (by positivity)
      _ = K.B.nu K.κ p.N * ((2 * 2 ^ Kd * Analysis.cn Kd Pr.f) *
            (Real.log p.N ^ Cg * Real.log p.N ^ Cg * Real.log p.N ^ (Cg * Kd))) *
            (K.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by ring
      _ ≤ K.B.nu K.κ p.N * (C * Real.log p.N ^ C) * (K.growth t * p.thetaSeed) * p.N ^
          (1 + 6 * p.β * Kd) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hν)
            (mul_nonneg hgr hΘ.le)) hNe0
      _ = _ := by push_cast; ring

end Layer
end BoussinesqBlowup
