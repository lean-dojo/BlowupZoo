/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
public import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.Layer.Strain
import BoussinesqBlowup.Original.Layer.Phase.Coefficients
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
# Continuity of the amplitude generator

On a well-formed background, the wave vector of a transported phase never vanishes
(`xiN_ne_zero_of_transported`) and depends continuously on time, and so does the temperature
gradient at the origin. Hence the generator `σ • ampGen a b` of the amplitude system is continuous
on the stage (`ampGen_coef_continuousOn`), which is what `linPropagator_exists` needs to produce the
amplitude propagator `R̂` of a `RecipeKin`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology

namespace BoussinesqBlowup
namespace Layer

/-- On a well-formed background, the wave vector of a transported phase of degree at least one is
nonzero at every time of the stage. It solves a linear equation and starts at `seedDir`, whose
length is at least one. -/
theorem xiN_ne_zero_of_transported (B : Background) (hB : B.WellFormed) (M : ℕ) (hM : 1 ≤ M)
    (Xt : ℝ → Analysis.Poly M) (hX : IsTransportedPhase B M Xt) :
    ∀ t ∈ Icc B.tIn B.τ, xiN Xt t ≠ 0 := by
  intro t₁ ht₁ hzero
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have h0 : ∀ s ∈ Icc B.tIn B.τ, B.U s 0 = 0 := by
    intro s hs
    have h := hB.oddU s hs 0
    rw [neg_zero] at h
    have h2 : (2 : ℝ) • B.U s 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hu : Analysis.JetsContinuousOn 1 B.U (Icc B.tIn B.τ) := phase_exists_aux3 B hB 1
  have hθ := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 Xt hX.solves
  have hz : ∀ J : Matrix (Fin 2) (Fin 2) ℝ, Analysis.linField J 0 = 0 := by
    intro J; ext i; fin_cases i <;> simp [Analysis.linField]
  have hθ' : ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun _ : ℝ ↦ (0 : R2))
      (Analysis.linField (Analysis.jacobianAtZero (B.U t)) ((fun _ : ℝ ↦ (0 : R2)) t))
        (Icc B.tIn B.τ) t := by
    intro t _; rw [hz]; exact hasDerivWithinAt_const _ _ _
  have hall := Analysis.E26_unique B.U B.tIn B.τ t₁ ht₁ hu (fun s ↦ (Xt s).linVec)
      (fun _ ↦ 0) hθ hθ' hzero
  have hinit : xiN Xt B.tIn = B.seedDir := xiN_tIn_eq_seedDir B M hM Xt hX
  have hsd : B.seedDir = 0 := by rw [← hinit]; exact hall B.tIn ht0
  have hnorm : ‖B.seedDir‖ ^ 2 = 1 + B.Xin ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)),
      Fin.sum_univ_two]
    simp [Background.seedDir, Background.e1', Background.e2', frameE1, frameE2, e]
    nlinarith [Real.sin_sq_add_cos_sq B.frame]
  rw [hsd, norm_zero] at hnorm
  nlinarith [sq_nonneg B.Xin]

/-- The wave vector of a transported phase is continuous on the stage. -/
theorem xiN_continuousOn_of_transported (B : Background) (hB : B.WellFormed) (M : ℕ)
    (Xt : ℝ → Analysis.Poly M) (hX : IsTransportedPhase B M Xt) :
    ContinuousOn (fun t ↦ xiN Xt t) (Icc B.tIn B.τ) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have h0 : ∀ t, xiN Xt t = 0 := by
      intro t; unfold xiN Analysis.Poly.linVec Analysis.Poly.coeff; ext i; fin_cases i <;> simp
    simp only [h0]; exact continuousOn_const
  · exact fun t ht ↦ (hasDerivWithinAt_xiN B hB M hM Xt hX t ht).continuousWithinAt

/-- The temperature gradient `G(t)` at the origin of a well-formed background is continuous on the
stage. -/
theorem background_G_continuousOn (B : Background) (hB : B.WellFormed) :
    ContinuousOn (fun t ↦ B.G t) (Icc B.tIn B.τ) := by
  have h := (BoussinesqBlowup.Kit.fderiv_slice_contDiffOn (X := R2)
      (F := ℝ) B.Th B.tIn B.τ hB.smoothTh).2.continuousOn
  have hc : ContinuousOn (fun t ↦ fderiv ℝ (B.Th t) 0) (Icc B.tIn B.τ) :=
    h.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, mem_univ _⟩)
  change ContinuousOn (fun t ↦ (pd 0 (B.Th t) 0) • e 0 + (pd 1 (B.Th t) 0) • e 1) (Icc B.tIn B.τ)
  unfold pd
  exact ((hc.clm_apply continuousOn_const).smul continuousOn_const).add
    ((hc.clm_apply continuousOn_const).smul continuousOn_const)

/-- The generator `σ • ampGen (a t) (b t)` of the amplitude system of a transported phase is
continuous on the stage of a well-formed background. -/
theorem ampGen_coef_continuousOn (B : Background) (hB : B.WellFormed) (κ : ℝ) (M : ℕ)
    (Xt : ℝ → Analysis.Poly M) (hX : IsTransportedPhase B M Xt) :
    ContinuousOn (fun t ↦ B.sigma κ • ampGen (aCoef B Xt t) (bCoef Xt t)) (Icc B.tIn B.τ) := by
  have hxi := xiN_continuousOn_of_transported B hB M Xt hX
  have hb : ContinuousOn (fun t ↦ bCoef Xt t) (Icc B.tIn B.τ) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hxi
  have ha : ContinuousOn (fun t ↦ aCoef B Xt t) (Icc B.tIn B.τ) := by
    have hnum : ContinuousOn (fun t ↦ -(inner ℝ (perp (xiN Xt t)) (B.G t))) (Icc B.tIn B.τ) :=
      ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn hxi).inner
        (background_G_continuousOn B hB)).neg
    by_cases hA : B.Aflat = 0
    · have : (fun t ↦ aCoef B Xt t) = fun _ ↦ 0 := by
        funext t; unfold aCoef; rw [hA, mul_zero, div_zero]
      rw [this]; exact continuousOn_const
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      have h0 : ∀ t, xiN Xt t = 0 := by
        intro t; unfold xiN Analysis.Poly.linVec Analysis.Poly.coeff; ext i; fin_cases i <;> simp
      have : (fun t ↦ aCoef B Xt t) = fun _ ↦ 0 := by
        funext t; unfold aCoef; rw [h0]; simp [perp]
      rw [this]; exact continuousOn_const
    · refine hnum.div ((hxi.norm.pow 2).mul continuousOn_const) ?_
      intro t ht
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2
        (xiN_ne_zero_of_transported B hB M hM Xt hX t ht))) hA
  have hfun : (fun t ↦ B.sigma κ • ampGen (aCoef B Xt t) (bCoef Xt t)) =
      fun t ↦ B.sigma κ • (aCoef B Xt t • ampGen 1 0 + bCoef Xt t • ampGen 0 1) := by
    funext t; rw [ampGen_eq_smul_add_smul]
  rw [hfun]
  exact ((ha.smul (continuousOn_const (c := ampGen 1 0))).add
    (hb.smul (continuousOn_const (c := ampGen 0 1)))).const_smul (B.sigma κ)

end Layer
end BoussinesqBlowup
