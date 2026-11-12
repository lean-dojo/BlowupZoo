/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.ClassAlgebra
public import AffineCore.Cascade.Framework.AmpMatrix
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Small bridges for Lemma 5.3

The amplitude matrix of the statement, `ampOp a b`, is the framework's antidiagonal matrix
`antidiag a b` (`lem_5_3_br_ampOp_eq`), with norm at most `max |a| |b|`. A function whose value on
the flat core does not depend on the slow variable has slow derivatives that vanish there
(`flatCore_dd_of_innerIndep`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.AmpOpBridge
open AffineCore

/-- `ampOp a b` is the antidiagonal matrix `antidiag a b`. -/
theorem lem_5_3_br_ampOp_eq (a b : ℝ) : Cascade.ampOp a b = Framework.Cascade.antidiag a b := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨h0, h1⟩ := AffineCore.Mat2.ofEntries_apply 0 a b 0 v
  have hdef : Cascade.ampOp a b = AffineCore.Mat2.ofEntries 0 a b 0 := rfl
  apply AffineCore.Mat2.ext_coord
  · rw [hdef, h0, Framework.Cascade.antidiag_apply]
    simp [BoussinesqBlowup.e]
  · rw [hdef, h1, Framework.Cascade.antidiag_apply]
    simp [BoussinesqBlowup.e]

/-- The antidiagonal matrix `antidiag a b` has operator norm at most `max |a| |b|`. -/
theorem lem_5_3_br_norm_antidiag_le_max (a b : ℝ) :
    ‖Framework.Cascade.antidiag a b‖ ≤ max |a| |b| := by
  have hm : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  refine ContinuousLinearMap.opNorm_le_bound _ hm (fun v ↦ ?_)
  rw [Framework.Cascade.antidiag_apply]
  have hw : ‖(a * v 1) • BoussinesqBlowup.e 0 + (b * v 0) • BoussinesqBlowup.e 1‖
      = Real.sqrt (a ^ 2 * (v 1) ^ 2 + b ^ 2 * (v 0) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [BoussinesqBlowup.e, mul_pow, sq_abs]
  have hv : ‖v‖ = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  rw [hw, hv, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have ha : a ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
  have hb : b ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
  nlinarith [ha, hb, sq_nonneg (v 0), sq_nonneg (v 1)]

/-- `t ↦ ampOp (ah t) (bh t)` is the framework's amplitude matrix `ampMatrix ah bh`. -/
theorem lem_5_3_br_ampOp_fun_eq (ah bh : ℝ → ℝ) :
    (fun t ↦ Cascade.ampOp (ah t) (bh t)) = Framework.Cascade.ampMatrix ah bh :=
  funext fun t ↦ lem_5_3_br_ampOp_eq (ah t) (bh t)

/-- If `φ` does not depend on the slow variable on the flat core (`InnerIndep`), its slow
derivatives vanish on the flat core. -/
theorem flatCore_dd_of_innerIndep {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ}
    (h : Cascade.InnerIndep D φ) (k : Fin 2) :
    CascadeClasses.FlatCore D (CascadeClasses.dd (CascadeClasses.Ltr.a k).vec φ) := by
  intro x hs hx
  change fderiv ℝ φ x (CascadeClasses.Ltr.a k).vec = 0
  set v : CascadeClasses.P3 := (CascadeClasses.Ltr.a k).vec with hv
  by_cases hd : DifferentiableAt ℝ φ x
  · have hline : HasDerivAt (fun r : ℝ ↦ φ (x + r • v)) (fderiv ℝ φ x v) 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hx0 : x + (0 : ℝ) • v = x := by simp
      have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by rw [hx0]; exact hd.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hδ : 0 < D.ell / 2 - ‖x.2.2‖ := sub_pos.2 hx
    have hconst : ∀ᶠ r in 𝓝 (0 : ℝ), φ (x + r • v) = φ x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      have hr' : |r| < D.ell / 2 - ‖x.2.2‖ := by simpa [Real.dist_eq] using hr
      have ht : (x + r • v).1 = x.1 := by simp [hv, CascadeClasses.Ltr.vec]
      have hσ : (x + r • v).2.1 = x.2.1 := by simp [hv, CascadeClasses.Ltr.vec]
      have hslab : x + r • v ∈ D.slab := by
        change D.t0 < (x + r • v).1 ∧ (x + r • v).1 < D.Tstar
        rw [ht]; exact hs
      have ha : ‖(x + r • v).2.2‖ < D.ell / 2 := by
        have : (x + r • v).2.2 = x.2.2 + r • BoussinesqBlowup.e k := by rfl
        rw [this]
        calc ‖x.2.2 + r • BoussinesqBlowup.e k‖
            ≤ ‖x.2.2‖ + ‖r • BoussinesqBlowup.e k‖ := norm_add_le _ _
          _ = ‖x.2.2‖ + |r| := by simp [norm_smul, BoussinesqBlowup.e]
          _ < D.ell / 2 := by linarith
      exact h (x + r • v) hslab x hs ht hσ ha hx
    have h0 : HasDerivAt (fun r : ℝ ↦ φ (x + r • v)) 0 0 := by
      have hc : HasDerivAt (fun _ : ℝ ↦ φ x) 0 0 := hasDerivAt_const 0 (φ x)
      exact hc.congr_of_eventuallyEq (hconst.mono fun r hr ↦ hr)
    exact hline.unique h0
  · simp [fderiv_zero_of_not_differentiableAt hd]

end AffineCore.Construction.Cascade.AmpOpBridge
