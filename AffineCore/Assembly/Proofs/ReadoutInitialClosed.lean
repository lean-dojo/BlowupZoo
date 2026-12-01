/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Assembly.Proofs.GradientBlowup

/-!
# The gradient before the first target time

Before the target time of the first stage, the temperature gradient at the origin of an assembled
solution is at least `cos((1 + ε) s_*) A₀` (`ReadoutInitialClosed.proof`). The gradient at the
origin is `Gbelow`, read off by Proposition 7.3, and its component along `-ê₀` stays at least `A₀`
because every layer planted so far points within a small angle of the base direction.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup StageAnalysis

namespace Assembly

namespace ReadoutInitialClosed

/-- Under Lemma S (c), (e) with `ε ≤ 1/2`, while `t` lies in every window up to stage `m`, the
gradient `Gbelow` at stage `m + 1` has component along `-ê₀(t)` at least `A₀`. -/
private theorem floor (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hP : P.Admissible) (hεle : ε ≤ 1 / 2)
    (hc : StageAnalysis.CovectorAmplitudeBounds W P ε N1 k S)
    (he : StageAnalysis.AngleBounds W P ε N1 k S) (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) (m : ℕ)
    (t : ℝ) (hI : ∀ j : ℕ, 1 ≤ j → j ≤ m → t ∈ S.Iwin j) :
    P.A0 ≤ -inner ℝ (S.Gbelow P N1 k (m + 1) t) (S.ehat 0 t) := by
  rw [Assembly.GradientBlowupStatement.neg_inner_Gbelow_ehat]
  obtain ⟨-, -, -, h0l, -⟩ := he
  have hterm : ∀ j ∈ Finset.range (m + 1),
      0 ≤ S.ramp P N1 k j t * S.Aamp P N1 j t * Real.cos (S.tilt j t - S.tilt 0 t) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rw [sub_self, Real.cos_zero, mul_one]
      refine mul_nonneg (Skeleton.ReadoutDict.ramp_nonneg S P N1 k hP 0 t) ?_
      simp only [SkeletonReadout.Aamp, ite_true]
      linarith [hP.one_le_A0]
    · have hIj := hI j hj1 hjm
      have hTh : S.Theta j t < 0 := ((hc j hj1).2 t hIj).2.2.2.2.2.2.2.2.2.1
      have hj0 : j ≠ 0 := by omega
      refine mul_nonneg (mul_nonneg
          (Skeleton.ReadoutDict.ramp_nonneg S P N1 k hP j t) ?_) ?_
      · simp only [SkeletonReadout.Aamp, SkeletonReadout.Pamp, hj0, ite_false]
        exact mul_nonneg (mul_nonneg (hNpos j hj1).le (norm_nonneg _)) (by linarith)
      · apply Real.cos_nonneg_of_mem_Icc
        have h := h0l j hj1 t hIj
        have hrw : S.tilt j t - S.tilt 0 t = S.thetaPair 0 j t := by rfl
        rw [hrw]
        have hs1 := hP.sStar_lt_one
        have hs0 := hP.sStar_pos
        constructor <;> nlinarith [h.1, h.2, Real.pi_gt_three]
  calc P.A0 = S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.cos (S.tilt 0 t - S.tilt 0 t) := by
        simp only [SkeletonReadout.ramp, SkeletonReadout.Aamp, ite_true, sub_self, Real.cos_zero]
        ring
    _ ≤ ∑ j ∈ Finset.range (m + 1),
          S.ramp P N1 k j t * S.Aamp P N1 j t * Real.cos (S.tilt j t - S.tilt 0 t) :=
        Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.succ_pos m))

/-- The initial bound for any temperature whose gradient at the origin is read off as `Gbelow` on
each interval `[t_in(m), t_in(m + 1))`. -/
theorem core (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hP : P.Admissible) (hε : 0 < ε) (hεle : ε ≤ 1 / 2)
    (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (θ : ℝ → R2 → ℝ)
    (hread0 : ∀ t ∈ Ico 0 (S.tIn 1), t < S.Tstar →
      DifferentiableAt ℝ (θ t) 0 ∧ ∀ v : R2, fderiv ℝ (θ t) 0 v = inner ℝ (S.Gbelow P N1 k 1 t) v)
    (hread : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico (S.tIn m) (S.tIn (m + 1)), t < S.Tstar →
      DifferentiableAt ℝ (θ t) 0 ∧
        ∀ v : R2, fderiv ℝ (θ t) 0 v = inner ℝ (S.Gbelow P N1 k (m + 1) t) v) :
    ReadoutInitial P ε S θ := by
  intro t ht
  have hNpos := Assembly.GradientBlowupStatement.N_pos W P ε N1 k S (by linarith)
      hS.b hS.d hS.H4
  obtain ⟨-, -, hstage, -⟩ := hS.b
  have h1 := hstage 1 le_rfl
  have hT : t < S.Tstar := by linarith [ht.2, h1.2.1, h1.2.2.1, h1.2.2.2.2.1]
  have hcos : Real.cos ((1 + ε) * P.sStar) * P.A0 ≤ P.A0 := by
    have hA0 : 0 ≤ P.A0 := zero_le_one.trans hP.one_le_A0
    nlinarith [Real.cos_le_one ((1 + ε) * P.sStar)]
  have hunit : ‖S.ehat 0 t‖ = 1 := by
    rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt];
        exact Skeleton.StageAux.Stage1Basics.norm_unitAt _
  rcases lt_or_ge t (S.tIn 1) with hlt | hge
  · obtain ⟨hdiff, hfd⟩ := hread0 t ⟨ht.1, hlt⟩ hT
    refine ⟨hdiff, hcos.trans ?_⟩
    refine (floor W P ε N1 k S hP hεle hS.c hS.e hNpos 0 t
      (fun j hj hj0 ↦ absurd hj0 (by omega))).trans ?_
    exact Assembly.GradientBlowupStatement.neg_inner_le_gradSize (θ t) _ _ hunit hfd
  · have ht2 : t < S.tIn (1 + 1) := by linarith [ht.2, h1.2.1, h1.2.2.1, h1.2.2.2.1]
    obtain ⟨hdiff, hfd⟩ := hread 1 le_rfl t ⟨hge, ht2⟩ hT
    refine ⟨hdiff, hcos.trans ?_⟩
    refine (floor W P ε N1 k S hP hεle hS.c hS.e hNpos 1 t
      (fun j hj hj1 ↦ ?_)).trans (Assembly.GradientBlowupStatement.neg_inner_le_gradSize
        (θ t) _ _ hunit hfd)
    have hj : j = 1 := le_antisymm hj1 hj
    subst hj
    exact ⟨hge, hT⟩

end ReadoutInitialClosed

/-- The initial gradient bound for every assembled solution on a readout in full standing, from
Proposition 7.3. -/
theorem ReadoutInitialClosed.proof (h : AssembledDataClassStatement) : ReadoutInitialClosed := by
  intro W A C P B ε N1 k S hStd θ p fθ u fu hassembled
  have hs := hStd.budg.skel
  have hS : ReadoutFacts W P ε N1 k S := hs.facts
  have hεh : ε ≤ 1 / 2 :=
    ((hs.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := h W A C P B ε N1 k S hStd θ p fθ u fu hassembled
  refine Assembly.ReadoutInitialClosed.core W P ε N1 k S hs.admissible
    hs.eps_pos hεh hS θ (fun t ht htT ↦ ?_) (fun m hm t ht htT ↦ ?_)
  · have hr := (h6 t ⟨ht.1, htT⟩ ht.2.le).1
    exact ⟨hr.differentiableAt, fun v ↦ by rw [hr.fderiv, innerSL_apply_apply]⟩
  · have hr := (h7 m hm t (Ico_subset_Icc_self ht) htT).1
    exact ⟨hr.differentiableAt, fun v ↦ by rw [hr.fderiv, innerSL_apply_apply]⟩

end Assembly

end AffineCore
