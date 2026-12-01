/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Profile
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV567

/-!
# Proposition 4.11, row E5: the first steer prescription

At the first stage the steer prescription `Z1 = sin s_* (1 - η(Γ₁ (t - t₁))) - λ₁ η₂(X₁ (t - t₁) -
L₁)` is laddered on `[t₁, t_b]` with size `z_+` and weight `(1 + Λ₁ H₂) s_*` at stage `1`
(`FirstSteerPrescriptionMemberStatement.proof`). The derivatives of the smooth steps are bounded by
the profile constants `ν`, and each derivative costs a factor `Γ₁ ≤ X₁`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace FirstSteerPrescriptionMemberStatement

open MasterRun Ladders TimeRegularity

/-- The ladder of `Z1` for derivative bounds `ν` on `η` and `η₂`, `0 < Γ₁ ≤ X₁`,
`sin s_* + λ₁ ≤ κ s_*` and `|Z1| ≤ z_+`. -/
private theorem V5_S1_1_core {run : MasterRun} {H : run.Facts} {nu : CSeq} {n : ℕ}
    (heta : ContDiff ℝ ∞ run.P.eta) (heta2 : ContDiff ℝ ∞ run.P.eta2)
    (hdom : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k run.P.eta x| ≤ nu k)
    (hdom2 : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k run.P.eta2 x| ≤ nu k)
    (hG : 0 < run.Gam 1) (hGX : run.Gam 1 ≤ run.X 1) {kap : ℝ}
    (hkap : Real.sin run.P.sStar + run.lam 1 ≤ kap * run.P.sStar)
    (hsize : ∀ t ∈ Icc (run.t1 1) (run.tB 1), |run.Z1 t| ≤ run.P.zPlus) :
    LadderMem nu n (run.t1 1) (run.tB 1) run.Z1 run.P.zPlus
      (Ladder.ofFn run.X (ampAt 1 (kap * run.P.sStar)) 1) := by
  have hab : run.t1 1 < run.tB 1 := H.t1_lt_tB 1 le_rfl
  have hX : 0 < run.X 1 := H.X_pos 1
  have hlam : 0 ≤ run.lam 1 := H.lam_one_le.1
  have h1 := LadderMem.profile nu n hab run.P.eta heta (fun k ↦ nu k) (fun k _ x ↦ hdom k x)
    (fun k _ _ ↦ le_rfl) hG (run.t1 1)
  have h2 := (LadderMem.profile nu n hab run.P.eta2 heta2 (fun k ↦ nu k) (fun k _ x ↦ hdom2 k x)
    (fun k _ _ ↦ le_rfl) hX (run.t1 1 + run.L 1 / run.X 1)).congr
    (g := fun s ↦ run.P.eta2 (run.X 1 * (s - run.t1 1) - run.L 1)) (fun s _ ↦ by grind)
  have hZ := (((LadderMem.const nu n hab (1 : ℝ) le_rfl).sub_same h1).const_mul
    (Real.sin run.P.sStar)).sub_same (h2.const_mul_nonneg hlam)
  have hs0 : 0 ≤ run.P.sStar := H.sStar_nonneg
  have hkap0 : 0 ≤ kap * run.P.sStar :=
    le_trans (add_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0
      (H.sStar_le_one.trans (by linarith [Real.pi_gt_three]))) hlam) hkap
  have hZ' : LadderMem nu n (run.t1 1) (run.tB 1)
      (fun t ↦ Real.sin run.P.sStar * (1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) -
        run.lam 1 * run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1))
      (|Real.sin run.P.sStar| * (‖(1 : ℝ)‖ + nu 0) + run.lam 1 * nu 0)
      (Ladder.ofFn run.X (ampAt 1 (kap * run.P.sStar)) 1) := by
    refine hZ.ladder_mono (Ladder.WF_ofFn (fun j _ ↦ ?_) (fun j _ ↦ H.X_pos j)) (fun k _ _ ↦ ?_)
    · unfold ampAt; split_ifs
      · exact hkap0
      · exact le_rfl
    · have hsin0 : 0 ≤ Real.sin run.P.sStar := Real.sin_nonneg_of_nonneg_of_le_pi hs0
        (H.sStar_le_one.trans (by linarith [Real.pi_gt_three]))
      have hGk : run.Gam 1 ^ k ≤ run.X 1 ^ k := pow_le_pow_left₀ hG.le hGX k
      have hXk : 0 ≤ run.X 1 ^ k := pow_nonneg hX.le k
      simp only [Ladder.L_append, Ladder.L_scale, Ladder.L_single, Ladder.L_nil,
          Ladder.L_ofFn, ampAt,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [one_mul, zero_add, add_zero, ite_true, ite_false, zero_mul, Nat.zero_ne_one]
      rw [abs_of_nonneg hsin0]
      calc Real.sin run.P.sStar * run.Gam 1 ^ k + run.lam 1 * run.X 1 ^ k
          ≤ Real.sin run.P.sStar * run.X 1 ^ k + run.lam 1 * run.X 1 ^ k := by gcongr
        _ = (Real.sin run.P.sStar + run.lam 1) * run.X 1 ^ k := by ring
        _ ≤ kap * run.P.sStar * run.X 1 ^ k := mul_le_mul_of_nonneg_right hkap hXk
  exact (hZ'.congr fun t _ ↦ rfl).resize fun t ht ↦ by rw [Real.norm_eq_abs]; exact hsize t ht

end FirstSteerPrescriptionMemberStatement

/-- The leaf `V5_S1_1` of Proposition 4.11 for every readout run. -/
theorem FirstSteerPrescriptionMemberStatement.proof : FirstSteerPrescriptionMemberStatement := by
  intro run H n
  have hs0 : 0 ≤ run.P.sStar := H.sStar_nonneg
  have hsin : Real.sin run.P.sStar ≤ run.P.sStar := Real.sin_le hs0
  have hlam : run.lam 1 ≤ run.P.Lambda1 * run.P.sStar := H.lam_one_le.2
  have hH2 : 1 ≤ run.P.H2 := H.hP.one_le_H2
  have hL0 : 0 ≤ run.P.Lambda1 := H.hP.Lambda1_pos.le
  have hkap : Real.sin run.P.sStar + run.lam 1 ≤ (1 + run.P.Lambda1 * run.P.H2) * run.P.sStar := by
    have h : run.P.Lambda1 * run.P.sStar * 1 ≤ run.P.Lambda1 * run.P.sStar * run.P.H2 :=
      mul_le_mul_of_nonneg_left hH2 (mul_nonneg hL0 hs0)
    nlinarith
  exact AffineCore.FirstSteerPrescriptionMemberStatement.V5_S1_1_core (H := H) H.eta_smooth
      H.eta2_smooth H.eta_dom H.eta2_dom
    (H.Gam_pos 1 le_rfl) (H.Gam_le_X 1 le_rfl) hkap H.Z1_size

end AffineCore

end
