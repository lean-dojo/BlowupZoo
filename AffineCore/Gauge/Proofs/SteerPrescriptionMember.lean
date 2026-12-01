/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Profile
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.AmplitudeMatrixBound

/-!
# Proposition 4.11, row E5: the steer prescription of later stages

For `l ≥ 2` the steer prescription `Zl` is laddered on `[t₁, t_b]` with size
`ζ_hi (C_ϑ + ε) s_l + c_Λ ζ_hi H₂ ϖ_l` and weight `(1 + c_Λ ζ_hi H₂) ϖ_l` at stage `l`
(`SteerPrescriptionMemberStatement.proof`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

open Ladders TimeRegularity

namespace SteerPrescriptionMemberStatement

/-- `ζ_hi (C_ϑ + ε) ε² ≤ 1`. -/
private theorem v5sl1_small {run : MasterRun} (H : run.Facts) :
    run.W.zetaHi * (run.W.Cvth + run.eps) * run.eps ^ 2 ≤ 1 := by
  have he0 : 0 ≤ run.eps := H.eps_nonneg
  have he1 : run.eps ≤ 1 := H.eps_le_one
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  have hCv0 : 0 ≤ run.W.Cvth := run.Cvth_nonneg H
  have hεg : run.eps * MasterPhi.gauge run.phiEnv ^ 8 ≤ 1 := H.eps_gauge
  have hle : ∀ x : ℝ, 0 ≤ AffineCore.letterGauge run.W run.A run.P - 1 - x ^ 2 →
      x ≤ MasterPhi.gauge run.phiEnv := fun x h ↦
    (MasterPhi.le_one_add_sq x).trans
      (by change _ ≤ AffineCore.letterGauge run.W run.A run.P; linarith)
  have hzHi : run.W.zetaHi ≤ MasterPhi.gauge run.phiEnv :=
    hle _ (by unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity)
  have hCv : run.W.Cvth ≤ MasterPhi.gauge run.phiEnv :=
    hle _ (by unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity)
  set g := MasterPhi.gauge run.phiEnv
  have hg0 : 0 ≤ g := by linarith only [hg2]
  have h1 : run.W.zetaHi * (run.W.Cvth + run.eps) ≤ g * (2 * g) :=
    mul_le_mul hzHi (by linarith only [hCv, he1, hg2]) (by linarith only [hCv0, he0]) hg0
  have h2 : 2 * g ^ 2 ≤ g ^ 8 := by
    have h4 : (4 : ℝ) ≤ g ^ 2 := by nlinarith only [hg2]
    have h16 : (16 : ℝ) ≤ g ^ 2 * g ^ 2 := by nlinarith only [h4]
    have h64 : (64 : ℝ) ≤ g ^ 2 * g ^ 2 * g ^ 2 := by nlinarith only [h4, h16]
    have hg20 : 0 ≤ g ^ 2 := by positivity
    have : g ^ 8 = g ^ 2 * g ^ 2 * g ^ 2 * g ^ 2 := by ring
    rw [this]
    nlinarith only [h64, hg20]
  have h3 : 2 * g ^ 2 * run.eps ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 he0).trans (by linarith only [hεg])
  calc run.W.zetaHi * (run.W.Cvth + run.eps) * run.eps ^ 2
      = run.W.zetaHi * (run.W.Cvth + run.eps) * run.eps * run.eps := by ring
    _ ≤ g * (2 * g) * run.eps * run.eps :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 he0) he0
    _ = 2 * g ^ 2 * run.eps * run.eps := by ring
    _ ≤ 1 * run.eps := mul_le_mul_of_nonneg_right h3 he0
    _ ≤ 1 := by linarith only [he1]

/-- The derivative terms of the prescription, `|ζ₁(t₁)| Γ_l^k + |λ_l| |ζ_l(t₁)| X_l^k`, are at most
`(1 + c_Λ ζ_hi H₂) ϖ_l X_l^k`. -/
private theorem v5sl1_ratio_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {k : ℕ}
    (hk : 1 ≤ k) (hz : 0 < run.zetaAbs l (run.t1 l)) :
    |run.zeta1T1 l| * run.Gam l ^ k + |run.lam l * run.zetaAbs l (run.t1 l)| * run.X l ^ k ≤
      (1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l * run.X l ^ k := by
  have he0 : 0 ≤ run.eps := H.eps_nonneg
  have he2 : run.eps ≤ 1 / 2 := H.eps_le_half
  have hX0 : 0 ≤ run.X l := (H.X_pos l).le
  have hXk : 0 ≤ run.X l ^ k := pow_nonneg hX0 k
  have hsw : 0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi l := run.steerWeight_nonneg H l
  have hcL : 0 ≤ run.P.cLam * run.W.zetaHi :=
    mul_nonneg H.cLam_nonneg (by linarith [H.hW.zetaHi_gt])
  have hH2 : 1 ≤ run.P.H2 := H.hP.one_le_H2
  obtain ⟨hlam0, hlam⟩ := H.lam_le l (by omega)
  have hG : run.Gam l ^ k ≤ run.eps * run.X l ^ k := by
    have h1 : run.Gam l ^ k ≤ (run.eps * run.X l) ^ k :=
      pow_le_pow_left₀ (H.Gam_nonneg l) (H.Gam_le_eps_X l hl) k
    have h2 : run.eps ^ k ≤ run.eps := pow_le_of_le_one he0 (by linarith) (by omega)
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hXk)
  have hfirst : |run.zeta1T1 l| * run.Gam l ^ k ≤
      steerWeight run.P.cLam run.P.sStar run.varpi l * run.X l ^ k := by
    have hzc : 0 ≤ run.W.zetaHi * (run.W.Cvth + run.eps) :=
      mul_nonneg (by linarith [H.hW.zetaHi_gt]) (by linarith [run.Cvth_nonneg H])
    have h1 : |run.zeta1T1 l| ≤ run.W.zetaHi * (run.W.Cvth + run.eps) * (run.eps *
        steerWeight run.P.cLam run.P.sStar run.varpi l) :=
      (H.zeta1T1_le l hl).trans (mul_le_mul_of_nonneg_left (H.s_le_eps_steer l hl) hzc)
    calc |run.zeta1T1 l| * run.Gam l ^ k
        ≤ run.W.zetaHi * (run.W.Cvth + run.eps) *
            (run.eps * steerWeight run.P.cLam run.P.sStar run.varpi l) * (run.eps * run.X l ^ k) :=
          mul_le_mul h1 hG (pow_nonneg (H.Gam_nonneg l) k) (by positivity)
      _ = run.W.zetaHi * (run.W.Cvth + run.eps) * run.eps ^ 2 *
            (steerWeight run.P.cLam run.P.sStar run.varpi l * run.X l ^ k) := by ring
      _ ≤ 1 * (steerWeight run.P.cLam run.P.sStar run.varpi l * run.X l ^ k) :=
          mul_le_mul_of_nonneg_right (v5sl1_small H) (mul_nonneg hsw hXk)
      _ = _ := one_mul _
  have hsecond : |run.lam l * run.zetaAbs l (run.t1 l)| * run.X l ^ k ≤
      run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l *
        run.X l ^ k := by
    rw [abs_of_nonneg (mul_nonneg hlam0 hz.le)]
    refine mul_le_mul_of_nonneg_right (hlam.trans ?_) hXk
    calc run.P.cLam * run.W.zetaHi * steerWeight run.P.cLam run.P.sStar run.varpi l
        = run.P.cLam * run.W.zetaHi * 1 * steerWeight run.P.cLam run.P.sStar run.varpi l := by
          norm_num
      _ ≤ run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 hcL) hsw
  calc _ ≤ steerWeight run.P.cLam run.P.sStar run.varpi l * run.X l ^ k +
        run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l *
          run.X l ^ k :=
      add_le_add hfirst hsecond
    _ = _ := by ring

end SteerPrescriptionMemberStatement

open AffineCore.SteerPrescriptionMemberStatement in
/-- The leaf `V5_Sl_1` of Proposition 4.11 for every readout run. -/
theorem SteerPrescriptionMemberStatement.proof : SteerPrescriptionMemberStatement := by
  intro run H n l hl
  have hab : run.t1 l < run.tB l := H.t1_lt_tB l (by omega)
  have hX : 0 < run.X l := H.X_pos l
  have hG : 0 < run.Gam l := H.Gam_pos l (by omega)
  have ht1 : run.t1 l ∈ Icc (run.tIn l) (run.tB l) :=
    ⟨((H.tIn_lt_tA l (by omega)).trans (H.tA_lt_t1 l (by omega))).le, hab.le⟩
  have hz : 0 < run.zetaAbs l (run.t1 l) := by
    rw [H.zetaAbs_eq_exp l l hl le_rfl _ ht1]
    exact Real.exp_pos _
  have hramp := LadderMem.profile run.nu n hab run.P.eta H.eta_smooth (fun k ↦ run.nu k)
    (fun k _ x ↦ H.eta_dom k x) (fun k _ _ ↦ le_rfl) hG (run.t1 l)
  have hcomp : LadderMem run.nu n (run.t1 l) (run.tB l)
      (fun t ↦ 1 - run.P.eta (run.Gam l * (t - run.t1 l))) 1 (Ladder.single 1 (run.Gam l)) := by
    refine (((LadderMem.const run.nu n hab (1 : ℝ) (norm_one (α := ℝ)).le).sub_same
      hramp).resize fun t _ ↦ ?_).ladder_congrL (Ladder.WF_single zero_le_one hG) fun k ↦ ?_
    · obtain ⟨h0, h1⟩ := Skeleton.StageAux.RecoverGParentCore.eta_mem_unit H.hP
          (run.Gam l * (t - run.t1 l))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Ladder.L_append, Ladder.L_nil, zero_add]
  have hprof2 : LadderMem run.nu n (run.t1 l) (run.tB l)
      (fun t ↦ run.P.eta2 (run.X l * (t - run.t1 l) - run.L l)) run.P.H2
      (Ladder.single 1 (run.X l)) := by
    refine ((LadderMem.profile run.nu n hab run.P.eta2 H.eta2_smooth (fun k ↦ run.nu k)
      (fun k _ x ↦ H.eta2_dom k x) (fun k _ _ ↦ le_rfl) hX (run.t1 l + run.L l / run.X l)).congr
      fun t _ ↦ ?_).resize fun t _ ↦ ?_
    · congr 1
      field_simp
      ring
    · rw [Real.norm_eq_abs]
      exact H.hP.eta2_bound _
  have hZ := (hcomp.const_mul (run.zeta1T1 l)).sub_same
    (hprof2.const_mul (run.lam l * run.zetaAbs l (run.t1 l)))
  refine (hZ.size_mono ?_).weaken_ratio (rho := 1)
    (Ladder.WF_ofFn (fun _ _ ↦ MasterRun.ite_nonneg ?_) fun j _ ↦ H.X_pos j)
    (fun k hk _ ↦ ?_) (fun k _ _ ↦ by rw [one_mul])
  · obtain ⟨hlam0, hlam⟩ := H.lam_le l (by omega)
    rw [mul_one, abs_of_nonneg (mul_nonneg hlam0 hz.le)]
    refine add_le_add (H.zeta1T1_le l hl) ?_
    calc run.lam l * run.zetaAbs l (run.t1 l) * run.P.H2
        ≤ run.P.cLam * run.W.zetaHi * steerWeight run.P.cLam run.P.sStar run.varpi l *
            run.P.H2 :=
          mul_le_mul_of_nonneg_right hlam (zero_le_one.trans H.hP.one_le_H2)
      _ = _ := by ring
  · refine mul_nonneg ?_ (run.steerWeight_nonneg H l)
    have : 0 ≤ run.P.cLam * run.W.zetaHi * run.P.H2 :=
      mul_nonneg (mul_nonneg H.cLam_nonneg (by linarith [H.hW.zetaHi_gt]))
        (zero_le_one.trans H.hP.one_le_H2)
    linarith
  · rw [Ladder.L_append, Ladder.L_scale, Ladder.L_scale, Ladder.L_single, Ladder.L_single,
      one_mul, one_mul, one_mul, AffineCore.AmplitudeMatrixBoundStatement.v6c_L_ampAt]
    exact v5sl1_ratio_le H hl hk hz

end AffineCore

end
