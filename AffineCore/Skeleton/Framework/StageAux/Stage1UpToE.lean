/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.Conclusions

public import AffineCore.Skeleton.Framework.StageAux.Stage1UpTo
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.InstanceFacts
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
# Lemma S (e) up to the second planting

`e_upTo_two_of_conclusions` proves Lemma S (e), the window of the base angle `psi` and the bound
`|psidot| ≤ Cpsi`, up to `tIn 2`. Before the first planting the angle is `0`, and during the first
stage `psi = s* - arcsin Zsteer` stays in `[0, psiPlus]` with `psiPlus < 1/2` (`steerAngle_window`),
while its rate is the control, bounded by `Cpsi` (`psidot_window`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpToE

open Protocol Protocol.StageSetup StageAnalysis Stage1UpTo

/-- For a compatible design, `psiPlus < 1/2`. -/
theorem psiPlus_lt_half {W : StageWindows} {P : DesignParams} (hPW : P.Compatible W) :
    P.psiPlus < 1 / 2 := by
  unfold DesignParams.psiPlus
  linarith [hPW.sStar_le, hPW.zPlus_le]

/-- `Cpsi = 1 + 2 max 1 sigma0 s*^2 (H1p + cLam Lambda1^2 H2p)`. -/
private theorem Cpsi_eq (P : DesignParams) :
    P.Cpsi = 1 + 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) := rfl

/-- For an admissible design, `H1p ≥ 0` and `H2p ≥ 0`. -/
private theorem H1p_H2p_nonneg {P : DesignParams} (hP : P.Admissible) : 0 ≤ P.H1p ∧ 0 ≤ P.H2p :=
  ⟨(abs_nonneg _).trans (hP.eta_deriv_bound 0), (abs_nonneg _).trans (hP.eta2_deriv_bound 0)⟩

/-- On `[tIn 1, tIn 2)` the readout angle stays in the window of Lemma S (e). -/
private theorem steerAngle_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    {t : ℝ} (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn 1)
      ((Protocol.readout W P N1 k).tIn 2)) :
    let x := (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th t
    (Protocol.readout W P N1 k).psi t = x.psi ∧ x.M 0 = Mat2.rot x.psi ∧ 0 ≤ x.psi ∧
      x.psi ≤ P.psiPlus ∧
      Real.sqrt (1 - P.zPlus ^ 2) ≤
        (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P x 0) 1 ∧
      (Protocol.readout W P N1 k).phi 1 t = P.sStar - x.psi ∧
      (Protocol.readout W P N1 k).rho 1 t = 0 := by
  intro x
  obtain ⟨h1, h2⟩ := mem_window_of_mem_cut W P N1 k ht
  have hidx := hidx0 t h1 h2
  obtain ⟨etin, -, -, etb, -, etraj, eP⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have htw : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨etin ▸ h1, etb ▸ h2.le⟩
  obtain ⟨hM, hψ0, hψ1, hz2⟩ := psi_one_facts W P N1 k D hW hP hPW hN1 hC hbox t htw
  have hp := (Stage1Readout.P_zero W P N1 k).1
  have hpsi : (Protocol.readout W P N1 k).psi t = x.psi := by
    have h := Bridge.readout_psi_eq W P N1 k (by rw [← Protocol.tIn_zero]; exact h1) hidx
    rw [etraj] at h; exact h
  have hbr : |P.sStar - x.psi| ≤ Real.pi / 2 := by
    rw [abs_le]
    have := psiPlus_lt_half hPW
    have := hP.sStar_pos
    have := hPW.sStar_le
    constructor <;> nlinarith [Real.pi_gt_three]
  have hphi : (Protocol.readout W P N1 k).phi 1 t = P.sStar - x.psi := by
    have h := Bridge.readout_phi_eq W P N1 k hidx (0 : Fin 1)
    rw [etraj, eP] at h
    have := (Stage1Angles.zeta_eq_of_rot_psi hp hM).2 hbr
    rw [show (Protocol.readout W P N1 k).phi 1 t =
        (Protocol.readout W P N1 k).phi ((0 : Fin 1).val + 1) t
      from rfl, h]
    linarith
  have hrho : (Protocol.readout W P N1 k).rho 1 t = 0 := by
    have h := Bridge.readout_rho_eq W P N1 k hidx (0 : Fin 1)
    rw [etraj, eP] at h
    rw [show (Protocol.readout W P N1 k).rho 1 t =
        (Protocol.readout W P N1 k).rho ((0 : Fin 1).val + 1) t
      from rfl, h]
    exact Stage1Angles.rho_eq_zero hp hM
  exact ⟨hpsi, hM, hψ0, hψ1, hz2, hphi, hrho⟩

/-- A time in `[0, tIn 2)` is either before the first planting, with `psi = psidot = 0`, or in
`[tIn 1, tIn 2)`. -/
private theorem before_or_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 ((Protocol.readout W P N1 k).tIn 2)) :
    ((Protocol.readout W P N1 k).psi t = 0 ∧ (Protocol.readout W P N1 k).psidot t = 0) ∨
      t ∈ Ico ((Protocol.readout W P N1 k).tIn 1)
        ((Protocol.readout W P N1 k).tIn 2) := by
  by_cases hlt : t < (Protocol.readout W P N1 k).tIn 1
  · left
    have hlt' : t < (protocolData W.CS P N1 k).H0.tin := hlt
    exact ⟨Bridge.readout_psi_eq_of_lt W P N1 k hlt', Bridge.readout_psidot_eq_of_lt W P N1 k hlt'⟩
  · right
    exact ⟨not_lt.1 hlt, ht.2⟩

/-- The frozen values of the first stage are `z1 = sin s*` and `chi1 = 1`. -/
private theorem z1_chi1_one (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).z1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th = Real.sin P.sStar ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).chi1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th = 1 := by
  obtain ⟨htin, hta, ht1, htb⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hmem : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor := ⟨by linarith, ht1.trans htb⟩
  have hexpl := Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ hmem
  have hp := (Stage1Readout.P_zero W P N1 k).1
  unfold Protocol.StageSetup.z1 Protocol.StageSetup.chi1
  rw [Stage1Controls.preSteer_eq_virtualGrowth, hexpl, show (Fin.last 0 : Fin 1) = 0 from rfl,
    Stage1GrowthSet.zeta_arcState, hp, (Mat2.unitAt_coord _).1, Stage1Basics.norm_unitAt]
  exact ⟨rfl, rfl⟩

/-- On `[tIn 1, tIn 2)`, `|psidot| ≤ Cpsi`. -/
private theorem psidot_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    {t : ℝ} (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn 1)
      ((Protocol.readout W P N1 k).tIn 2)) :
    |(Protocol.readout W P N1 k).psidot t| ≤ P.Cpsi := by
  obtain ⟨h1, h2⟩ := mem_window_of_mem_cut W P N1 k ht
  have hidx := hidx0 t h1 h2
  obtain ⟨-, -, -, -, -, etraj, -⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  obtain ⟨-, _, -, -, hz2, -, -⟩ := steerAngle_window W P N1 k D hW hP hPW hN1 hC hidx0 hbox ht
  have hpd := Bridge.readout_psidot_eq W P N1 k (by rw [← Protocol.tIn_zero]; exact h1) hidx
  rw [etraj] at hpd
  rw [hpd]
  change |StageField.control (protocolData W.CS P N1 k).pr
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) t
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t)| ≤ P.Cpsi
  rw [Stage1Controls.control_one_eq, abs_neg, abs_div]
  obtain ⟨hH1, hH2⟩ := H1p_H2p_nonneg hP
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
  have hsin_le : Real.sin P.sStar ≤ P.sStar := Real.sin_le hP.sStar_pos.le
  have hσ0 : 0 < P.sigma0 := by
    change 0 < Real.sqrt P.A0
    exact Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hΛ := hP.Lambda1_pos
  have hcL := hP.cLam_pos
  have hpr : (protocolData W.CS P N1 k).pr = ⟨P.eta, P.eta2⟩ := Protocol.protocolData_pr W.CS P N1 k
  have hclock := Stage1Readout.clock_zero W P N1 k
  obtain ⟨hz1, hchi1⟩ := z1_chi1_one W P N1 k D hP hN1 hC
  have hlam := lam_mem_Icc hC
  have hlamMax : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax =
      P.cLam * P.Lambda1 * Real.sin P.sStar := by rfl
  set F := (Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
    (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
    (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hF
  have hFz : F.z1 = Real.sin P.sStar := hz1
  have hFc : F.chi1 = 1 := hchi1
  have hFl : F.lam = (Readout.stageSetup (protocolData W.CS P N1 k) 0).lam
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := rfl
  have hprof : Regularity.ProfileFacts (protocolData W.CS P N1 k).pr := by
    rw [hpr]; exact profileFacts_of_admissible hP
  have hZ :=
    (Regularity.hasDerivAt_Zsteer hprof (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock
    F t).deriv
  have hZdot : |StageField.Zdot (protocolData W.CS P N1 k).pr
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock F t| ≤
      P.sigma0 * Real.sin P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) := by
    unfold StageField.Zdot
    rw [hZ, hclock, hFz, hFc, hFl, hpr]
    simp only []
    set d1 := deriv P.eta (P.sigma0 * Real.sin P.sStar * (t - F.t1))
    set d2 := deriv P.eta2 (P.Lambda1 * (P.sigma0 * Real.sin P.sStar * (t - F.t1) - 1))
    set l := (Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
    have hd1b : |d1| ≤ P.H1p := hP.eta_deriv_bound _
    have hd2b : |d2| ≤ P.H2p := hP.eta2_deriv_bound _
    have hl0 : 0 ≤ l := hlam.1
    have hl1 : l ≤ P.cLam * P.Lambda1 * Real.sin P.sStar := hlamMax ▸ hlam.2
    have hA : |Real.sin P.sStar * (d1 * (P.sigma0 * Real.sin P.sStar))| ≤
        Real.sin P.sStar * (P.H1p * (P.sigma0 * Real.sin P.sStar)) := by
      rw [abs_mul, abs_mul, abs_of_pos hsin, abs_of_pos (mul_pos hσ0 hsin)]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd1b (mul_pos hσ0 hsin).le) hsin.le
    have hB : |l * 1 * (d2 * (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))| ≤
        P.cLam * P.Lambda1 * Real.sin P.sStar *
          (P.H2p * (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) := by
      rw [mul_one, abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_pos (mul_pos hΛ (mul_pos hσ0 hsin))]
      exact mul_le_mul hl1 (mul_le_mul_of_nonneg_right hd2b (mul_pos hΛ (mul_pos hσ0 hsin)).le)
        (mul_nonneg (abs_nonneg _) (mul_pos hΛ (mul_pos hσ0 hsin)).le) (by positivity)
    calc |-(Real.sin P.sStar * (d1 * (P.sigma0 * Real.sin P.sStar))) -
            l * 1 * (d2 * (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))|
        ≤ |Real.sin P.sStar * (d1 * (P.sigma0 * Real.sin P.sStar))| +
            |l * 1 * (d2 * (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))| := by
          rw [← neg_add', abs_neg]; exact abs_add_le _ _
      _ ≤ Real.sin P.sStar * (P.H1p * (P.sigma0 * Real.sin P.sStar)) +
            P.cLam * P.Lambda1 * Real.sin P.sStar *
              (P.H2p * (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) :=
          add_le_add hA hB
      _ = P.sigma0 * Real.sin P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) := by ring
  have hzP : P.zPlus ≤ 1 / 4 := hPW.zPlus_le
  have hzP0 : 0 ≤ P.zPlus := by
    unfold DesignParams.zPlus
    have := hP.one_le_H2
    positivity
  have hden : 1 / 2 ≤ |(Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t) 0) 1| := by
    have hq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - P.zPlus ^ 2) := by cega
    exact (hq.trans hz2).trans (le_abs_self _)
  have hK : 0 ≤ P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p := by positivity
  have hnum := hZdot
  have hσmax : P.sigma0 ≤ max 1 P.sigma0 := le_max_right _ _
  have hsin2 : Real.sin P.sStar ^ 2 ≤ P.sStar ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self hsin.le hsin_le
  calc |StageField.Zdot (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock F t| /
        |(Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t) 0) 1|
      ≤ (P.sigma0 * Real.sin P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p)) / (1 / 2) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden).trans
          (div_le_div_of_nonneg_right hnum (by norm_num))
    _ = 2 * P.sigma0 * Real.sin P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) := by ring
    _ ≤ 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) := by
        have := mul_le_mul hσmax hsin2 (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))
        nlinarith
    _ ≤ P.Cpsi := by rw [Cpsi_eq]; linarith

/-- Lemma S (e) up to `tIn 2`. -/
theorem e_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hε : 0 ≤ ε)
    (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    AngleBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tIn 2) := by
  have wf := fun t ht ↦ steerAngle_window W P N1 k D hW hP hPW hN1 hC hidx0 hbox (t := t) ht
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
  have hK : 0 ≤ P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p := by
    obtain ⟨h1, h2⟩ := H1p_H2p_nonneg hP
    have := hP.cLam_pos
    positivity
  have hCpsi : 0 ≤ P.Cpsi := by
    rw [Cpsi_eq]
    have : 0 ≤ 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))
        (sq_nonneg _)) hK
    linarith
  have hpsiPlus : 0 ≤ P.psiPlus := by
    unfold DesignParams.psiPlus DesignParams.zPlus
    have := hP.sStar_pos; have := hP.cLam_pos; have := hP.Lambda1_pos; have := hP.one_le_H2
    positivity
  have htp : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1)
      ((Protocol.readout W P N1 k).tIn 2),
      (Protocol.readout W P N1 k).thetaPair 0 1 t = P.sStar := by
    intro t ht
    obtain ⟨hpsi, -, -, -, -, hphi, -⟩ := wf t ht
    unfold SkeletonReadout.thetaPair
    rw [show (Protocol.readout W P N1 k).tilt 1 t =
        (Protocol.readout W P N1 k).phi 1 t from ite_eq_right one_ne_zero,
      show (Protocol.readout W P N1 k).tilt 0 t =
        -(Protocol.readout W P N1 k).psi t from ite_eq_left rfl, hphi, hpsi]
    ring
  obtain ⟨-, -, -, etB, etIn2, -, -⟩ := readout_times_one W P N1 k
  refine ⟨htp, ?_, ?_, ?_, ?_, psiPlus_lt_half hPW, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl hpb
    exact absurd (plantedBefore_tIn_two_le hpb) (by omega)
  · intro i l hi hl hpi hpl t hti _
    have hi1 : i = 1 := le_antisymm (plantedBefore_tIn_two_le hpi) hi
    have hl1 : l = 1 := le_antisymm (plantedBefore_tIn_two_le hpl) hl
    subst hi1; subst hl1
    rw [sub_self, abs_zero]; exact hε
  · intro l hl hpb t ht
    have hl1 : l = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hl
    subst hl1
    rw [htp t ht]
    exact ⟨le_rfl, by nlinarith [hP.sStar_pos]⟩
  · intro t ht
    rcases before_or_window W P N1 k ht with ⟨h0, -⟩ | hw
    · rw [h0, abs_zero]; exact hpsiPlus
    · obtain ⟨hpsi, -, h0, h1, -⟩ := wf t hw
      rw [hpsi, abs_of_nonneg h0]; exact h1
  · intro t ht
    obtain ⟨hpsi, -, h0, h1, -⟩ := wf t ht
    rw [hpsi]; exact ⟨h0, h1⟩
  · intro t ht
    exfalso
    have h3 : t < (Protocol.readout W P N1 k).tIn 2 := ht.2
    have h4 := ht.1
    rw [etIn2] at h3
    rw [etB] at h4
    linarith
  · intro hpb
    exact absurd (plantedBefore_tIn_two_le hpb) (by omega)
  · intro t ht
    rcases before_or_window W P N1 k ht with ⟨-, h0⟩ | hw
    · rw [h0, abs_zero]; exact hCpsi
    · exact psidot_window W P N1 k D hW hP hPW hN1 hC hidx0 hbox hw
  · intro q hq hpb t ht
    have hq1 : q = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hq
    subst hq1
    have hSG : (Protocol.readout W P N1 k).sigma (1 - 1) *
        (Protocol.readout W P N1 k).Gam P N1 k 1 =
        P.A0 * Real.sin P.sStar := by
      rw [show (1 - 1 : ℕ) = 0 from rfl, Bridge.readout_sigma_zero, Stage1Readout.Gam_one]
      unfold DesignParams.sigma0
      rw [← mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hP.one_le_A0)]
    have hG : (Protocol.readout W P N1 k).calG P N1 k 1 t = P.A0 * Real.sin P.sStar := by
      unfold SkeletonReadout.calG
      rw [Finset.sum_range_one, show (Protocol.readout W P N1 k).ramp P N1 k 0 t =
          1 from ite_eq_left rfl,
        show (Protocol.readout W P N1 k).Aamp P N1 0 t = P.A0 from ite_eq_left rfl, htp t ht]
      ring
    have hpos : 0 < P.A0 * Real.sin P.sStar := mul_pos (zero_lt_one.trans_le hP.one_le_A0) hsin
    obtain ⟨-, -, -, -, -, -, hrho⟩ := wf t ht
    refine ⟨by rw [hG]; exact hpos, ?_, fun _ ↦ ?_, ?_⟩
    · rw [hG, hSG]; nlinarith
    · rw [hG, show (Protocol.readout W P N1 k).sigma 0 =
          (Protocol.readout W P N1 k).sigma (1 - 1) from rfl, hSG]
    · rw [hrho, abs_zero]
      refine le_trans ?_ (le_max_right _ _)
      change 0 ≤ Real.log W.zetaHi
      exact Real.log_nonneg (by linarith [hW.zetaHi_gt])

end Stage1UpToE
end StageAux
end Skeleton
end AffineCore
