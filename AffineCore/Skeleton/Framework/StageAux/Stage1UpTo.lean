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
import AffineCore.Skeleton.Framework.StageAux.Stage1Isometry

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
public import AffineCore.Skeleton.Framework.StageAux.Stage1Terminal
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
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
import Mathlib.Tactic.Basify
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
# The facts of Lemma S up to the second planting

The base of the induction of Lemma S: from the conclusions of the first stage, the clauses of
`ReadoutFactsUpTo` hold up to the planting time `tIn 2` of the second layer. Before `tIn 2` only the
first layer is planted (`plantedBefore_tIn_two_le`), so each clause reduces to facts about the
explicit first stage: (W) holds vacuously, (f) the flow maps, the ramp-up, (d) the landing with the
constants `dConsts`, (c) the windows of the tilt and amplitudes along the first trajectory
(`Theta_one_facts`, `psi_one_facts`), and the no-default clause.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpTo

open Protocol Protocol.StageSetup StageAnalysis

/-- Before `tIn 2`, only layers `j ≤ 1` can be planted. -/
theorem plantedBefore_tIn_two_le {S : SkeletonReadout} {j : ℕ} (h : PlantedBefore S (S.tIn 2) j) :
    j ≤ 1 := by
  by_contra hj
  exact absurd (h 2 (by omega) (by omega)) (lt_irrefl _)

/-- The readout times and scale of layer `1` are those of stage `0`, and layer `2` is planted at
`tB 0`. -/
theorem readout_times_one (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 1 = Readout.tIn (protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tA 1 = Readout.tA (protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tOne 1 = Readout.tOne (protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tB 1 = Readout.tB (protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tIn 2 = Readout.tB (protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).sigma 0 = P.sigma0 ∧
    (Protocol.readout W P N1 k).sigma 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  rw [Bridge.readout_tIn_succ, Protocol.tIn_succ]

/-- A time in `[tIn 1, tIn 2)` lies in the window of stage `0`. -/
theorem mem_window_of_mem_cut (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2)) :
    Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t ∧ t < Readout.tB (protocolData W.CS P N1 k) 0 := by
  obtain ⟨e1, -, -, -, e2, -, -⟩ := readout_times_one W P N1 k
  refine ⟨e1 ▸ ht.1, ?_⟩
  rw [← e2]
  exact ht.2

/-- Lemma S (W) holds up to `tIn 2`. -/
theorem W_upTo_two (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : CoreVorticityLowerBoundUpTo W P ε N1 k S (S.tIn 2) := by
  intro n hn hpb
  exact absurd (plantedBefore_tIn_two_le hpb) (by omega)

/-- Lemma S (f), the flow maps, holds up to `tIn 2`. -/
theorem f_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0) :
    FlowMapBoundsUpTo W P N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tIn 2) := by
  have key : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2),
      (Protocol.readout W P N1 k).M 1 t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).M 0 ∧
      (Protocol.readout W P N1 k).Minv 1 t =
        Mat2.transpose (Mat2.cotrans
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).M 0)) ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).M 0 =
        Mat2.rot ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_window_of_mem_cut W P N1 k ht
    have hidx := hidx0 t h1 h2
    obtain ⟨-, -, -, -, -, etraj, -⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
    refine ⟨?_, ?_, Stage1Terminal.traj_M_eq_rot W P hP N1 hN1 k D hC t ⟨h1, h2.le⟩⟩
    · have h := Bridge.readout_M_eq W P N1 k hidx (0 : Fin 1)
      rw [etraj] at h; exact h
    · have h := Bridge.readout_Minv_eq W P N1 k hidx (0 : Fin 1)
      rw [etraj] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hpb t ht
    have hj1 : j = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hj
    subst hj1
    obtain ⟨hM, hMinv, hrot⟩ := key t ht
    obtain ⟨-, -, hinv1, hinv2⟩ := Stage1Isometry.of_rot hrot
    rw [hM, hMinv]
    exact ⟨hinv2, hinv1, by rw [hrot]; exact Mat2.det_rot _⟩
  · intro t ht
    obtain ⟨hM, hMinv, hrot⟩ := key t ht
    obtain ⟨hn1, hn2, -, -⟩ := Stage1Isometry.of_rot hrot
    rw [hM, hMinv]
    exact ⟨hn1, hn2⟩
  · intro m hm hpb
    exact absurd (plantedBefore_tIn_two_le hpb) (by omega)

/-- The ramp-up clause holds up to `tIn 2`. -/
theorem ramp_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (D : StageRunData 0) (hP : P.Admissible) (hε : 0 ≤ ε) (hN1 : 1 ≤ N1)
    (hL1 : 1 ≤ logGain P N1 k 1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0) :
    RampUpBoundsUpTo P ε N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tIn 2) := by
  intro m hm hpb t ht
  have hm1 : m = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hm
  subst hm1
  rw [Stage1Readout.Gam_one] at ht
  have hσ0 : 0 < P.sigma0 := by
    change 0 < Real.sqrt P.A0
    exact Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hΓ : 0 < P.sigma0 * Real.sin P.sStar :=
    mul_pos hσ0 (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
      (by linarith [hP.sStar_lt_one, Real.pi_gt_three]))
  obtain ⟨htin, htaT1, ht1b, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hta := Stage1Terminal.ta_ge W P hP N1 hN1 k hL1 D hC
  have etin : (Protocol.readout W P N1 k).tIn 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin := rfl
  rw [etin] at ht
  have htG : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨ht.1, ht.2.trans hta⟩
  have htb : t < (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := by
    have := Stage1Run.tb0_eq W P N1 k
    have hpos : 0 < (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) := by
      have := hP.Lambda1_pos; positivity
    linarith [htG.2, htaT1]
  have hidx := hidx0 t ht.1 htb
  obtain ⟨-, -, -, -, -, etraj, -⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have hΘ : (Protocol.readout W P N1 k).Theta 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 := by
    have h := Bridge.readout_Theta_eq W P N1 k hidx (0 : Fin 1)
    rw [etraj] at h; exact h
  have hΩ : (Protocol.readout W P N1 k).Omega 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Omega 0 := by
    have h := Bridge.readout_Omega_eq W P N1 k hidx (0 : Fin 1)
    rw [etraj] at h; exact h
  have hthor : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).thor :=
    ⟨ht.1, (htG.2.trans htaT1).trans (ht1b.trans hC.tb_le_thor)⟩
  have hexpl := Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC t hthor
  have htraj : (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th t =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).virtualGrowth (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th t :=
    traj_eq_growth hC htG
  set E :=
    Real.exp (P.sigma0 * Real.sin P.sStar *
        (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))
  set q := N1 ^ (-((k 1 : ℝ) + seedSlack))
  have hqpos : 0 < q := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN1) _
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : E ≤ Real.exp 1 := by
    apply Real.exp_le_exp.2
    have h1 : P.sigma0 * Real.sin P.sStar *
        (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin) ≤
        P.sigma0 * Real.sin P.sStar * (P.sigma0 * Real.sin P.sStar)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΓ.le
    rw [mul_inv_cancel₀ hΓ.ne'] at h1
    exact h1
  have hTheta :
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 = -q * E := by
    cas
  have hOmega :
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Omega 0 = N1 / P.sigma0 * (-q * E) := by
    cas
  have hseed : thetaSeed P N1 k 1 = -q := rfl
  rw [hΘ, hΩ, hTheta, hOmega, hseed]
  have hnegE : -q * E < 0 := by nlinarith
  refine ⟨hnegE, ?_, ?_⟩
  · rw [abs_of_neg hnegE, abs_neg, abs_of_pos hqpos]
    have hε1 : Real.exp 1 ≤ Real.exp (1 + ε) := Real.exp_le_exp.2 (by linarith)
    calc -(-q * E) = q * E := by ring
      _ ≤ q * Real.exp (1 + ε) := mul_le_mul_of_nonneg_left (hE1.trans hε1) hqpos.le
      _ = Real.exp (1 + ε) * q := mul_comm _ _
  · have eN : N P N1 1 = N1 := rfl
    have eσ : (Protocol.readout W P N1 k).sigma 0 = P.sigma0 := rfl
    rw [eN, eσ, abs_mul, abs_of_pos (div_pos (zero_lt_one.trans_le hN1) hσ0)]
    have h0 : 0 ≤ N1 / P.sigma0 * |-q * E| := by positivity
    nlinarith

/-- The hypothesis constants used for Lemma S (d) up to the second planting: all zero except the
scale separation `ε`. -/
private def dConsts (W : StageWindows) (P : DesignParams) (ε : ℝ) : StageAnalysis.HypConsts :=
  { CK := 0, zeta2Floor := 0, lenLo := 0, lenHi := 0, psiMax := 0, psiTol := 0, sigmaSep := ε,
    lenStage := 0, rhoLandLo := 0, rhoLandHi := 0, gainLo := Real.exp (1 + Real.log 2),
    gainHi := Real.exp (2 + 1 / P.Lambda1), clockLo := W.cSig, clockHi := W.CSig, aTolLand := ε,
    varthetaLandLo := 0, varthetaUpTol := 0, c1 := 0, c2 := 0, OmegaLandLo := 0, OmegaLandHi := 0,
    omegaRate := fun _ _ _ ↦ 0, rhoRate := fun _ _ _ ↦ 0, logPRate := fun _ _ _ ↦ 0,
    aRate := fun _ _ _ ↦ 0, phiPast := 0, OmegaPast := 0, shearMassTol := 0 }

/-- Lemma S (d) holds up to `tIn 2`, given the bounds on `A0` and the clock windows. -/
theorem d_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hε : 0 < ε)
    (hN1 : 1 ≤ N1) (hL1 : 1 ≤ logGain P N1 k 1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hA0_anchor : P.A0 ≤ ε * (Real.exp (1 + Real.log 2) * N1 ^ beta))
    (hA0_sep : P.A0 ≤ ε ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta))
    (hA0_cube : P.A0 ^ 3 ≤ Real.exp (1 + Real.log 2) * N1 ^ beta)
    (hA0_top : Real.exp (2 + 1 / P.Lambda1) * N1 ^ beta + P.A0 ≤ W.CSig * N1 ^ beta)
    (hcSig : W.cSig ≤ Real.exp (1 + Real.log 2)) :
    VorticityScaleBoundsUpTo W P ε N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2) := by
  have hT := Stage1Terminal.firstStageTerminal_of_conclusions W P N1 k (dConsts W P ε)
      D hW hP hPW hN1
    hL1 hC hbox hA0_anchor hA0_sep hA0_cube hA0_top hcSig le_rfl le_rfl hε.le hε.le
  obtain ⟨-, -, -, etB, etIn2, eσ0, eσ1⟩ := readout_times_one W P N1 k
  have hσ0 : 0 < P.sigma0 := by
    change 0 < Real.sqrt P.A0
    exact Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hσ1 := hT.sigma_pos
  have hempty : ∀ {t : ℝ}, t ∈
      Ico ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tIn 2) → False := by
    grind
  obtain ⟨-, -, -, -, -, etraj, eP⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have hΩtb : (Protocol.readout W P N1 k).Omega 1 ((Protocol.readout W P N1 k).tB 1) = 0 := by
    rw [etB]
    have h := Bridge.readout_Omega_at_tB W P N1 k hidx1 (0 : Fin 1)
    rw [etraj] at h
    exact h.trans (traj_landing hC)
  have hAtb : (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) =
      N1 * Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 0 := by
    have hz : (Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tB 1) = e 1 := by
      rw [etB]
      have h := Bridge.readout_zeta_at_tB W P N1 k hidx1 (0 : Fin 1)
      rw [etraj, eP] at h
      exact h.trans (Stage1Terminal.zeta_tb W P hP hPW N1 hN1 k D hC hbox)
    have hΘ : (Protocol.readout W P N1 k).Theta 1 ((Protocol.readout W P N1 k).tB 1) =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 := by
      rw [etB]
      have h := Bridge.readout_Theta_at_tB W P N1 k hidx1 (0 : Fin 1)
      rw [etraj] at h; exact h
    change N P N1 1 * ‖(Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tB 1)‖ *
        -((Protocol.readout W P N1 k).Theta 1 ((Protocol.readout W P N1 k).tB 1)) = N1 * -( _ )
    rw [hz, hΘ]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this]
    change N1 * 1 * _ = _
    ring
  refine ⟨?_, ?_, ?_, ?_, eσ0, ?_⟩
  · intro n hn hpb
    have hn1 : n = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hn
    subst hn1
    exact ⟨hΩtb, fun hpb2 ↦ absurd (plantedBefore_tIn_two_le hpb2) (by omega)⟩
  · intro j hj hpb
    have hj1 : j = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hj
    subst hj1
    exact ⟨fun hpb2 ↦ absurd (plantedBefore_tIn_two_le hpb2) (by omega),
      fun t ht ↦ (hempty ht).elim⟩
  · intro n hn hpb
    exact absurd (plantedBefore_tIn_two_le hpb) (by omega)
  · intro j hj hpb
    have hj1 : j = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hj
    subst hj1
    have eN : N P N1 1 = N1 := rfl
    rw [eN, eσ1, hAtb]
    have hclock := hT.clock
    have hsep := hT.sep
    have hA := hT.Aratio
    simp only [dConsts] at hclock hsep hA
    have hσ1sq :
        0 < ((Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) ^ 2 := pow_pos hσ1 2
    rw [le_div_iff₀ hσ1sq, div_le_iff₀ hσ1sq] at hA
    refine ⟨hclock.1, hclock.2, by linarith [hA.1], by linarith [hA.2], fun t ht ↦ (hempty ht).elim,
      ?_, ?_⟩
    · change ε⁻¹ * (Protocol.readout W P N1 k).sigma 0 ≤ _
      rw [eσ0, inv_mul_le_iff₀ hε]
      exact hsep.1
    · change (Protocol.readout W P N1 k).sigma 0 ^ 3 ≤ _
      rw [eσ0]
      exact hsep.2
  · intro j hpb
    have hj := plantedBefore_tIn_two_le hpb
    rcases Nat.lt_or_ge j 1 with h0 | h1
    · have : j = 0 := by omega
      subst this
      rw [eσ0]; exact hσ0
    · have : j = 1 := by omega
      subst this
      rw [eσ1]; exact hσ1

/-- Up to the hit the first trajectory is the explicit arc state. -/
theorem traj_pre_explicit (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ t ∈ Icc (Readout.stageSetup
      (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t =
        Stage1GrowthSet.arcState (N1 / P.sigma0)
          (-(N1 ^ (-((k 1 : ℝ) + seedSlack))) *
            Real.exp (P.sigma0 * Real.sin P.sStar *
              (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))) := by
  intro t ht
  obtain ⟨-, -, ht1b, htbT⟩ := Stage1Run.times0 W P hP N1 k D hC
  have hpre := traj_eq_pre hC ht
  rw [Stage1Controls.preSteer_eq_virtualGrowth,
    Stage1Run.virtualGrowth0_eq W P hP N1 hN1 k D hC _ ⟨ht.1, ht.2.trans (ht1b.trans htbT)⟩] at hpre
  exact hpre

/-- The times of the first stage: positive rate, `tin < ta`, `t1 = ta + 1/Gam` and the steer
length. -/
theorem times_one (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hP : P.Admissible)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    0 < P.sigma0 * Real.sin P.sStar ∧ (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin <
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) <
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := by
  obtain ⟨-, -, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨htin, -, -, -⟩ := Stage1Run.times0 W P hP N1 k D hC
  have ht1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) := by
    rfl
  have htb := Stage1Run.tb0_eq W P N1 k
  refine ⟨hΓ, htin, ht1, htb, ?_⟩
  rw [htb]
  have hΛ := hP.Lambda1_pos
  have : 1 / (P.sigma0 * Real.sin P.sStar) <
      (1 + 1 / P.Lambda1) / (P.sigma0 * Real.sin P.sStar) := by
    apply div_lt_div_of_pos_right _ hΓ
    have : 0 < 1 / P.Lambda1 := by positivity
    linarith
  linarith

/-- Arithmetic for the first landing: from the ratio and size windows, `T ≤ |a| ≤ e^{2 + 1/Λ} T`. -/
private theorem dip_arith {a d b T Λ : ℝ} (ha : a < 0) (hd : d < 0) (hΛ : 0 < Λ) (hT : 0 < T)
    (hlo : 2 / 3 ≤ a / d) (hhi : a / d ≤ 1 + 1 / Λ) (hho_lo : 2 * |b| ≤ |d|)
    (hho_hi : |d| ≤ Real.exp 1 * |b|) (hb : |b| = T * Real.exp 1) :
    |a| ≤ Real.exp (2 + 1 / Λ) * T ∧ T ≤ |a| := by
  have habs : |a| = a / d * |d| := by grind
  have hd0 : 0 ≤ |d| := abs_nonneg _
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rw [hb] at hho_lo hho_hi
  constructor
  · rw [habs]
    have h1 : a / d * |d| ≤ (1 + 1 / Λ) * (Real.exp 1 * (T * Real.exp 1)) :=
      mul_le_mul hhi hho_hi hd0 (by positivity)
    have h2 : 1 + 1 / Λ ≤ Real.exp (1 / Λ) := by
      have := Real.add_one_le_exp (1 / Λ); linarith
    have h3 : (1 + 1 / Λ) * (Real.exp 1 * (T * Real.exp 1)) ≤
        Real.exp (1 / Λ) * (Real.exp 1 * (T * Real.exp 1)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : Real.exp (1 / Λ) * (Real.exp 1 * (T * Real.exp 1)) = Real.exp (2 + 1 / Λ) * T := by
      cas
    linarith
  · rw [habs]
    have h1 : 2 / 3 * (2 * (T * Real.exp 1)) ≤ a / d * |d| :=
      mul_le_mul hlo hho_lo (by positivity) (by linarith)
    nlinarith

/-- On the pre-steering piece of the first trajectory, `Theta` is an explicit exponential, and
after the hit `|Theta|` grows from `N1^{β - 1}`. -/
private theorem Theta_one_pre (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    (∀ t ∈ Icc (Readout.stageSetup
        (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 =
        -N1 ^ (-((k 1 : ℝ) + seedSlack)) * Real.exp (P.sigma0 * Real.sin P.sStar *
          (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin))) ∧
    (∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Theta 0| =
          N1 ^ (beta - 1) * Real.exp (P.sigma0 * Real.sin P.sStar *
            (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th))) ∧
    |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0| = N1 ^ (beta - 1) * Real.exp 1 := by
  obtain ⟨hΓ, htin, ht1, htb, hdip⟩ := times_one W P N1 k D hP hC
  set Γ := P.sigma0 * Real.sin P.sStar
  set q := N1 ^ (-((k 1 : ℝ) + seedSlack))
  set T := N1 ^ (beta - 1)
  have hN1pos : 0 < N1 := zero_lt_one.trans_le hN1
  have hqpos : 0 < q := Real.rpow_pos_of_pos hN1pos _
  have hTpos : 0 < T := Real.rpow_pos_of_pos hN1pos _
  have hΛ := hP.Lambda1_pos
  have hexpl := traj_pre_explicit W P N1 k D hP hN1 hC
  have hΘpre :
      ∀ t ∈ Icc (Readout.stageSetup
        (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 =
        -q * Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
    intro t ht; rw [hexpl t ht, Stage1GrowthSet.Theta_arcState]
  have hta1 : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈
      Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) :=
    ⟨htin.le, by rw [ht1]; exact le_add_of_nonneg_right (by positivity)⟩
  have hhit :
      q *
      Real.exp
      (Γ * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) =
      T := by
    have h := traj_hit hC
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target =
        T from (Stage1Run.inp0_seed_target W P N1 k).2.1] at h
    have h2 :
        Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) (Fin.last 0) =
        q *
          Real.exp
          (Γ * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) := by
      change -(((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) = _
      rw [hΘpre _ hta1]; ring
    rw [← h2, h]
  have hΘblend :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Theta 0| =
          T *
          Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) := by
    intro t ht
    have hE : Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) =
        Real.exp
          (Γ * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th -
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin)) *
          Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hΘpre t ⟨htin.le.trans ht.1, ht.2⟩, ← hhit, hE, neg_mul, abs_neg, ← mul_assoc,
      abs_of_pos (by positivity)]
  have hΘt1 : |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0| = T * Real.exp 1 := by
    grind
  exact ⟨hΘpre, hΘblend, hΘt1⟩

/-- Along the first trajectory, `Theta < 0`, `|Theta|` is bounded, and after the hit
`-Theta ≥ N1^{β - 1}`. -/
private theorem Theta_one_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    ∀ t ∈ Icc (Readout.stageSetup
      (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).Theta 0 < 0 ∧
      |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Theta 0| ≤
          Real.exp (2 + 1 / P.Lambda1) * N1 ^ (beta - 1) ∧
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤ t →
          N1 ^ (beta - 1) ≤
          |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0|) := by
  obtain ⟨hΘpre, hΘblend, hΘt1⟩ := Theta_one_pre W P N1 k D hP hN1 hC
  obtain ⟨hΓ, htin, ht1, htb, hdip⟩ := times_one W P N1 k D hP hC
  set Γ := P.sigma0 * Real.sin P.sStar
  set q := N1 ^ (-((k 1 : ℝ) + seedSlack))
  set T := N1 ^ (beta - 1)
  have hN1pos : 0 < N1 := zero_lt_one.trans_le hN1
  have hqpos : 0 < q := Real.rpow_pos_of_pos hN1pos _
  have hTpos : 0 < T := Real.rpow_pos_of_pos hN1pos _
  have hΛ := hP.Lambda1_pos
  have R := Stage1Terminal.traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  have hΛeq : (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam = P.Lambda1 :=
    Stage1Run.inp0_Lam W P N1 k
  have hF := R.first_record
  have hsand := Stage1SteerGlue.abs_Theta_sandwich hF
  have htd : (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + 1 / Γ ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
        (min ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th + 1 / Γ)) :=
    ⟨le_add_of_nonneg_right (by positivity), le_min hdip.le le_rfl⟩
  have hτ : Γ * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th + 1 / Γ - (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) = 1 := by
    grind
  obtain ⟨hho_lo, hho_hi⟩ := Stage1SteerGlue.handoff_size hF rfl htd hτ
  have hsmall := Stage1Run.dip_small W hW P hP hPW N1 k
  have hsmall_le := Stage1Run.dip_small_le W hW P hP hPW N1 k
  have hdipw := R.dip_chi_window hdip hsmall
  intro t ht
  rcases le_or_gt t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hpre | hsteer
  · have hΘ := hΘpre t ⟨ht.1, hpre⟩
    have hneg :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).Theta 0 < 0 := by
      cas
    refine ⟨hneg, ?_, ?_⟩
    · rcases lt_or_ge t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hg | hb
      · have h := traj_before_hit hC t ⟨ht.1, hg⟩
        rw [show (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.target =
            T from (Stage1Run.inp0_seed_target W P N1 k).2.1] at h
        have hP' : |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).Theta 0| =
            Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t) (Fin.last 0) := by
          rw [abs_of_neg hneg]; rfl
        rw [hP']
        have : T ≤ Real.exp (2 + 1 / P.Lambda1) * T := by
          have : 1 ≤ Real.exp (2 + 1 / P.Lambda1) := Real.one_le_exp (by positivity)
          nlinarith
        linarith
      · rw [hΘblend t ⟨hb, hpre⟩]
        have hE :
            Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) ≤
            Real.exp (2 + 1 / P.Lambda1) := by
          apply Real.exp_le_exp.2
          have h1 :
              Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
                (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) ≤ Γ * (1 / Γ) :=
            mul_le_mul_of_nonneg_left (by rw [ht1] at hpre; linarith) hΓ.le
          rw [mul_one_div_cancel hΓ.ne'] at h1
          have : 0 < 1 / P.Lambda1 := by positivity
          linarith
        calc T *
              Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
                (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) ≤
              T * Real.exp (2 + 1 / P.Lambda1) :=
            mul_le_mul_of_nonneg_left hE hTpos.le
          _ = Real.exp (2 + 1 / P.Lambda1) * T := mul_comm _ _
    · intro hb
      rw [hΘblend t ⟨hb, hpre⟩]
      have :
          1 ≤
          Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) :=
        Real.one_le_exp (mul_nonneg hΓ.le (by linarith))
      nlinarith
  · rcases le_or_gt t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th + 1 / Γ) with hfirst | hdip'
    · have htI :
          t ∈
          Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (min ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th + 1 / Γ)) :=
        ⟨hsteer.le, le_min ht.2 hfirst⟩
      obtain ⟨hlo, hhi⟩ := hsand t htI
      have hneg :
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0 < 0 := (Stage1SteerGlue.handoff_init hF htI).1
      have hE :
          Real.exp (Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        have h1 :
            Γ * (t - (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) ≤ Γ * (1 / Γ) :=
          mul_le_mul_of_nonneg_left (by linarith) hΓ.le
        rwa [mul_one_div_cancel hΓ.ne'] at h1
      refine ⟨hneg, ?_, fun _ ↦ ?_⟩
      · have : |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).Theta 0| ≤
            Real.exp 1 * (T * Real.exp 1) := by
          rw [← hΘt1]
          exact hhi.trans (mul_le_mul_of_nonneg_right hE (abs_nonneg _))
        have h2 : Real.exp 1 * (T * Real.exp 1) = Real.exp 2 * T := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
        have h3 : Real.exp 2 ≤ Real.exp (2 + 1 / P.Lambda1) :=
          Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
        nlinarith
      · have :
            T ≤
            |((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th)).Theta 0| := by
          rw [hΘt1]
          have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          nlinarith
        exact this.trans hlo
    · have htD :
          t ∈
          Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th + 1 / Γ)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) := ⟨hdip'.le, ht.2⟩
      obtain ⟨hneg, hχlo, hχhi⟩ := hdipw t htD
      have hnegd :
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th + 1 / Γ)).Theta 0 < 0 :=
        (Stage1SteerGlue.handoff_init hF htd).1
      have hχhi' :
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0) /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th + 1 / Γ)).Theta 0) ≤ 1 + 1 / P.Lambda1 := by
        rw [hΛeq] at hχhi
        have : Γ * (1 / (P.Lambda1 * Γ)) = 1 / P.Lambda1 := by grind
        linarith
      have hχlo' :
          2 / 3 ≤
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t).Theta 0) /
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th + 1 / Γ)).Theta 0) := by linarith
      obtain ⟨hA, hB⟩ := dip_arith hneg hnegd hΛ hTpos hχlo' hχhi' hho_lo hho_hi hΘt1
      exact ⟨hneg, hA, fun _ ↦ hB⟩

/-- Along the first trajectory, the flow map is `rot psi`, `psi` stays in its window and the
vertical covector component is at least `sqrt (1 - zPlus^2)`. -/
theorem psi_one_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hN1 : 1 ≤ N1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    ∀ t ∈ Icc (Readout.stageSetup
      (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).M 0 =
        Mat2.rot ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th t).psi ∧
      0 ≤ ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∧
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).psi ≤ P.psiPlus ∧
      Real.sqrt (1 - P.zPlus ^ 2) ≤
        (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t) 0) 1 := by
  have hcLam : 3 / 2 < P.cLam := lt_trans hW.vbar_gt hPW.vbar_lt_cLam
  have hH2 : 1 ≤ P.H2 := hP.one_le_H2
  have hΛge := hPW.Lambda1_ge
  have hs8 := hPW.sStar_le
  have hz4 := hPW.zPlus_le
  obtain ⟨hsin, -, _⟩ := Stage1Run.rate_pos hP
  obtain ⟨hp, -, -⟩ := Stage1Run.P0_facts W P N1 k
  have hM := Stage1Terminal.traj_M_eq_rot W P hP N1 hN1 k D hC
  have hzPlus : P.zPlus = P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := rfl
  have hs0 := hP.sStar_pos
  have hsz : Real.sin P.sStar ≤ P.zPlus := by
    rw [hzPlus]
    have h1 : 3 / 2 * 1 ≤ P.cLam * P.H2 := mul_le_mul hcLam.le hH2 zero_le_one (by linarith)
    have h2 : 3 ≤ P.Lambda1 := by linarith
    have h3 : 3 / 2 * 1 * 3 ≤ P.cLam * P.H2 * P.Lambda1 :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    have h4 : 1 ≤ P.cLam * P.Lambda1 * P.H2 := by nlinarith
    calc Real.sin P.sStar = 1 * Real.sin P.sStar := (one_mul _).symm
      _ ≤ P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := mul_le_mul_of_nonneg_right h4 hsin.le
  have hcZl : (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax * P.H2 ≤ P.zPlus := by
    rw [Stage1Run.inp0_lamMax W P N1 k, hzPlus]; exact le_of_eq (by ring)
  have hψP : 0 ≤ P.psiPlus := by
    change 0 ≤ P.sStar + 6 / 5 * P.zPlus
    linarith [hsin.le.trans hsz]
  have R := Stage1Terminal.traj_steerRun W P hP hPW N1 hN1 k D hC hbox
  have hpw := R.psi_window (cZ := P.zPlus) (psiPlus := P.psiPlus) hsz hcZl hz4 le_rfl
  have hexpl := traj_pre_explicit W P N1 k D hP hN1 hC
  intro t ht
  refine ⟨hM t ht, ?_⟩
  rcases le_or_gt t ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hpre | hsteer
  · have hψ0 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi = 0 := by
      rw [hexpl t ⟨ht.1, hpre⟩]
      exact (Stage1Run.pins_of_arcState
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P hp _ _).1
    have hζ2 :
        (Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th t) 0) 1 = Real.cos P.sStar := by
      rw [Stage1SteerGlue.zeta_snd_eq hp (hM t ht), hψ0, sub_zero]
    rw [hψ0, hζ2]
    refine ⟨le_rfl, hψP, ?_⟩
    have hpi := Real.pi_gt_three
    rw [Real.cos_eq_sqrt_one_sub_sin_sq (by linarith) (by linarith)]
    apply Real.sqrt_le_sqrt
    nlinarith [hsin.le, hsz]
  · obtain ⟨-, hψ, hfloor⟩ := hpw t ⟨hsteer.le, ht.2⟩
    exact ⟨hψ.1, hψ.2, hfloor⟩

/-- Lemma S (c) holds up to `tIn 2`. -/
theorem c_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hε : 0 ≤ ε)
    (hN1 : 1 ≤ N1) (hL1 : 1 ≤ logGain P N1 k 1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
      t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k)
    (hz2 : W.zeta2Lo ≤ Real.sqrt (1 - P.zPlus ^ 2)) (hGhi : 2 + 1 / P.Lambda1 ≤ W.Ghi)
    (hCTheta : Real.exp (W.Ghi + ε) ≤ W.CTheta) :
    CovectorAmplitudeBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2) := by
  intro j hj hpb
  have hj1 : j = 1 := le_antisymm (plantedBefore_tIn_two_le hpb) hj
  subst hj1
  have hs8 := hPW.sStar_le
  have hz4 := hPW.zPlus_le
  obtain ⟨_, _, hΓ⟩ := Stage1Run.rate_pos hP
  obtain ⟨hp, -, -⟩ := Stage1Run.P0_facts W P N1 k
  obtain ⟨_, etA, -, etB, _, -, -⟩ := readout_times_one W P N1 k
  obtain ⟨-, -, -, -, -, etraj, eP⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) 0
  have hN1pos : 0 < N1 := zero_lt_one.trans_le hN1
  have hbeta : beta - 1 = -(7 / 8 : ℝ) := by unfold beta; norm_num
  have hψf := psi_one_facts W P N1 k D hW hP hPW hN1 hC hbox
  have hΘf := Theta_one_facts W P N1 k D hW hP hPW hN1 hC hbox
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [Stage1Readout.Gam_one]
    exact Stage1Terminal.ta_ge W P hP N1 hN1 k hL1 D hC
  obtain ⟨h1, h2⟩ := mem_window_of_mem_cut W P N1 k ht
  have hidx := hidx0 t h1 h2
  have htI : t ∈ Icc (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨h1, h2.le⟩
  set x := (Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th t
  have hζ : (Protocol.readout W P N1 k).zeta 1 t =
      Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P x 0 := by
    have h := Bridge.readout_zeta_eq W P N1 k hidx (0 : Fin 1); rw [etraj, eP] at h; exact h
  have hφ : (Protocol.readout W P N1 k).phi 1 t =
      Real.arcsin ((Readings.ehat (Readout.stageSetup (protocolData W.CS P N1 k) 0).P x 0) 0) := by
    have h := Bridge.readout_phi_eq W P N1 k hidx (0 : Fin 1); rw [etraj, eP] at h; exact h
  have hΘ : (Protocol.readout W P N1 k).Theta 1 t = x.Theta 0 := by
    have h := Bridge.readout_Theta_eq W P N1 k hidx (0 : Fin 1); rw [etraj] at h; exact h
  obtain ⟨hM, hψ0, hψP, hfloor⟩ := hψf t htI
  obtain ⟨hneg, hup, hlow⟩ := hΘf t htI
  obtain ⟨hbranch, harc, hζ2⟩ := Stage1SteerGlue.readouts_of_letters hp hM hψ0 hψP hs8 hz4 rfl
  have hζeq : Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P x 0 =
      Mat2.unitAt (P.sStar - x.psi) := Stage1Angles.zeta_eq hp hM
  have hnorm : ‖Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P x 0‖ = 1 := by
    rw [hζeq]; exact Stage1Basics.norm_unitAt _
  have hφeq : (Protocol.readout W P N1 k).phi 1 t = P.sStar - x.psi := by rw [hφ, harc]
  have hzHi := hW.zetaHi_gt
  have hzLo := hW.zetaLo_lt_one
  have hnot_tB : ¬ (Protocol.readout W P N1 k).tB 1 ≤ t := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hζ, hnorm, one_smul, hφeq]; exact hζeq
  · rw [hφeq]; exact hbranch
  · rw [hζ, hnorm]; exact hzLo.le
  · rw [hζ, hnorm]; linarith
  · rw [hζ, hnorm]; linarith
  · rw [hζ, hnorm]; linarith
  · intro _; rw [hζ, hnorm]
  · rw [hζ]; exact hz2.trans hfloor
  · rw [hφeq, ← hζ2]; exact hz2.trans hfloor
  · rw [hΘ]; exact hneg
  · rw [hΘ, show N P N1 1 = N1 from rfl, ← hbeta]
    have hE : Real.exp (2 + 1 / P.Lambda1) ≤ Real.exp (W.Ghi + ε) := Real.exp_le_exp.2 (by linarith)
    exact hup.trans (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hN1pos.le _))
  · rw [hΘ]
    have hts : thetaStar P N1 W.CTheta 1 = W.CTheta * N1 ^ (beta - 1) := by
      rw [hbeta]
      change W.CTheta * N1 ^ (-thetaStarExp) = _
      unfold thetaStarExp
      rfl
    rw [hts]
    have hE : Real.exp (2 + 1 / P.Lambda1) ≤ W.CTheta :=
      (Real.exp_le_exp.2 (by linarith : 2 + 1 / P.Lambda1 ≤ W.Ghi + ε)).trans hCTheta
    exact hup.trans (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hN1pos.le _))
  · intro hr
    change (if (1 : ℕ) = 0 then
        (1 : ℝ) else
         P.eta ((Protocol.readout W P N1 k).Gam P N1 k 1 *
           (t - (Protocol.readout W P N1 k).tIn 1))) = 1
    rw [ite_eq_right one_ne_zero, Stage1Readout.Gam_one]
    apply hP.eta_one
    rw [Stage1Readout.Gam_one] at hr
    have h1 : P.sigma0 * Real.sin P.sStar * (P.sigma0 * Real.sin P.sStar)⁻¹ ≤
        P.sigma0 * Real.sin P.sStar * (t - (Protocol.readout W P N1 k).tIn 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hΓ.le
    rwa [mul_inv_cancel₀ hΓ.ne'] at h1
  · intro hta
    rw [etA] at hta
    have hPamp : (Protocol.readout W P N1 k).Pamp 1 t = |x.Theta 0| := by
      change -((Protocol.readout W P N1 k).Theta 1 t) = _
      rw [hΘ, abs_of_neg hneg]
    have hA : (Protocol.readout W P N1 k).Aamp P N1 1 t = N1 * |x.Theta 0| := by
      change (if (1 : ℕ) = 0 then
          P.A0 else
           N P N1 1 * ‖(Protocol.readout W P N1 k).zeta 1 t‖ *
            (Protocol.readout W P N1 k).Pamp 1 t) = _
      rw [ite_eq_right one_ne_zero, hζ, hnorm, hPamp, show N P N1 1 = N1 from rfl, mul_one]
    have hNb : N1 * N1 ^ (beta - 1) = N1 ^ beta := by
      rw [Real.rpow_sub_one hN1pos.ne', ← mul_div_assoc, mul_div_cancel_left₀ _ hN1pos.ne']
    have hlo : N1 ^ beta ≤ (Protocol.readout W P N1 k).Aamp P N1 1 t := by
      rw [hA, ← hNb]
      exact mul_le_mul_of_nonneg_left (hlow hta) hN1pos.le
    have hβ0 : 0 ≤ N1 ^ beta := Real.rpow_nonneg hN1pos.le _
    rw [show N P N1 1 = N1 from rfl]
    have hcA := hW.cA_lt_one
    exact ⟨(mul_le_of_le_one_left hβ0 hcA.le).trans hlo,
        (mul_le_of_le_one_left hβ0 (by linarith)).trans hlo⟩
  · intro htI2
    exact absurd htI2.1 hnot_tB
  · intro htb
    exact absurd htb hnot_tB

/-- The no-default clause holds up to `tIn 2`. -/
theorem nodefault_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0) (hW : W.Valid) (hP : P.Admissible) (hN1 : 1 ≤ N1)
    (hL1 : 1 ≤ logGain P N1 k 1)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    HitsBeforeHorizonUpTo W P N1 k (readout W P N1 k) ((readout W P N1 k).tIn 2) := by
  refine ⟨fun _ ↦ ?_, fun m hm hpb ↦ absurd (plantedBefore_tIn_two_le hpb) (by omega)⟩
  obtain ⟨hΓ, -, -⟩ := times_one W P N1 k D hP hC
  have hΓta := Stage1Run.Gam_mul_ta_sub_tin W P hP N1 hN1 k D hC
  rw [Stage1Readout.Gam_one]
  change (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th < (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin +
      W.CS * logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar)
  have hL0 : 0 < logGain P N1 k 1 := zero_lt_one.trans_le hL1
  have hta : (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th = (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin +
      logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) := by
    grind
  rw [hta]
  have hCS := hW.CS_gt
  have : logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) <
      W.CS * logGain P N1 k 1 / (P.sigma0 * Real.sin P.sStar) := by
    rw [mul_div_assoc]
    exact lt_mul_left (div_pos hL0 hΓ) hCS
  linarith

end Stage1UpTo
end StageAux
end Skeleton
end AffineCore
