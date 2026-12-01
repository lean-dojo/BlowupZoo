/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.Stage1Landing
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerFrame

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
public import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.Stage1Clock
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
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
import Mathlib.RingTheory.PiTensorProduct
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

/-!
# Proposition 4.12 (b), (e) and Lemma 4.10 for the first stage

From the conclusions of the first stage, `firstStageLength_of_conclusions` and
`firstLandingGradient_of_conclusions` prove parts (e) and (b) of Proposition 4.12 for the readout,
and `firstStageKick_of_member` and `firstStageKick_readout` give Lemma 4.10 for the first stage.
The algebra of the landing root (`algRootEq`, `algRootLo`, `algRootHi`) yields the first-stage
clauses of Lemma 4.11: the landing kick satisfies `Lam/2 - 1/4 ≤ lam / sin s* ≤ Lam`
(`firstStage_landingKick`) and the log gain of `Pamp` over the first steer lies in
`[1 + log 2, 2 + 1/Lam]` (`firstStage_landing_logGain`).
-/

public section

noncomputable section

open Real Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Rows

open Protocol Protocol.StageSetup Stage1Run

/-- Proposition 4.12 (e) for the readout from the conclusions of the first stage. -/
theorem firstStageLength_of_conclusions (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    StageAnalysis.FirstStageLength P N1 k (Protocol.readout W P N1 k) := by
  unfold StageAnalysis.FirstStageLength
  obtain ⟨-, -, hΓ⟩ := rate_pos hP
  have hG1 : (Protocol.readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by rfl
  have hL1 : SkeletonReadout.Lam P N1 k 1 = P.Lambda1 := by rfl
  have ht2 : (Protocol.readout W P N1 k).tIn 2 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by rfl
  have ht1 : (Protocol.readout W P N1 k).tIn 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin := by rfl
  have hba := ReadoutDict.tb_sub_ta W P N1 k 0
  rw [show (Readout.inputs (protocolData W.CS P N1 k) 0).Gam = _ from inp0_Gam W P N1 k,
    show (Readout.inputs (protocolData W.CS P N1 k) 0).Lam = _ from inp0_Lam W P N1 k] at hba
  have hat := Gam_mul_ta_sub_tin W P hP N1 hN1 k D hC
  rw [ht2, ht1, hG1, hL1, eq_div_iff hΓ.ne']
  have e : (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th -
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) +
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th -
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).tin) := by ring
  rw [e, hba, mul_comm, mul_add, hat, mul_div_cancel₀ _ hΓ.ne', one_div]
  ring

/-- Proposition 4.12 (b) from the conclusions of the first stage, the angle window and the stage
index at `tB 0`. -/
theorem firstLandingGradient_of_conclusions (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    StageAnalysis.FirstLandingGradient P N1 k (Protocol.readout W P N1 k) := by
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  obtain ⟨hPa, hneg, hlog⟩ := landing_gain_of_conclusions W hW P hP hComp N1 hN1 k D hC hbox
  obtain ⟨_, _, ht1, _⟩ := times0 W P hP N1 k D hC
  have hl := lam_mem_Icc hC
  have R := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl hbox
  obtain ⟨-, -, hnorm, -⟩ :=
    Stage1SteerFrame.frame _ _ _ _ R.hp R.sol R.psi_init R.M_init
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
    ⟨ht1, le_rfl⟩
  have hL1 : SkeletonReadout.Lam P N1 k 1 = P.Lambda1 := by rfl
  have hTB : (Protocol.readout W P N1 k).tB 1 = Readout.tB (protocolData W.CS P N1 k) 0 :=
    Bridge.readout_tB_succ W P N1 k 0
  have hΘ : (Protocol.readout W P N1 k).Theta 1 (Readout.tB (protocolData W.CS P N1 k) 0) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 := by
    have h := Bridge.readout_Theta_at_tB W P N1 k hidx (0 : Fin 1)
    exact h
  have hζ : ‖(Protocol.readout W P N1 k).zeta 1 (Readout.tB (protocolData W.CS P N1 k) 0)‖ = 1 := by
    have h := Bridge.readout_zeta_at_tB W P N1 k hidx (0 : Fin 1)
    rw [show ((0 : Fin 1).val + 1 : ℕ) = 1 from rfl] at h
    rw [h]
    change ‖Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 0‖ = 1
    rw [hC.traj_eq]
    exact hnorm
  have hA : (Protocol.readout W P N1 k).Aamp P N1 1 ((Protocol.readout W P N1 k).tB 1) =
      N P N1 1 * (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) := by
    unfold SkeletonReadout.Aamp
    rw [ite_eq_right one_ne_zero, hTB, hζ, mul_one]
  have hPb : (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) =
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 := by
    unfold SkeletonReadout.Pamp
    rw [hTB, hΘ]
  have hPa' : -((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta 0 = N1 ^ (-1 + beta) := by
    grind
  obtain ⟨hlo, hhi⟩ := Stage1Clock.flatAmp_mem_of_logGain hN1pos hPa' (by linarith) hlog
  have he : Real.exp (1 + Real.log 2) = 2 * Real.exp 1 := by
    rw [Real.exp_add, Real.exp_log two_pos, mul_comm]
  have hN : N P N1 1 = N1 := rfl
  refine ⟨hA, ?_, ?_⟩
  · rw [hA, hPb, hN, ← he]; exact hlo
  · rw [hA, hPb, hN, hL1, ← one_div]; exact hhi

/-- `sqrt A0 / N 1 = A0 sin s* / (N sin s*)` for the first planting, the factor between the slope
and its normalised form. -/
theorem sigma0_div_eq (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) :
    Real.sqrt P.A0 / N P N1 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0 /
        (P.sigma0 * Real.sin P.sStar) := by
  obtain ⟨-, hN, hA⟩ := P0_facts W P N1 k
  obtain ⟨hsin, _, hΓ⟩ := rate_pos hP
  rw [hN, hA, show N P N1 1 = N1 from rfl]
  have hN1ne : N1 ≠ 0 := by linarith
  have hs : Real.sqrt P.A0 * Real.sqrt P.A0 = P.A0 :=
    Real.mul_self_sqrt (by linarith [hP.one_le_A0])
  unfold DesignParams.sigma0 at hΓ ⊢
  rw [div_eq_div_iff hN1ne hΓ.ne']
  field_simp
  linear_combination hs

/-- A normalised slope `|σ (Ω/Θ) / N| ≤ c` with `Θ < 0` gives `|Ω| ≤ c N (-Θ) / σ`. -/
private theorem abs_Omega_le_of_abs_v_le {σ N Θ Ω c : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hΘ : Θ < 0)
    (h : |σ * (Ω / Θ) / N| ≤ c) : |Ω| ≤ c * N * -Θ / σ := by
  rw [abs_div, abs_mul, abs_div, abs_of_pos hσ, abs_of_pos hN, abs_of_neg hΘ,
    div_le_iff₀ hN] at h
  rw [le_div_iff₀ hσ]
  have hΘ' : 0 < -Θ := by linarith
  have h2 : σ * |Ω| ≤ c * N * -Θ := by
    have := mul_le_mul_of_nonneg_right h hΘ'.le
    have e : σ * (|Ω| / -Θ) * -Θ = σ * |Ω| := by grind
    linarith
  linarith

/-- Lemma 4.10 for the first stage, for a readout that records a steer run. -/
private theorem firstStageKick_of_member (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (R : SkeletonReadout) (hRt1 : R.tOne 1 =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th))
      (hRtB : R.tB 1 =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th))
    (hRG : R.Gam P N1 k 1 = (P.sigma0 * Real.sin P.sStar)) (hRσ : R.sigma 0 = Real.sqrt P.A0)
    (hΘ : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), R.Theta 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).Theta 0)
    (hΩ : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), R.Omega 1 t =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).Omega 0) :
    StageAnalysis.FirstStageKick P N1 k R := by
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC l hl hbox
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [tb0_eq W P N1 k, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have htd1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ≤
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) :=
    le_add_of_nonneg_right (by positivity)
  have first := Rr.first_record
  rw [min_eq_right hc.le] at first
  obtain ⟨hdip, ⟨_, _⟩, -⟩ := Rr.dip_record hc
  have hsmall := dip_small W hW P hP hComp N1 k
  have hK := dip_small_le W hW P hP hComp N1 k
  have hchi := Rr.dip_chi_window hc hsmall
  have habsw := Rr.dip_absw_le hc hsmall (χlo := 1 / 2) (by norm_num) (by linarith [hK])
  have hB := absw_bound_le W hW P hP hComp N1 k
  have hδ :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).Theta 0 < 0 := by
    grind
  have hwle := Stage1Dip.w_le_init hdip hneg
  have hwanti := Stage1Dip.w_antitoneOn hdip hneg
  have htan := Stage1Dip.chi_le_tangent hdip hneg
  rw [hδ] at hwle hwanti htan
  have hv := sigma0_div_eq W P hP N1 hN1 k
  have hvw :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      Real.sqrt P.A0 * (R.Omega 1 t / R.Theta 1 t) / N P N1 1 =
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l t).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l t).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
    grind
  have hcv1 : 1 ≤ P.cv1 := by
    unfold DesignParams.cv1
    linarith [hW.vbar_gt, hComp.vbar_lt_cLam]
  have habsv :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      |Real.sqrt P.A0 * (R.Omega 1 t / R.Theta 1 t) / N P N1 1| ≤ P.cv1 := by
    intro t ht
    rw [hvw t ht, abs_div, abs_of_pos hΓ, div_le_iff₀ hΓ]
    rcases le_or_gt t
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) with hle | hgt
    · obtain ⟨hwpos, -⟩ := first.w_pos_inv_le t ⟨ht.1, hle⟩
      have hwle1 := first.w_le t ⟨ht.1, hle⟩
      beta_reduce at hwpos hwle1
      rw [abs_of_pos hwpos]
      nlinarith
    · exact (habsw t ⟨hgt.le, ht.2⟩).trans hB
  have hnegall :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).Theta 0 < 0 := by
    intro t ht
    rcases le_or_gt t
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) with hle | hgt
    · have := (first.neg t ⟨ht.1, hle⟩).1
      beta_reduce at this
      exact this
    · exact (hchi t ⟨hgt.le, ht.2⟩).1
  have hN : N P N1 1 = N1 := rfl
  unfold StageAnalysis.FirstStageKick StageAnalysis.firstStageClock StageAnalysis.firstStageSlope
    SkeletonReadout.slope SkeletonReadout.Pamp
  simp only [hRt1, hRtB, hRG, hRσ, Stage1Readout.Lam_one, inv_eq_one_div]
  have htdmem :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨htd1, hc.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht' :
        t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨htd1.trans ht.1, ht.2⟩
    obtain ⟨hΘneg, hlow, -⟩ := hchi t ht
    refine ⟨by rw [hΘ t ht']; exact hΘneg, ?_, ?_, ?_, habsv t ht'⟩
    · rw [hΘ t ht', hΘ _ htdmem]
      linarith
    · rw [hvw _ htdmem, hΘ t ht', hΘ _ htdmem]
      have e :
          1 +
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th l
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th l
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
          (P.sigma0 * Real.sin P.sStar) / P.Lambda1 *
          (P.Lambda1 * ((P.sigma0 * Real.sin P.sStar) *
            (t - ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)) - 1)) =
          1 +
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th l
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th l
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) *
            (t -
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) := by
        field_simp
        ring
      rw [e]
      exact htan t ht
    · rw [hvw t ht', hvw _ htdmem]
      exact div_le_div_of_nonneg_right (hwle t ht) hΓ.le
  · intro a ha b hb hab
    have ha' :
        a ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨htd1.trans ha.1, ha.2⟩
    have hb' :
        b ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) := ⟨htd1.trans hb.1, hb.2⟩
    change Real.sqrt P.A0 * (R.Omega 1 b / R.Theta 1 b) / N P N1 1 ≤
      Real.sqrt P.A0 * (R.Omega 1 a / R.Theta 1 a) / N P N1 1
    rw [hvw a ha', hvw b hb']
    exact div_le_div_of_nonneg_right (hwanti ha hb hab) hΓ.le
  · intro t ht
    have hΘt := hnegall t ht
    refine ⟨by rw [hΘ t ht]; exact hΘt, habsv t ht, ?_⟩
    rw [hΩ t ht, hΘ t ht, hN]
    have h := habsv t ht
    rw [hΘ t ht, hΩ t ht, hN] at h
    exact abs_Omega_le_of_abs_v_le (Real.sqrt_pos.mpr (by linarith [hP.one_le_A0])) hN1pos hΘt h

/-- Lemma 4.10 for the first stage, for the protocol readout. -/
theorem firstStageKick_readout (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    StageAnalysis.FirstStageKick P N1 k (Protocol.readout W P N1 k) := by
  have hΘb : (Protocol.readout W P N1 k).Theta 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 :=
    Bridge.readout_Theta_at_tB W P N1 k hidx1 (0 : Fin 1)
  have hΩb : (Protocol.readout W P N1 k).Omega 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Omega 0 :=
    Bridge.readout_Omega_at_tB W P N1 k hidx1 (0 : Fin 1)
  refine firstStageKick_of_member W hW P hP hComp N1 hN1 k D hC _ (lam_mem_Icc hC) hbox _
    (Stage1Readout.tOne_one W P N1 k) (Stage1Readout.tB_one W P N1 k)
      (Stage1Readout.Gam_one W P N1 k)
    (Stage1Readout.sigma_zero W P N1 k) ?_ ?_
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · rw [Stage1Readout.Theta_one_eq W P N1 k (hidx0 t ⟨ht.1, hlt⟩), hC.traj_eq]
    · rw [heq, hΘb, hC.traj_eq]
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · rw [Stage1Readout.Omega_one_eq W P N1 k (hidx0 t ⟨ht.1, hlt⟩), hC.traj_eq]
    · rw [heq, hΩb, hC.traj_eq]

/-- Algebra of the landing root: the kick over `sin s*` in terms of the normalised slope and the
integral term. -/
private theorem algRootEq {A σ s Λ lam N Ω Θ I : ℝ} (hΛ : Λ ≠ 0) (hσ : σ ≠ 0) (hs : s ≠ 0)
    (hA : σ ^ 2 = A) (hwd : A * s / N * Ω / Θ = A * s * lam * (1 / (Λ * (σ * s))) + I) :
    lam / s = Λ * (A * s / N * Ω / Θ / (σ * s)) - Λ * (σ * s) * (I / (σ * s) ^ 2) := by
  rw [hwd, ← hA]
  field_simp
  ring

/-- The lower bound on the kick over `sin s*` from the lower bound on the kick integral. -/
private theorem algRootLo {A σ s Λ lam N Ω Θ : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ) (hs : 0 < s)
    (hA : σ ^ 2 = A)
    (h : A * s / N * Ω / Θ - 1 / Λ / (σ * s) * (A * s / N * Ω / Θ) ^ 2 ≤
      A * s * lam * (1 / (Λ * (σ * s)))) :
    Λ * (A * s / N * Ω / Θ / (σ * s)) - (A * s / N * Ω / Θ / (σ * s)) ^ 2 ≤ lam / s := by
  have hpos : 0 < Λ / (σ * s) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  have e1 : Λ / (σ * s) * (A * s / N * Ω / Θ - 1 / Λ / (σ * s) * (A * s / N * Ω / Θ) ^ 2) =
      Λ * (A * s / N * Ω / Θ / (σ * s)) - (A * s / N * Ω / Θ / (σ * s)) ^ 2 := by grind
  have e2 : Λ / (σ * s) * (A * s * lam * (1 / (Λ * (σ * s)))) = lam / s := by grind
  rw [e1, e2] at h2
  exact h2

/-- The upper bound on the kick over `sin s*` from the upper bound on the kick integral. -/
private theorem algRootHi {A σ s Λ lam N Ω Θ : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ) (hs : 0 < s)
    (hA : σ ^ 2 = A) (h : A * s * lam * (1 / (Λ * (σ * s))) ≤ A * s / N * Ω / Θ) :
    lam / s ≤ Λ * (A * s / N * Ω / Θ / (σ * s)) := by
  have hpos : 0 < Λ / (σ * s) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  have e1 : Λ / (σ * s) * (A * s / N * Ω / Θ) = Λ * (A * s / N * Ω / Θ / (σ * s)) := by ring
  have e2 : Λ / (σ * s) * (A * s * lam * (1 / (Λ * (σ * s)))) = lam / s := by grind
  rw [e1, e2] at h2
  exact h2

/-- On the first steer the readout amplitudes of layer `1` are those of the run at the landing
root. -/
theorem readout_amplitudes_on_steer (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).Theta 1 t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t).Theta 0 ∧ (Protocol.readout W P N1 k).Omega 1 t =
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t).Omega 0 := by
  have hΘb : (Protocol.readout W P N1 k).Theta 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 :=
    Bridge.readout_Theta_at_tB W P N1 k hidx1 (0 : Fin 1)
  have hΩb : (Protocol.readout W P N1 k).Omega 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Omega 0 :=
    Bridge.readout_Omega_at_tB W P N1 k hidx1 (0 : Fin 1)
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · rw [Stage1Readout.Theta_one_eq W P N1 k (hidx0 t ⟨ht.1, hlt⟩),
      Stage1Readout.Omega_one_eq W P N1 k (hidx0 t ⟨ht.1, hlt⟩), hC.traj_eq]
    exact ⟨rfl, rfl⟩
  · rw [heq, hΘb, hΩb, hC.traj_eq]
    exact ⟨rfl, rfl⟩

/-- The landing kick of the first stage satisfies `Lam/2 - 1/4 ≤ lam / sin s* ≤ Lam`. -/
theorem firstStage_landingKick (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    (Protocol.readout W P N1 k).Omega 1 ((Protocol.readout W P N1 k).tB 1) = 0 ∧
    StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB 1) = 0 ∧
    IntervalIntegrable (StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)) volume
      ((Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹)
        ((Protocol.readout W P N1 k).tB 1) ∧
    AntitoneOn (StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k))
      (Icc ((Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹)
        ((Protocol.readout W P N1 k).tB 1)) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne 1 +
      ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) ((Protocol.readout W P N1 k).tB 1),
      0 ≤ StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k) t ∧
        StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k) t ≤
          StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
            ((Protocol.readout W P N1 k).tOne 1 +
            ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹)) ∧
    (Protocol.readout W P N1 k).lam 1 / Real.sin P.sStar =
      SkeletonReadout.Lam P N1 k 1 * StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) -
        SkeletonReadout.Lam P N1 k 1 * (Protocol.readout W P N1 k).Gam P N1 k 1 *
          (∫ t in ((Protocol.readout W P N1 k).tOne 1 +
            ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹)..((Protocol.readout W P N1 k).tB 1),
            StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k) t ^ 2) ∧
    SkeletonReadout.Lam P N1 k 1 * StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) -
        StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
          ((Protocol.readout W P N1 k).tOne 1 +
          ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) ^ 2 ≤
      (Protocol.readout W P N1 k).lam 1 / Real.sin P.sStar ∧
    (Protocol.readout W P N1 k).lam 1 / Real.sin P.sStar ≤
      SkeletonReadout.Lam P N1 k 1 * StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹) ∧
    SkeletonReadout.Lam P N1 k 1 / 2 - 1 / 4 ≤
      (Protocol.readout W P N1 k).lam 1 / Real.sin P.sStar ∧
    (Protocol.readout W P N1 k).lam 1 / Real.sin P.sStar ≤ SkeletonReadout.Lam P N1 k 1 := by
  obtain ⟨_, _, hA⟩ := P0_facts W P N1 k
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  obtain ⟨_, _, ht1, _⟩ := times0 W P hP N1 k D hC
  have hl := lam_mem_Icc hC
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl hbox
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have htd1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ≤
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) :=
    le_add_of_nonneg_right (by positivity)
  have first := Rr.first_record
  rw [min_eq_right hc.le] at first
  obtain ⟨htdm, hτ⟩ := Rr.td_facts hc
  rw [min_eq_right hc.le] at htdm
  obtain ⟨hwlo, hwhi, -, -⟩ := first.at_unit_time rfl htdm hτ
  obtain ⟨hdip, -, -⟩ := Rr.dip_record hc
  have hsmall := dip_small W hW P hP hComp N1 k
  have hchi := Rr.dip_chi_window hc hsmall
  have hδ :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0 < 0 := by
    grind
  have hroot :
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))))).Omega 0 = 0 := by
    rw [hδ]; exact hC.lam_root
  have hww := Stage1Landing.w_window_at_root hdip hneg hroot
  have hwanti := Stage1Dip.w_antitoneOn hdip hneg
  have hwcont := Stage1Dip.w_cont hdip hneg
  have hwd := Stage1Landing.wd_eq_at_root hdip hneg hroot
  obtain ⟨hQlo, hQhi⟩ := Stage1Landing.intQ_window_at_root hdip hneg hroot
  have hcend : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      1 / ((Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam *
        (P.sigma0 * Real.sin P.sStar)) := by
    rw [htbeq, show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
        P.Lambda1 from inp0_Lam W P N1 k]
    field_simp
    ring
  have hQ := Stage1SteerRecover.SteerRun.dip_intQ_eq_of_end Rr hcend
  rw [hδ] at hww hwanti hwcont hwd hQlo hQhi hQ
  rw [hQ, show (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 from inp0_Lam W P N1 k,
    show ((Readout.stageSetup (protocolData W.CS P N1 k) 0).frozenAt (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).lam =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) from rfl] at hwd hQlo hQhi
  have hids := readout_amplitudes_on_steer W P N1 k D hC hidx0 hidx1
  have hv := sigma0_div_eq W P hP N1 hN1 k
  have hvw :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 t /
        (Protocol.readout W P N1 k).Theta 1 t) / N P N1 1) =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
    grind
  have htdmem :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨htd1, hc.le⟩
  have htbmem : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨ht1, le_rfl⟩
  have hσ2 : P.sigma0 ^ 2 = (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA]; unfold DesignParams.sigma0; exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hδlen : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) =
      1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by rw [htbeq]; ring
  have hv1lo :
      1 / 2 ≤
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar) := by rw [le_div_iff₀ hΓ]; linarith
  have hv1hi :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar) ≤ 1 := by rw [div_le_one hΓ]; exact hwhi
  have hΛ2 : 2 ≤ P.Lambda1 := by
    have := hComp.Lambda1_ge
    have := hW.vbar_gt
    have := hComp.vbar_lt_cLam
    have := hP.one_le_H2
    nlinarith
  obtain ⟨hrw1, hrw2⟩ := Stage1Landing.root_window_arith _ _ hv1lo hv1hi hΛ2
  have hI2 :
      ∫ t in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) +
      1 / (P.sigma0 * Real.sin P.sStar))..((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 t /
        (Protocol.readout W P N1 k).Theta 1 t) / N P N1 1) ^ 2 =
      (∫ t in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) +
      1 / (P.sigma0 * Real.sin P.sStar))..((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0) ^ 2) / (P.sigma0 * Real.sin P.sStar) ^ 2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc.le] at ht
    change (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 t /
        (Protocol.readout W P N1 k).Theta 1 t) / N P N1 1) ^ 2 =
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) t).Theta 0) ^ 2 / (P.sigma0 * Real.sin P.sStar) ^ 2
    rw [hvw t ⟨htd1.trans ht.1, ht.2⟩, div_pow]
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope
  simp only [Stage1Readout.tOne_one, Stage1Readout.tB_one, Stage1Readout.Gam_one,
      Stage1Readout.sigma_zero,
    Stage1Readout.Lam_one, Stage1Readout.lam_one, inv_eq_one_div]
  have hΩb : (Protocol.readout W P N1 k).Omega 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) = 0 := by rw [(hids _ htbmem).2]; exact hC.lam_root
  refine ⟨hΩb, by rw [hΩb, zero_div, mul_zero, zero_div], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hwcont.div_const (P.sigma0 * Real.sin P.sStar)).congr (fun t ht ↦
        hvw t ⟨htd1.trans ht.1, ht.2⟩)).intervalIntegrable_of_Icc hc.le
  · intro a ha b hb hab
    change (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 b /
        (Protocol.readout W P N1 k).Theta 1 b) / N P N1 1) ≤
        (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 a /
          (Protocol.readout W P N1 k).Theta 1 a) / N P N1 1)
    rw [hvw a ⟨htd1.trans ha.1, ha.2⟩, hvw b ⟨htd1.trans hb.1, hb.2⟩]
    exact div_le_div_of_nonneg_right (hwanti ha hb hab) hΓ.le
  · intro t ht
    obtain ⟨h0, h1⟩ := hww t ht
    rw [hvw t ⟨htd1.trans ht.1, ht.2⟩, hvw _ htdmem]
    exact ⟨div_nonneg h0 hΓ.le, div_le_div_of_nonneg_right h1 hΓ.le⟩
  · rw [hvw _ htdmem, hI2]
    exact algRootEq hΛ.ne' hσ0.ne' hsin.ne' hσ2 hwd
  · rw [hvw _ htdmem]
    rw [hδlen] at hQlo
    exact algRootLo hΛ hσ0 hsin hσ2 hQlo
  · rw [hvw _ htdmem]
    exact algRootHi hΛ hσ0 hsin hσ2 hQhi
  · rw [hδlen] at hQlo
    exact hrw1.trans (algRootLo hΛ hσ0 hsin hσ2 hQlo)
  · exact (algRootHi hΛ hσ0 hsin hσ2 hQhi).trans hrw2

/-- Monotone on `[a, b]` and on `[b, c]` gives monotone on `[a, c]`. -/
private theorem monotoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (h1 : MonotoneOn f (Icc a b))
    (h2 : MonotoneOn f (Icc b c)) (hab : a ≤ b) (hbc : b ≤ c) : MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · exact (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby)
    · exact h2 ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

/-- The log gain of `Pamp` over the first steer lies in `[1 + log 2, 2 + 1/Lam]`. -/
theorem firstStage_landing_logGain (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1))
    (hidx0 : ∀ t ∈ Ico ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th), Readout.stageIndex (protocolData W.CS P N1 k) t = 0)
    (hidx1 : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) 0) = 1) :
    MonotoneOn ((Protocol.readout W P N1 k).Pamp 1)
      (Icc ((Protocol.readout W P N1 k).tOne 1) ((Protocol.readout W P N1 k).tB 1)) ∧
    Real.log ((Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) /
      (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tA 1)) =
      1 + (Protocol.readout W P N1 k).Gam P N1 k 1 *
          (∫ t in ((Protocol.readout W P N1 k).tOne 1)..((Protocol.readout W P N1 k).tOne 1 +
            ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹),
            StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k) t) +
        (Protocol.readout W P N1 k).Gam P N1 k 1 *
          (∫ t in ((Protocol.readout W P N1 k).tOne 1 +
            ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹)..((Protocol.readout W P N1 k).tB 1),
            StageAnalysis.firstStageSlope P N1 (Protocol.readout W P N1 k) t) ∧
    1 + Real.log 2 ≤ Real.log
      ((Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) /
        (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tA 1)) ∧
    Real.log ((Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tB 1) /
      (Protocol.readout W P N1 k).Pamp 1 ((Protocol.readout W P N1 k).tA 1)) ≤
      2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  obtain ⟨_, hta, ht1, _⟩ := times0 W P hP N1 k D hC
  have hl := lam_mem_Icc hC
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl hbox
  have htbeq := tb0_eq W P N1 k
  have hc :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) <
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by
    rw [htbeq, add_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
    linarith
  have htd1 : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ≤
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) :=
    le_add_of_nonneg_right (by positivity)
  have first := Rr.first_record
  rw [min_eq_right hc.le] at first
  obtain ⟨htdm, hτ⟩ := Rr.td_facts hc
  rw [min_eq_right hc.le] at htdm
  obtain ⟨hdip, -, -⟩ := Rr.dip_record hc
  have hchi := Rr.dip_chi_window hc (dip_small W hW P hP hComp N1 k)
  have hδ :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := by ring
  have hneg :
      ∀ t ∈ Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
      ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0 < 0 := by
    grind
  have hroot :
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) -
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))))).Omega 0 = 0 := by
    rw [hδ]; exact hC.lam_root
  have hmonoDip := Stage1Landing.P_monotoneOn_at_root hdip hneg hroot
  have hwcont := Stage1Dip.w_cont hdip hneg
  rw [hδ] at hmonoDip hwcont hneg
  have hnegall := member_Theta_neg W hW P hP hComp N1 hN1 k D hC _ hl hbox
  obtain ⟨hPa, hP1⟩ := member_blend W P hP N1 hN1 k D hC _ hl
  have hPapos : 0 < N1 ^ (beta - 1) := Real.rpow_pos_of_pos hN1pos _
  have hids := readout_amplitudes_on_steer W P N1 k D hC (fun t ht ↦
      hidx0 t ⟨hta.trans ht.1, ht.2⟩) hidx1
  have hΘa : (Protocol.readout W P N1 k).Theta 1
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) =
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 := by
    rw [Stage1Readout.Theta_one_eq W P N1 k (hidx0 _ ⟨le_rfl, (hta.trans_lt (htd1.trans_lt hc))⟩),
      hC.traj_eq]
  have hv := sigma0_div_eq W P hP N1 hN1 k
  have hvw :
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 t /
        (Protocol.readout W P N1 k).Theta 1 t) / N P N1 1) =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
    grind
  have htdmem :
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨htd1, hc.le⟩
  have htbmem : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨ht1, le_rfl⟩
  have ht1mem : ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ∈
      Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) := ⟨le_rfl, ht1⟩
  have hmonoFirst : MonotoneOn (fun s ↦
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) s).Theta 0)
      (Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) first.cont_Theta.neg
    · rw [interior_Icc]
      intro s hs
      exact ((first.deriv_Theta s hs).neg).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hd := (first.deriv_Theta s hs).neg
      rw [hd.deriv]
      have hΩ := (first.neg s (Ioo_subset_Icc_self hs)).2
      have ha := first.a_pos
      nlinarith
  have hmonoFam : MonotoneOn (fun s ↦
      -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) s).Theta 0)
      (Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)) :=
    monotoneOn_Icc_union hmonoFirst hmonoDip htd1 hc.le
  have hI1 : (P.sigma0 * Real.sin P.sStar) *
      ∫ s in ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)..(((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) +
        1 / (P.sigma0 * Real.sin P.sStar)),
      (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 s /
        (Protocol.readout W P N1 k).Theta 1 s) / N P N1 1) =
      Real.log
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0) := by
    have hcongr :
        ∫ s in ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)..(((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) +
          1 / (P.sigma0 * Real.sin P.sStar)),
        (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 s /
          (Protocol.readout W P N1 k).Theta 1 s) / N P N1 1) =
        ∫ s in ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)..(((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) +
          1 / (P.sigma0 * Real.sin P.sStar)),
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) s).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) s).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le htd1] at hs
      exact hvw s ⟨hs.1, hs.2.trans hc.le⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htd1
        first.continuousOn_logGain
      (fun s hs ↦ (first.hasDerivAt_logGain hs).hasDerivWithinAt)
      (first.continuousOn_w.intervalIntegrable_of_Icc htd1)
    rw [hcongr, intervalIntegral.integral_div, hFTC]
    simp only [div_self first.Theta_init.ne, Real.log_one, sub_zero]
    field_simp
  have hI2 : (P.sigma0 * Real.sin P.sStar) *
      ∫ s in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) +
      1 / (P.sigma0 * Real.sin P.sStar))..((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
      (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 s /
        (Protocol.readout W P N1 k).Theta 1 s) / N P N1 1) =
      Real.log
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) := by
    have hcongr :
        ∫ s in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) +
        1 / (P.sigma0 * Real.sin P.sStar))..((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
        (Real.sqrt P.A0 * ((Protocol.readout W P N1 k).Omega 1 s /
          (Protocol.readout W P N1 k).Theta 1 s) / N P N1 1) =
        ∫ s in (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) +
        1 / (P.sigma0 * Real.sin P.sStar))..((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th),
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) s).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) s).Theta 0) / (P.sigma0 * Real.sin P.sStar) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hc.le] at hs
      exact hvw s ⟨htd1.trans hs.1, hs.2⟩
    have hΘd :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 < 0 :=
      hneg _ ⟨le_rfl, hc.le⟩
    have hcontlog : ContinuousOn (fun s ↦
        Real.log
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) s).Theta 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0))
        (Icc (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) :=
      (hdip.Θ_cont.div_const _ |>.mono (by rw [hδ])).log
        (fun s hs ↦ (div_pos_of_neg_of_neg (hneg s hs) hΘd).ne')
    have hderiv :
        ∀ s ∈ Ioo (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) +
        1 / (P.sigma0 * Real.sin P.sStar))
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
        HasDerivWithinAt (fun r ↦
          Real.log
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) r).Theta 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0))
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) s).Omega 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) s).Theta 0)) (Ioi s) s := by
      intro s hs
      have hs' :
          s ∈
          Ioo (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) -
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)))) := by
        rw [hδ]; exact hs
      have hΘs :
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) s).Theta 0 < 0 := hneg s (Ioo_subset_Icc_self hs)
      have hd :=
        ((hdip.Θ_deriv s hs').div_const
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th)
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0)).log
        (div_pos_of_neg_of_neg hΘs hΘd).ne'
      have hΘdne := hΘd.ne
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      rw [div_div_div_cancel_right₀ hΘdne, mul_div_assoc]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hc.le hcontlog hderiv
      (hwcont.intervalIntegrable_of_Icc hc.le)
    rw [hcongr, intervalIntegral.integral_div, hFTC]
    simp only [div_self hΘd.ne, Real.log_one, sub_zero]
    field_simp
  have hgain := (landing_gain_of_conclusions W hW P hP hComp N1 hN1 k D hC hbox).2.2
  rw [hC.traj_eq] at hgain
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope SkeletonReadout.Pamp
  simp only [Stage1Readout.tOne_one, Stage1Readout.tB_one, Stage1Readout.tA_one,
      Stage1Readout.Gam_one,
    Stage1Readout.sigma_zero, Stage1Readout.Lam_one, inv_eq_one_div]
  rw [(hids _ htbmem).1, hΘa]
  refine ⟨?_, ?_, hgain.1, hgain.2⟩
  · intro a ha b hb hab
    change -(Protocol.readout W P N1 k).Theta 1 a ≤ -(Protocol.readout W P N1 k).Theta 1 b
    rw [(hids a ha).1, (hids b hb).1]
    exact hmonoFam ha hb hab
  · have hΘta :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 ≠ 0 := by linarith [hPa, hPapos]
    have hΘt1 :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 ≠ 0 := (hnegall _ ht1mem).ne
    have hΘtd :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0 ≠ 0 :=
      (hnegall _ htdmem).ne
    have hΘtb :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 ≠ 0 := (hnegall _ htbmem).ne
    have hΘt1eq :
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 =
        Real.exp 1 * ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).ta (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0 := by
      grind
    rw [hI1, hI2, neg_div_neg_eq, Real.log_div hΘtb hΘta, Real.log_div hΘtd hΘt1,
      Real.log_div hΘtb hΘtd, hΘt1eq, Real.log_mul (Real.exp_pos 1).ne' hΘta, Real.log_exp]
    ring

end Stage1Rows
end StageAux
end Skeleton
end AffineCore
