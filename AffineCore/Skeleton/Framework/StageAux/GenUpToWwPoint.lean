/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.CloseCarry

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts
public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The rotation rate at the end of a stage

At the end `tB` of a stage the stirring control is the feedback of the landed layer:
`psidot (tB) = feedback (j + 1) (tB)` (`psidot_tB_eq_feedback`,
`psidot_tB_eq_feedback_of_standing`). This is the point value used by the witness part (W) of Lemma
S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWwPoint

open StageAnalysis Leaves

/-- With positive clock size and rates, the rate `Γ`, steer rate `Λ` and horizon of stage `j + 1`
are nonnegative. -/
private theorem inputs_succ_nonneg (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hW : W.Valid) (hσ : 0 < (Protocol.readout W P N1 k).sigma j)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1 + 1))
    (hΛ : 0 < SkeletonReadout.Lam P N1 k (j + 1 + 1)) :
    0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).Gam ∧
      0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).Lam ∧
      0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).horizon := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ReadoutDict.readout_Gam_succ W P N1 k (j + 1)]; exact hΓ.le
  · rw [← ReadoutDict.readout_Lam_succ W P N1 k (j + 1)]; exact hΛ.le
  · rw [ReadoutDict.inputs_eq_scheduleOf W P N1 k (j + 1)]
    unfold Protocol.scheduleOf
    simp only [show ¬ (j + 1 + 1 ≤ 1) from by omega, ite_false, Nat.add_sub_cancel]
    exact div_nonneg (by linarith [hW.CS_gt]) hσ.le

/-- With the covectors pointing upwards at `tB (j + 1)`, the readout `psidot` there is the feedback
rate of layer `j + 1`. -/
private theorem psidot_tB_eq_feedback (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : HypConsts) {j : ℕ} (hP : P.Admissible)
    (hH : HypH C P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hnew : (Protocol.readout W P N1 k).tIn (j + 1) < (Protocol.readout W P N1 k).tA (j + 1) ∧
      (Protocol.readout W P N1 k).tA (j + 1) < (Protocol.readout W P N1 k).tOne (j + 1) ∧
      (Protocol.readout W P N1 k).tOne (j + 1) < (Protocol.readout W P N1 k).tB (j + 1) ∧
      (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 1 + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
    (hΓ : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).Gam)
    (hΛ : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).Lam)
    (hh : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).horizon)
    (hz2 : ∀ i, 1 ≤ i → i ≤ j →
      0 < ((Protocol.readout W P N1 k).zeta i ((Protocol.readout W P N1 k).tB (j + 1))) 1) :
    (Protocol.readout W P N1 k).psidot ((Protocol.readout W P N1 k).tB (j + 1)) =
      (Protocol.readout W P N1 k).feedback P N1 k (j + 1)
        ((Protocol.readout W P N1 k).tB (j + 1)) := by
  have hT : (Protocol.readout W P N1 k).tB (j + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1) := by rfl
  rw [hT]
  have ht0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1) := by
    have h1 : (Protocol.protocolData W.CS P N1 k).H0.tin = (Protocol.readout W P N1 k).tIn 1 := by
      rfl
    rw [h1, ← hT]
    exact (CloseCarry.tIn_le_tIn hH 1 (j + 1) le_rfl (by omega) le_rfl).trans
      (hnew.1.trans (hnew.2.1.trans hnew.2.2.1)).le
  rw [ReadoutDict.readout_psidot_eq_control W P N1 k ht0 hidx]
  have hsign : ∀ i : Fin (j + 1 + 1), i < (⟨j, by omega⟩ : Fin (j + 1 + 1)) →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (j + 1)).traj
          (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1))) i) 1 := by
    intro i hi
    rw [← Bridge.readout_zeta_eq W P N1 k hidx i, ← hT]
    have hi' : i.val < j := by rwa [Fin.lt_def] at hi
    exact hz2 (i.val + 1) (by omega) (by omega)
  rw [(ReadoutDict.readout_feedback_succ W P N1 k hidx ⟨j, by omega⟩ hsign).2]
  obtain ⟨etIn, -, -, -, -, etraj, eP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (j + 1)
  rw [etraj, eP, etIn, Protocol.traj_tin,
    ReadoutDict.control_at_tin_succ W P N1 k j (Protocol.profileFacts_of_admissible hP) hΓ hΛ hh,
    Protocol.stageSetup_succ_x0, Protocol.stageSetup_succ_P,
    show P.eta = (Protocol.protocolData W.CS P N1 k).pr.eta from rfl,
    Protocol.feedback_plantState le_rfl]
  obtain ⟨-, -, -, etB, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) j
  rw [← etIn, ← etB, ← Protocol.tIn_succ]

/-- For leaf data in standing, every old covector points upwards at `tB (j + 1)`. -/
private theorem zeta2_old_pos_at_tB (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ d.j) :
    0 < (d.S.zeta i (d.S.tB (d.j + 1))) 1 := by
  obtain ⟨hm, lv, lo, up, hfal, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hidxB
  obtain ⟨h1, h2, h3, -⟩ := hT.times_new
  have hW : d.S.tIn (d.j + 1) ≤ d.S.tB (d.j + 1) := (h1.trans (h2.trans h3)).le
  have hmem : d.S.tB (d.j + 1) ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)) := ⟨hW, le_rfl⟩
  have h413 := (lo.oldStrain _ sel.lam_mem (d.S.tB (d.j + 1))).2.2.2 hm (sel.bootBJ _ hmem)
    sel.hypH_fam (sel.bootB_fam _ le_rfl) (d.S.tB (d.j + 1)) hmem
  have hz := h413.2.2.2.2.1 i hi (by omega)
  rw [FamilyAtLam.atLam_zeta_eq hfal hmem hi (by omega)] at hz
  have hpos : 0 < 1 - d.L.kZeta2 * d.epsS :=
    hst.hW.zeta2Lo_pos.trans hst.hsmall.chart_window
  exact hpos.trans_le hz

/-- For leaf data in standing with the closed statements, the stage conclusions and the schedule
facts, `psidot (tB) = feedback (j + 1) (tB)`. -/
theorem psidot_tB_eq_feedback_of_standing (d : LeafData) (hst : GenStanding d)
    (hCS : CloseStatements)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    d.S.psidot (d.S.tB (d.j + 1)) = d.S.feedback d.P d.N1 d.k (d.j + 1) (d.S.tB (d.j + 1)) := by
  obtain ⟨hΓ, hΛ, hh⟩ := inputs_succ_nonneg d.W d.P d.N1 d.k hst.hW
    (hst.hH.sigma_pos d.j (Nat.lt_succ_self _)) hSch.Gam_pos hSch.Lam_pos
  exact psidot_tB_eq_feedback d.W d.P d.N1 d.k d.C hst.hP hst.hH hT.times_new hidxB
    hΓ hΛ hh (fun i hi hij ↦ zeta2_old_pos_at_tB d hst hCS hC hT hidxB hi hij)

end GenUpToWwPoint
end StageAux
end Skeleton
end AffineCore
