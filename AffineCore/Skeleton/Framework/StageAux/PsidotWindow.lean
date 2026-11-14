/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.CloseInstances
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.InstanceFacts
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
# Continuity of the stirring rate on a stage window

`psidot_continuousOn_window`: in standing, with the stage conclusions and regular inputs, the
readout stirring rate `psidot` is continuous on the whole window `[tIn, tB]` of layer `d.j + 1`,
including the junction with the next stage at `tB`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace PsidotWindow

open Leaves Protocol Protocol.StageSetup

/-- In standing, the protocol starts no later than the planting time of stage `d.j`. -/
theorem H0_tin_le_tIn {d : LeafData} (hst : GenStanding d) :
    d.pd.H0.tin ≤ Readout.tIn d.pd d.j := by
  have hch : ∀ n, 1 ≤ n → n < d.j + 1 → d.S.tIn n < d.S.tIn (n + 1) :=
    fun n hn hnm ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hst.hH.times n hn hnm
      linarith
  have e0 : d.pd.H0.tin = d.S.tIn 1 := (Bridge.readout_tIn_succ d.W d.P d.N1 d.k 0).symm
  have ej : Readout.tIn d.pd d.j = d.S.tIn (d.j + 1) :=
    (Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j).symm
  rw [e0, ej]
  have hj := hst.one_le
  exact (UpToGlue.tIn_lt_tIn_of_chain hch 1 (d.j + 1) le_rfl (by omega) le_rfl).le

/-- In standing, with the stage conclusions, regular inputs and nonnegative inputs of the next
stage, the readout stirring rate is continuous on `[tIn (d.j + 1), tB (d.j + 1)]`. -/
theorem psidot_continuousOn_window (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hreg : RegularInputs d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j))
    (hΓ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Gam) (hΛ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Lam)
    (hh' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).horizon) :
    ContinuousOn (Protocol.readout d.W d.P d.N1 d.k).psidot
      (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) := by
  obtain ⟨etin, -, -, etb, -, etraj, -⟩ := Bridge.stage_times_eq d.pd d.j
  have eIn : (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) = Readout.tIn d.pd d.j :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have eB : (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) = Readout.tB d.pd d.j :=
    Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
  have hH0 := H0_tin_le_tIn hst
  have hsol := traj_solves hC
  have epd : d.pd = protocolData d.W.CS d.P d.N1 d.k := rfl
  have hgc : ContinuousOn (fun t : ℝ ↦ ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th) t
      ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t)).psi) (Icc
        (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) := by
    have hF :=
      (smooth_fieldAt hreg ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th)).continuousOn
    have hpair : ContinuousOn (fun t : ℝ ↦
        (t, (Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t))
        (Icc (Readout.stageSetup d.pd d.j).tin
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) :=
      continuousOn_id.prodMk hsol.cont
    have hmaps : MapsTo (fun t : ℝ ↦ (t, (Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t))
        (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
        ((univ : Set ℝ) ×ˢ (Readout.stageSetup d.pd d.j).U d.pd.th) :=
      fun t ht ↦ ⟨mem_univ _, hsol.mem t ht⟩
    have h1 : ContinuousOn (fun t : ℝ ↦ (Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th) t
        ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t))
        (Icc (Readout.stageSetup d.pd d.j).tin
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) :=
      ContinuousOn.comp (g := fun p : ℝ × StageState (d.j + 1) ↦
        (Readout.stageSetup d.pd d.j).fieldAt
        d.pd.pr d.pd.th ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th) p.1 p.2)
        (f := fun t : ℝ ↦ (t, (Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t)) hF hpair hmaps
    exact (StageState.continuous_psi (m := d.j + 1)).comp_continuousOn h1
  have heq : EqOn (Protocol.readout d.W d.P d.N1 d.k).psidot
      (fun t : ℝ ↦ ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th) t
      ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th t)).psi)
      (Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) := by
    intro t ht
    have ht' : Readout.tIn d.pd d.j ≤ t := etin ▸ ht.1
    by_cases hlt : t < Readout.tB d.pd d.j
    · have hidx := CloseInstances.idx0_at d hst (m := d.j + 1) (by omega) le_rfl t
        ⟨eIn ▸ ht', eB ▸ hlt⟩
      rw [Nat.add_sub_cancel] at hidx
      have h := Bridge.readout_psidot_eq d.W d.P d.N1 d.k (hH0.trans ht') hidx
      rw [← epd] at h
      rw [etraj] at h
      exact h
    · have htb : t = Readout.tB d.pd d.j := le_antisymm (etb.symm ▸ ht.2) (not_lt.1 hlt)
      subst htb
      have hpr : Regularity.ProfileFacts d.pd.pr := by
        rw [show d.pd.pr = ⟨d.P.eta, d.P.eta2⟩ from Protocol.protocolData_pr d.W.CS d.P d.N1 d.k]
        exact profileFacts_of_admissible hst.hP
      have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
        have h := hst.sched.Gam_pos
        unfold LeafData.S at h
        rw [ReadoutDict.readout_Gam_succ] at h
        exact h
      have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
        have h := hst.sched.Lam_pos
        rw [ReadoutDict.readout_Lam_succ] at h
        exact h
      have hle : d.pd.H0.tin ≤ Readout.tIn d.pd (d.j + 1) := hH0.trans ht'
      obtain ⟨-, -, -, -, hpsidot⟩ := CloseInstancesB.readout_tb_agrees d hidxB hle hpr hΓ' hΛ' hh'
      have e1 : (Protocol.readout d.W d.P d.N1 d.k).psidot (Readout.tB d.pd d.j) =
          Readings.feedback d.P.eta (Readout.stageSetup d.pd d.j).P
            ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
            ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
              ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (d.j + 1) := hpsidot
      rw [e1]
      change _ = StageField.control d.pd.pr (Readout.stageSetup d.pd d.j).P
          (Readout.stageSetup d.pd d.j).clock
        ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th))
        (Readout.tB d.pd d.j) ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          (Readout.tB d.pd d.j))
      have hc := ReadoutDict.control_at_tb d.W d.P d.N1 d.k d.j hpr hst.hP.eta_one
          hst.hP.eta2_support hΓ hΛ
        ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
      rw [← epd] at hc
      rw [etb, hc]
  rw [eIn, eB, etin, etb]
  exact hgc.congr heq

end PsidotWindow
end StageAux
end Skeleton
end AffineCore
