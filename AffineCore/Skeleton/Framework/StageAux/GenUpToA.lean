/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
public import AffineCore.Skeleton.Framework.StageAux.JunctionInstance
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
# Lemma S (a) across a stage

Part (a) of Lemma S says that the angle `ψ` is smooth with derivative `psidot` and vanishes until
the first stage starts. `stage_psi_facts` gives smoothness and the derivative on the window of stage
`m` from the stage conclusions, and `a_continue` extends `StirringAngleSmoothUpTo` from
`tIn (n + 2)` to `tB (n + 2)`.
-/

public section

noncomputable section

open Set

open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToA

/-- From the stage conclusions, `ψ` along the stage trajectory is smooth on the stage window with
derivative the `ψ` component of the field, and the readout `psi` agrees with it there. -/
theorem stage_psi_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    {D : Protocol.StageSetup.StageRunData m} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m) D)
    (h0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
    (hidx : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (m + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    ContDiffOn ℝ ∞ (fun t ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
    (∀ t ∈ Ico (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi) ∧
    (∀ t ∈ Ioo (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      HasDerivAt (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).psidot t) t) := by
  have hpf := ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hNm : ∀ i : Fin (m + 1),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  obtain ⟨etIn, -, -, etB, -, etraj, -⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) m
  have hsol := traj_solves hC
  have hf :=
    Regularity.contDiffOn_field
        (P := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P)
        (th := (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) hth
      hpf.eta_smooth hpf.eta2_smooth hNm
  have hx : ContDiffOn ℝ ∞ ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
    hsol.contDiffOn (hf.mono fun p hp ↦ Regularity.mem_W.2 hp.2)
  have hwin :
      ∀ t ∈ Ico (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.readout W P N1 k).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi := by
    intro t ht
    have hidx' := hidx t ⟨by rw [etIn]; exact ht.1, by rw [Protocol.tIn_succ, etB]; exact ht.2⟩
    rw [← etraj]
    exact Bridge.readout_psi_eq W P N1 k (h0.trans (by rw [etIn]; exact ht.1)) hidx'
  refine ⟨contDiff_fst.comp_contDiffOn hx, hwin, fun t ht ↦ ?_⟩
  have hidx' := hidx t ⟨by rw [etIn]; exact ht.1.le, by rw [Protocol.tIn_succ, etB]; exact ht.2⟩
  have hd := StageState.hasDerivAt_psi (hsol.derivAt t ht)
  have hev : (Protocol.readout W P N1 k).psi =ᶠ[nhds t] fun s ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th s).psi :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hwin s ⟨hs.1.le, hs.2⟩
  rw [Bridge.readout_psidot_eq W P N1 k (h0.trans (by rw [etIn]; exact ht.1.le)) hidx', etraj]
  exact hd.congr_of_eventuallyEq hev

/-- Extends `StirringAngleSmoothUpTo` from `tIn (n + 2)` to `tB (n + 2)`, given the stage
conclusions and the stage index on the window. -/
theorem a_continue (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    {D : Protocol.StageSetup.StageRunData (n + 1)} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) D)
    (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
    (hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam)
    (h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    (hidxL : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n)
    (hidxR : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1)
    (ha : StageAnalysis.StirringAngleSmoothUpTo (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2))) :
    StageAnalysis.StirringAngleSmoothUpTo (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB (n + 2)) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨a, b, h1a, hab, hbb, _, hψJ, -, -, hderJ, -⟩ :=
    JunctionInstance.readout_smooth_across W P N1 k n hP hN hND hlamMax hta hΓ hΛ hC hΓ2 hΛ2
      h0n hidxL hidxR
  have h0n1 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
    rw [Protocol.tIn_succ]
    refine h0n.trans ?_
    obtain ⟨etIn, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
    rw [etIn, etB]
    have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen =
        1 := ReadoutDict.inputs_blendLen W P N1 k n
    have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
        1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
      rfl
    have := one_div_pos.2 hΓ
    linarith
  obtain ⟨hxψ, hwin, hder2⟩ := stage_psi_facts W P N1 k (n + 1) hP hN hC h0n1 hidxR
  have eT0 : (Protocol.readout W P N1 k).tIn (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have eT1 : (Protocol.readout W P N1 k).tB (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Bridge.readout_tB_succ W P N1 k (n + 1)
  have htin2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := rfl
  have hGT1 : ∀ x ∈ Ico (0 : ℝ) ((Protocol.readout W P N1 k).tB (n + 2)), x <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := fun x hx ↦ by
    grind
  have hHG : ∀ x ∈ Ico (0 : ℝ) ((Protocol.readout W P N1 k).tB (n + 2)), x <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin →
      Ico 0 ((Protocol.readout W P N1 k).tIn (n + 2)) ∈
        nhdsWithin x (Ico 0 ((Protocol.readout W P N1 k).tB (n + 2))) := by
    intro x _ hxT
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hxT)) fun y hy ↦ ?_
    exact ⟨hy.1.1, by rw [eT0]; exact hy.2⟩
  have hSG : ∀ x ∈ Ico (0 : ℝ) ((Protocol.readout W P N1 k).tB (n + 2)),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin < x →
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) ∈
        nhdsWithin x (Ico 0 ((Protocol.readout W P N1 k).tB (n + 2))) := by
    intro x _ hxT
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxT)) fun y hy ↦ ?_
    exact ⟨le_of_lt hy.2, (hGT1 y hy.1).le⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ha3, ha4⟩
  · rcases lt_or_ge x (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).tin with hlt | hge
    · have hxH : x ∈ Ico (0 : ℝ) ((Protocol.readout W P N1 k).tIn (n + 2)) := ⟨hx.1,
          by rw [eT0]; exact hlt⟩
      exact (ha1 x hxH).mono_of_mem_nhdsWithin (hHG x hx hlt)
    · rcases lt_or_ge x b with hxb | hxb
      · have hxI : x ∈ Ioo a b := ⟨hab.trans_le (htin2 ▸ hge), hxb⟩
        exact (hψJ x ⟨hxI.1.le, hxI.2.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds hxI.1 hxI.2))
            fun y hy ↦ ⟨hy.2.1.le, hy.2.2.le⟩)
      · have hxT : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin <
            x := lt_of_lt_of_le (htin2 ▸ hbb) hxb
        have h1 : ContDiffWithinAt ℝ ∞ (fun t ↦
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi)
            (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
              ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) x :=
          hxψ x ⟨hxT.le, (hGT1 x hx).le⟩
        have h2 := h1.mono_of_mem_nhdsWithin (hSG x hx hxT)
        have hev :
            (Protocol.readout W P N1 k).psi =ᶠ[nhdsWithin x
              (Ico 0 ((Protocol.readout W P N1 k).tB (n + 2)))] fun t ↦
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
              (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th t).psi :=
          Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxT))
            fun y hy ↦ hwin y ⟨le_of_lt hy.2, hGT1 y hy.1⟩
        exact h2.congr_of_eventuallyEq hev (hwin x ⟨hxT.le, hGT1 x hx⟩)
  · rcases lt_or_ge x (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).tin with hlt | hge
    · have hxH : x ∈ Ico (0 : ℝ) ((Protocol.readout W P N1 k).tIn (n + 2)) := ⟨hx.1,
          by rw [eT0]; exact hlt⟩
      exact (ha2 x hxH).mono_of_mem_nhdsWithin (hHG x hx hlt)
    · rcases lt_or_ge x b with hxb | hxb
      · exact (hderJ x ⟨hab.trans_le (htin2 ▸ hge), hxb⟩).hasDerivWithinAt
      · exact (hder2 x ⟨lt_of_lt_of_le (htin2 ▸ hbb) hxb, hGT1 x hx⟩).hasDerivWithinAt

end GenUpToA
end StageAux
end Skeleton
end AffineCore
