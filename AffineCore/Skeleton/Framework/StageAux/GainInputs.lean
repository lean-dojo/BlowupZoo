/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Conclusions

public import AffineCore.Skeleton.Framework.StageAux.GainAtFamily
public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.SelectedSteer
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
import Mathlib.Topology.Sheaves.Init

/-!
# Inputs of the gain statement

`gain_inputs_of_standing` collects, for leaf data in standing with the stage conclusions, the facts
on the selected family readout that the gain statement of the blend and steer uses: the log gain of
the blend in its window and positive amplitudes at `tOne` and `tB`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GainInputs

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- For leaf data in standing with the stage conclusions, the selected family readout has its blend
log gain in the window and positive amplitudes at `tOne` and `tB`. -/
theorem gain_inputs_of_standing (d : LeafData) (hst : GenStanding d) {Rb : LeafData → StageBoxLists}
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((Rb d).runData d.pd d.j))
    (hCS : CloseStatements) :
    SteerReductionHyp d.W d.L d.P d.eps d.epsS d.N1 d.k (GainAtFamily.Rsel d) (d.j + 1)
        (Readout.lam d.pd d.j) (d.S.tB (d.j + 1)) ∧
      (Window.relTol (d.L.kBlendGain * d.epsS)).Mem
        (Real.log ((GainAtFamily.Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1)) /
          (GainAtFamily.Rsel d).Pamp (d.j + 1) (d.S.tA (d.j + 1)))) ∧
      0 < (GainAtFamily.Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1)) ∧
      0 < (GainAtFamily.Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1)) := by
  have hFam := CloseInstances.famAt_top' d hst hC hCS
  have hLow := CloseInstances.lowerAt_top' d hst hC hCS
  have hHtop := CloseInstances.hypH_top d hst
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    let S : SkeletonReadout := readout W P N1 k
    let pd : ProtocolData := protocolData W.CS P N1 k
    let lam : ℝ := Readout.lam pd (n + 1)
    let R : SkeletonReadout := familyReadout W P N1 k (n + 2) lam
    have hH : hypH W L P eps epsS N1 k S (n + 2) := hHtop
    have hclo : Closure W L P eps epsS N1 k (n + 2) := hLow.clos
    have hsmall : SmallEnough W L P eps epsS := hst.hsmall
    have hε4 : eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
    obtain ⟨hσ1, _, hs, _, _, hord1, hord2, hord3, hord4⟩ :=
      ClosureGlue.stage_kit W L P eps epsS N1 k n hsmall hst.hschedF hH
    obtain ⟨Hreg, hΓinp, h1b, _, hHor, -⟩ :=
      ClosureGlue.stage_setup_kit W L P eps epsS N1 k n hst.hW hst.hP hsmall hst.hschedF hH
    have hord : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
        S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord1, hord2, (hord3.trans hord4).le⟩
    have hlamS : lam ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := by
      have h := lam_mem_Icc hC
      rw [ReadoutDict.readout_lamMax_succ]
      exact h
    have hidxTin : Readout.stageIndex pd (S.tIn (n + 2)) = n + 2 - 1 := by
      change Readout.stageIndex pd ((readout W P N1 k).tIn (n + 1 + 1)) = n + 1
      rw [Bridge.readout_tIn_succ]
      exact (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hHR : hypH W L P eps epsS N1 k R (n + 2) :=
      HypHTransport.hypH_familyReadout_of_readout W L P eps epsS N1 k (by omega) lam hidxTin
        (HypHTransport.one_le_tIn W L P eps epsS N1 k hH) hH
    obtain ⟨hbootTB, hblendR, hsteerR⟩ := hclo lam hlamS
    have hJ : BootBJ W S (n + 2) (S.tB (n + 2)) := by
      refine ⟨hord.1.trans (hord.2.1.trans hord.2.2), le_rfl, ?_⟩
      have e1 : S.tB (n + 2) = (Readout.stageSetup pd (n + 1)).tb pd.pr pd.th :=
        Bridge.readout_tB_succ W P N1 k (n + 1)
      have e2 : S.tIn (n + 2) = (Readout.stageSetup pd (n + 1)).tin :=
        Bridge.readout_tIn_succ W P N1 k (n + 1)
      have hthor : (Readout.stageSetup pd (n + 1)).thor =
          (Readout.stageSetup pd (n + 1)).tin + (Readout.inputs pd (n + 1)).horizon := rfl
      have htb := hC.tb_le_thor
      change (Readout.stageSetup pd (n + 1)).tb pd.pr pd.th ≤ (Readout.stageSetup pd (n + 1)).thor
        at htb
      rw [e1, e2, show n + 2 - 2 = n from rfl]
      rw [hthor, hHor] at htb
      linarith
    have hchart : ∀ t ∈ Icc (S.tOne (n + 2)) (S.tB (n + 2)), ∀ i : Fin (n + 2),
        i < Fin.last (n + 1) → 0 < (R.zeta (i.val + 1) t) 1 := by
      intro t ht i hi
      have hi' : i.val < n + 1 := by simpa [Fin.lt_def] using hi
      have ht' : t ∈ Icc (R.tIn (n + 2)) (S.tB (n + 2)) :=
        ⟨hord.1.trans (hord.2.1.trans ht.1), ht.2⟩
      have hle : i.val + 1 ≤ n + 2 - 1 := by omega
      have h := ((hbootTB.2 t ht').2.1 (i.val + 1) (Nat.succ_pos _) hle).2.2
      exact lt_trans (by norm_num) h
    have hctrl := SelectedSteer.family_steer_control W hst.hP N1 k (n + 1) Hreg hC.noDefault hΓinp
      h1b (lam_mem_Icc hC) hchart
    have hHyp := ClosureGlue.steerReductionHyp_family W L P eps epsS N1 k (n + 2) lam (S.tB (n + 2))
      hlamS ⟨hsmall, hε4, (by omega), hHR, hclo, hFam.stepBbox lam hlamS, hFam.stepS lam,
        hFam.oldStrain lam hlamS, hJ, hctrl, hord, hs.1.le,
        (by rw [show n + 2 - 1 = n + 1 from rfl]; exact hσ1), ⟨hord.2.2, le_rfl⟩⟩
    have hsub : ∀ t ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
        |R.phi (n + 2 - 1) t| ≤ blendScale W * S.sTilt P N1 k (n + 2) ∧
          |R.Omega (n + 2 - 1) t| ≤ blendScale W * S.sigma (n + 2 - 1) := by
      intro t ht
      obtain ⟨hφ, hΩ, -⟩ := hblendR t ht
      have hstrict := hsmall.blend_strict
      refine ⟨hφ.trans (mul_le_mul_of_nonneg_right hstrict.le hs.1.le),
        hΩ.trans (mul_le_mul_of_nonneg_right hstrict.le ?_)⟩
      rw [show n + 2 - 1 = n + 1 from rfl]; exact hσ1.le
    have hblend := hFam.stepBgain lam hlamS (S.tOne (n + 2)) (by change 2 ≤ n + 1 + 1; omega)
      (ClosureGlue.bootB_J_mono W S (n + 2) hJ (hord.1.trans hord.2.1) hord.2.2) hHR
      (HypHTransport.bootB_mono hbootTB hord.2.2) hord.2.1 le_rfl hsub rfl
    have hP1 := (hsteerR (S.tOne (n + 2)) ⟨le_rfl, hord.2.2⟩).2.2.2.2.2.2.1
    have hPb := (hsteerR (S.tB (n + 2)) ⟨hord.2.2, le_rfl⟩).2.2.2.2.2.2.1
    exact ⟨hHyp, hblend, hP1, hPb⟩

end GainInputs
end StageAux
end Skeleton
end AffineCore
