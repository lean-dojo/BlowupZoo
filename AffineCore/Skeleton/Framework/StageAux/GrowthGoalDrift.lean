/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BootBReadback

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Framework.StageAux.RecoverGBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.Conclusions
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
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
# The drift clause of step G in standing

We prove the drift clause `GrowthDrift` of step G on every member of the landing family. The key
input is `abs_rho_virtualGrowth_le`: along the growth solution of stage `j` the log length of the
newest covector stays below `kGrowthDrift εs`, from the rate of `rho` in the growth boxes over the
horizon.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthGoalDrift

open Leaves Protocol Protocol.StageSetup
open AffineCore.Construction.StageAnalysis

/-- In standing, with the conclusions of stage `j`, the log length `rho` of the newest covector
along the growth solution satisfies `|rho| ≤ kGrowthDrift εs` on `[tin, tb]`. -/
private theorem abs_rho_virtualGrowth_le (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      |Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j)| ≤
        d.L.kGrowthDrift * d.epsS := by
  intro t ht
  have hthor : (Readout.stageSetup d.pd d.j).thor ∈ Icc (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor := ⟨concl_tin_le_thor hC, le_rfl⟩
  have htt : t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor :=
    ⟨ht.1, ht.2.trans hC.tb_le_thor⟩
  have h1 := RecoverGBudgetsOfStanding.abs_rho_top_le_of_standing d hst hthor
    ⟨GrowthRun.growth_solvesOn d hC hthor, GrowthRun.growth_tin d,
      fun s hs ↦ GrowthRun.growth_inAssumed d hst hC s hs⟩ htt
  have hpre := GrowthPlanting.PreStanding.of hst
  have e1 : d.cG.box.OmOldHiA = 2 * d.W.CW := by rw [hst.hcGeq]; rfl
  have e2 : d.cG.box.OmOldLoA = d.W.cW / 2 := by rw [hst.hcGeq]; rfl
  have e3 : d.cG.box.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcGeq]; rfl
  have e4 : d.cG.box.vthTopHiA = 2 * d.W.Cvth := by rw [hst.hcGeq]; rfl
  have e5 : d.cG.box.vthTopLoA = 0 := by rw [hst.hcGeq]; rfl
  have hdom : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift := by
    have h := hst.hDom.kGrowthDrift_dom
    have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
    have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
    have hCS : 1 < d.W.CS := hst.hW.CS_gt
    nlinarith [mul_pos (mul_pos hCW (pow_pos (zero_lt_one.trans hCv) 2)) (zero_lt_one.trans hCS)]
  have h2 := (GrowthFactsBRatesOfLetters.chiRate_horizon_le hpre e1 e2 e3 e4 e5 hdom).2
  exact h1.trans h2

open AffineCore.StageAnalysis GrowthRun in
/-- In standing, with the conclusions of stage `j`, the drift clause `GrowthDrift` of step G holds
for every kick in `[0, lamMax]` and every `t'`. -/
theorem growthDrift_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)), ∀ t' : ℝ,
      StageAnalysis.GrowthDrift d.W d.L d.P d.eps d.epsS d.N1 d.k
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
        (d.j + 1) t' := by
  intro lam hl t' _ hBJ _ hB hctrl t ht
  have hj := hst.one_le
  rw [lamDom_eq] at hl
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  simp only [Nat.add_sub_cancel] at hctrl
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by
    intro s hs; exact hctrl s (by rw [famR_tIn, ← htimes.1]; exact hs)
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have htI : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j := by
    rw [famR_tIn, ← htimes.1] at ht; exact ⟨ht.1, ht.2.trans ht'.2⟩
  have httin : (su d).tin ≤ t := htimes.1 ▸ htI.1
  have httb : t ≤ (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1 ▸ htI.2
  have hthor : t ∈ Icc (su d).tin (su d).thor := ⟨httin, httb.trans hC.tb_le_thor⟩
  have hxt : (su d).family d.pd.pr d.pd.th lam t = (su d).virtualGrowth d.pd.pr d.pd.th t :=
    heq ⟨httin, by rw [famR_tIn] at ht; exact ht.2⟩
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have hbox := box_recovered d hst hC hthor (BootBReadback.specVthTop_mem d.cG d.pd d.j)
  have hϑ : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1) t =
      BoxesGrowth.relTilt (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := by
    have h := rec_vartheta_eq_relTilt d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    rw [Fin.val_last] at h
    rw [h, ← hxt]; rfl
  have hs : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k (d.j + 1) =
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
    rw [BootBReadback.familyReadout_sTilt_succ, BootBReadback.frozen_s_eq, Fin.val_last]; rfl
  have hlo : (BoxesGrowth.specVthTop d.cG d.pd d.j).lo' =
      d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hhi : (BoxesGrowth.specVthTop d.cG d.pd d.j).hi' =
      d.cG.box.vthTopHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hf : (BoxesGrowth.specVthTop d.cG d.pd d.j).f ((su d).virtualGrowth d.pd.pr d.pd.th t) =
      BoxesGrowth.relTilt (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := rfl
  rw [hlo, hhi, hf, hv.vthTopLoR, hv.vthTopHiR] at hbox
  refine ⟨?_, ?_, ?_⟩
  · rw [hϑ, hs]; linarith [hbox.2]
  · rw [hϑ, hs]; linarith [hbox.1]
  · have hζ := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    rw [Fin.val_last] at hζ
    have hP : (Readout.stageOut d.pd d.j).P = (su d).P :=
      (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2
    change |Real.log ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖| ≤ _
    rw [hζ]
    change |Real.log ‖Readings.zeta (Readout.stageOut d.pd d.j).P
      ((su d).family d.pd.pr d.pd.th lam t) (Fin.last d.j)‖| ≤ _
    rw [hP, hxt]
    exact abs_rho_virtualGrowth_le d hst hC t ⟨httin, httb⟩

end GrowthGoalDrift
end StageAux
end Skeleton
end AffineCore
