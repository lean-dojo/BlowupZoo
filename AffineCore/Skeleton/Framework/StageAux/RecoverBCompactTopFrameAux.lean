/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun
import AffineCore.Skeleton.Framework.StageAux.FramesAlongStageControl
public import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
public import AffineCore.Skeleton.Leaves.R05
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The flow map of the newest layer during growth

We bound the norm of the flow map of the newest layer along a recovered growth run of a later stage
by `rbcATopFrameR`, built from the shear caps `rbcATopShearCap` of the layers below and the
recovered covector length band `[chiLoR, chiHiR]`. This anchors the flow map at the start of the
blend.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverBCompactTopFrameAux

open AffineCore.Leaves AffineCore.Protocol AffineCore.Protocol.StageSetup
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BoxesGrowth

/-- The shear cap of layer `k` felt by the newest layer: the recovered vorticity band of the older
or the previous layer times its scale. -/
@[expose] def rbcATopShearCap (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  if k.val + 2 ≤ d.j then max |d.cG.box.OmOldLoR| |d.cG.box.OmOldHiR| * sigAt d.pd k
  else max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| * sigAt d.pd (d.j - 1)

/-- Half the sum of the shear caps of the layers below the newest. -/
@[expose] def rbcATopShear (d : LeafData) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1), if k.val + 1 < d.j + 1 then rbcATopShearCap d k else 0

/-- The cap on the flow map norm of the newest layer over the growth horizon. -/
@[expose] def rbcATopFrameR (d : LeafData) : ℝ :=
  d.cG.box.chiHiR *
      (1 + 2 * (d.cG.box.chiLoR)⁻¹ ^ 2 * (rbcATopShear d * (Readout.inputs d.pd d.j).horizon)) +
    (d.cG.box.chiLoR)⁻¹

/-- In standing, the planting facts hold at stage `d.j - 1`. -/
theorem rbc_a_plantingFacts (d : LeafData) (hst : GenStanding d) :
    InitGeneric.PlantingFacts d.C d.W d.P d.N1 d.k (d.j - 1) := by
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hH := hst.hH
  have hidx := (hst.idx d.j (Nat.lt_succ_self _)).2
  rw [hj'] at hH hidx ⊢
  exact InitGeneric.planting_facts_of_hypH hH hidx

/-- For a later stage, the growth boxes of the record are `ofList` of the growth list with the
growth compact set. -/
theorem rbc_a_recordOf_gBoxes_eq (d : LeafData) (pd : ProtocolData) {n : ℕ} (hn : d.j = n + 1) :
    (recordOf d).gBoxes pd d.j = Boxes.ofList (growthList d.cG pd d.j) (growthC d.cG pd d.j) := by
  rw [hn]; rfl

/-- In standing, along a growth run that stays in the recovered growth boxes, the flow map of the
newest layer has norm at most `rbcATopFrameR`. -/
theorem rbc_a_topFrame_anchor (d : LeafData) (hst : GenStanding d) (hchi : 0 < d.cG.box.chiLoR)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hrec : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InRecovered (x t))
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    ‖(x t).M (Fin.last d.j)‖ ≤ rbcATopFrameR d := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  set Sset := Readout.stageSetup d.pd d.j
  set J : Fin (d.j + 1) := Fin.last d.j with hJ
  have hrec' : ∀ s ∈ Icc Sset.tin c,
      (growthBoxes d.cG.box Sset.P (Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (x s) := by
    intro s hs
    have h := hrec s hs
    rwa [rbc_a_recordOf_gBoxes_eq d d.pd hn] at h
  have hR : ∀ s ∈ Icc Sset.tin c, _ := fun s hs ↦
    (inRecovered_iff d.cG.box Sset.P (Frozen.ofStage d.cG.cap d.pd d.j) (x s)).1 (hrec' s hs)
  have hM0 : ‖(x Sset.tin).M J‖ = 1 := by
    rw [hx0]
    have key : ∀ j' : ℕ, ∀ _ : j' = n + 1,
        ‖(Readout.stageSetup d.pd j').x0.M (Fin.last j')‖ = 1 := by
      intro j' h; subst h
      have hp := rbc_a_plantingFacts d hst
      rw [show d.j - 1 = n by omega] at hp
      have e := hp.top_M
      have h1 : ‖(Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).x0.M
          (Fin.last (n + 1))‖ = 1 := by rw [e]; exact ContinuousLinearMap.norm_id
      exact h1
    exact key d.j hn
  have hz0 : ‖Readings.zeta Sset.P (x Sset.tin) J‖ = 1 := by
    rw [hx0]
    have key : ∀ j' : ℕ, ∀ _ : j' = n + 1,
        ‖Readings.zeta (Readout.stageSetup d.pd j').P (Readout.stageSetup d.pd j').x0
          (Fin.last j')‖ = 1 := by
      intro j' h; subst h
      have hp := rbc_a_plantingFacts d hst
      rw [show d.j - 1 = n by omega] at hp
      exact hp.top_zeta_norm
    exact key d.j hn
  have hdet : ∀ s ∈ Icc Sset.tin c, Mat2.det ((x s).M J) = 1 := fun s hs ↦ ((hR s hs).1.2 J).1
  have hζ : ∀ s ∈ Icc Sset.tin c, d.cG.box.chiLoR ≤ ‖Readings.zeta Sset.P (x s) J‖ ∧
      ‖Readings.zeta Sset.P (x s) J‖ ≤ d.cG.box.chiHiR := fun s hs ↦ (hR s hs).2.2.2.2.2.1
  have hth := hst.thNonneg
  have hUs : ∀ s ∈ Icc Sset.tin c, x s ∈ StageField.Uopen d.pd.th Sset.P := fun s hs ↦ hx.mem s hs
  have hD : ContinuousOn (fun s ↦ Readings.Dbelow d.pd.pr.eta Sset.P s (x s)
      (StageField.growthControl d.pd.pr Sset.P s (x s)) (J.val + 1)) (Icc Sset.tin c) :=
    FrameAlongRun.continuousOn_Dbelow_along hst.hP.eta_smooth.continuous hx (J.val + 1)
      (FramesAlongStageControl.continuousOn_growthControl_along hth hst.hP.eta_smooth hx.cont hUs)
      (fun k _ s hs ↦ Along.zeta_ne_zero_of_mem_Uopen hth.len (hUs s hs) k)
  have hmain := FrameAlongRun.frame_norm_along_run_of_shears hst.hP.eta_smooth.continuous hx J hdet
    hD hchi hζ ht
  rw [hM0, hz0, one_mul, div_one, one_div] at hmain
  have heta : ∀ y : ℝ, 0 ≤ d.pd.pr.eta y ∧ d.pd.pr.eta y ≤ 1 :=
    fun y ↦ RecoverGParentCore.eta_mem_unit hst.hP y
  have hB : ∀ s ∈ Icc Sset.tin c, ∀ k : Fin (d.j + 1), k.val + 1 < J.val + 1 →
      |(x s).Omega k| ≤ rbcATopShearCap d k := by
    intro s hs k hk
    have hkJ : k.val < d.j := by rw [hJ, Fin.val_last] at hk; omega
    unfold rbcATopShearCap
    by_cases hold : k.val + 2 ≤ d.j
    · rw [ite_eq_left hold]
      obtain ⟨hlo, hhi⟩ := ((hR s hs).2.2.2.2.2.2.2.2.2.2.1 k hold).1
      have hσ : 0 ≤ sigAt d.pd k :=
        (hst.boxFacts.scales.sig k.val (by omega)).le
      have e : (Frozen.ofStage d.cG.cap d.pd d.j).sig k = sigAt d.pd k := rfl
      rw [e] at hlo hhi
      rw [abs_le]; constructor
      · calc -(max |d.cG.box.OmOldLoR| |d.cG.box.OmOldHiR| * sigAt d.pd k)
            ≤ -(|d.cG.box.OmOldLoR| * sigAt d.pd k) := by
              apply neg_le_neg; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ
          _ ≤ d.cG.box.OmOldLoR * sigAt d.pd k := by
              have := neg_abs_le d.cG.box.OmOldLoR; nlinarith
          _ ≤ (x s).Omega k := hlo
      · calc (x s).Omega k ≤ d.cG.box.OmOldHiR * sigAt d.pd k := hhi
          _ ≤ |d.cG.box.OmOldHiR| * sigAt d.pd k := mul_le_mul_of_nonneg_right (le_abs_self _) hσ
          _ ≤ max |d.cG.box.OmOldLoR| |d.cG.box.OmOldHiR| * sigAt d.pd k :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hσ
    · rw [ite_eq_right hold]
      have hkp : k = BoxesGrowth.prevIdx d.j := Fin.ext (by simp [BoxesGrowth.prevIdx]; omega)
      subst hkp
      obtain ⟨hlo, hhi⟩ := (hR s hs).2.2.2.2.1
      have hσ : 0 ≤ sigAt d.pd (d.j - 1) := (hst.boxFacts.scales.sig (d.j - 1) (by omega)).le
      have e : (Frozen.ofStage d.cG.cap d.pd d.j).sig (BoxesGrowth.prevIdx d.j) =
          sigAt d.pd (d.j - 1) := rfl
      rw [e] at hlo hhi
      rw [abs_le]; constructor
      · calc -(max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| * sigAt d.pd (d.j - 1))
            ≤ -(|d.cG.box.OmPrevLoR| * sigAt d.pd (d.j - 1)) := by
              apply neg_le_neg; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ
          _ ≤ -(d.cG.box.OmPrevLoR * sigAt d.pd (d.j - 1)) := by
              apply neg_le_neg; exact mul_le_mul_of_nonneg_right (le_abs_self _) hσ
          _ ≤ (x s).Omega (BoxesGrowth.prevIdx d.j) := hlo
      · calc (x s).Omega (BoxesGrowth.prevIdx d.j)
            ≤ d.cG.box.OmPrevHiR * sigAt d.pd (d.j - 1) := hhi
          _ ≤ |d.cG.box.OmPrevHiR| * sigAt d.pd (d.j - 1) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hσ
          _ ≤ max |d.cG.box.OmPrevLoR| |d.cG.box.OmPrevHiR| * sigAt d.pd (d.j - 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hσ
  have hI := FrameAlongRun.integral_shearMajorant_le_of_boxes hst.hP.eta_smooth.continuous heta hx
    (J.val + 1) (rbcATopShearCap d) hB ht
  have hShear0 : 0 ≤ rbcATopShear d := by
    unfold rbcATopShear rbcATopShearCap
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
        (hst.boxFacts.scales.sig k.val (by omega)).le
    · exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
        (hst.boxFacts.scales.sig (d.j - 1) (by omega)).le
    · exact le_rfl
  have hIle : ∫ s in Sset.tin..t, FrameAlongRun.shearMajorant d.pd.pr.eta Sset.P x (J.val + 1) s ≤
      rbcATopShear d * (Readout.inputs d.pd d.j).horizon := by
    refine hI.trans ?_
    have e : ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < J.val + 1 then rbcATopShearCap d k else 0) = rbcATopShear d := by rfl
    rw [e]
    have hthor : Sset.thor = Sset.tin + (Readout.inputs d.pd d.j).horizon := rfl
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2, hc.2]) hShear0
  refine hmain.trans ?_
  unfold rbcATopFrameR
  have hχ : 0 ≤ d.cG.box.chiHiR := hchi.le.trans ((hζ t ht).1.trans (hζ t ht).2)
  have h2 : 0 ≤ 2 * (d.cG.box.chiLoR)⁻¹ ^ 2 := by positivity
  have hIle' : (∫ s in Sset.tin..t, FrameAlongRun.shearMajorant d.P.eta Sset.P x (J.val + 1) s) ≤
      rbcATopShear d * (Readout.inputs d.pd d.j).horizon := hIle
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hIle' h2) 1) hχ
  linarith

end AffineCore.Skeleton.StageAux.RecoverBCompactTopFrameAux
