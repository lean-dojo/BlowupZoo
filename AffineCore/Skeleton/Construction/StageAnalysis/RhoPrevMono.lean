/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.RhoPrevMonotone
import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactTopFrameAux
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
# The previous covector does not shrink during a stage

The log length `rho` of the covector of the layer just below the newest never falls below its
planting value during stage `j`, for any member of the kick family whose growth, blend and steer
stay in the recovered boxes. `rhoPrev_nondecreasing_along_member_of_boxes` serves the sign leaf
`LandingNonnegAtMaxStatement`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.RhoPrevMono

open AffineCore.Leaves AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
  AffineCore.Skeleton.StageAux

/-- Along the stage solution with kick `λ`, if it agrees with the virtual growth up to `t_a` and
with the pre-steer trajectory up to `t_1`, and the growth, blend and steer states lie in their
recovered boxes, then `rho` of the previous layer at time `t` is at least its value at planting, for
every `t ∈ [t_in, t_b]`. -/
theorem rhoPrev_nondecreasing_along_member_of_boxes (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    (hfamG : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hrecG : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta
      d.pd.pr d.pd.th),
      ((recordOf d).gBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hfamB : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hrecB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hrecS : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      ((recordOf d).sBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t)) :
    ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (BoxesGeneric.prevIdx d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
          (BoxesGeneric.prevIdx d.j) := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  set pd := d.pd
  set Sset := Readout.stageSetup pd d.j
  set x := Sset.family pd.pr pd.th lam
  have hsol' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.control pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th lam))) (Sset.U pd.th)
      Sset.tin (Sset.tb pd.pr pd.th) x := hsol
  have hx0 : x Sset.tin = Sset.x0 := ODE.flow_self
  have hth := hst.thNonneg
  have hz : ∀ s ∈ Icc Sset.tin (Sset.tb pd.pr pd.th),
      Readings.zeta Sset.P (x s) (BoxesGeneric.prevIdx d.j) ≠ 0 :=
    fun s hs ↦ Along.zeta_ne_zero_of_mem_Uopen hth.len (hsol'.mem s hs) _
  have hFpos := BoxesGrowth.frozen_pos_of_standing hst d.cG.cap
  have hsc := hst.boxFacts.scales
  obtain ⟨hz2G, hz2B, hz2S, hOmG, hOmB, hOmS, hvG, hvB, hvS⟩ :=
    RhoPrevMonotone.rpm_signs_of_standing d hst
  obtain ⟨eG, eB, eS⟩ := RhoPrevMonotone.rpm_vthOldHiR_eq d hst
  have hT := RhoPrevMonotone.rpm_tiltBudget_of_standing d hst
  have hfacts : ∀ s ∈ Icc Sset.tin (Sset.tb pd.pr pd.th),
      RhoPrevMonotone.RpmFacts Sset.P (x s) := by
    intro s hs
    by_cases h1 : s ≤ Sset.ta pd.pr pd.th
    · have heq : x s = Sset.virtualGrowth pd.pr pd.th s := hfamG ⟨hs.1, h1⟩
      have hrec' : (Boxes.ofList (BoxesGrowth.growthList d.cG pd d.j)
          (BoxesGrowth.growthC d.cG pd d.j)).InRecovered (x s) := by
        have h := hrecG s ⟨hs.1, h1⟩
        rwa [Skeleton.StageAux.RecoverBCompactTopFrameAux.rbc_a_recordOf_gBoxes_eq d pd hn,
            ← heq] at h
      exact RhoPrevMonotone.rpm_facts_of_growthRecovered (c := d.cG.box)
        (F := BoxesGrowth.Frozen.ofStage d.cG.cap pd d.j) hrec' hOmG
        (fun i hi ↦ (hFpos.sig_pos i (by omega)).le) hvG (fun i ↦ (hFpos.s_pos i).le)
        (fun k hk ↦ by rw [eG]; exact hT k hk)
    · by_cases h2 : s ≤ Sset.t1 pd.pr pd.th
      · have heq : x s = Sset.preSteer pd.pr pd.th s := hfamB ⟨hs.1, h2⟩
        have hrec' : (BoxesGeneric.blendBoxes d.cB pd d.j).InRecovered (x s) := by
          have h := hrecB s ⟨(not_le.1 h1).le, h2⟩
          rwa [RhoPrevMonotone.rpm_recordOf_bBoxes_eq d pd hn, ← heq] at h
        exact RhoPrevMonotone.rpm_facts_of_blendRecovered hrec' hOmB
          (fun i hi ↦ (hsc.sig i (by omega)).le) hvB (fun i hi ↦ (hsc.tilt i hi).le)
          (fun k hk ↦ by rw [eB]; exact hT k hk)
      · have hrec' : (BoxesGeneric.steerBoxes d.cS pd d.j).InRecovered (x s) := by
          have h := hrecS s ⟨(not_le.1 h2).le, hs.2⟩
          rwa [RhoPrevMonotone.rpm_recordOf_sBoxes_eq d pd hn] at h
        exact RhoPrevMonotone.rpm_facts_of_steerRecovered hrec' hOmS
          (fun i hi ↦ (hsc.sig i (by omega)).le) hvS (fun i hi ↦ (hsc.tilt i hi).le)
          (fun k hk ↦ by rw [eS]; exact hT k hk)
  intro t ht
  have ht' : t ∈ Icc Sset.tin (Sset.tb pd.pr pd.th) := by
    rw [(Bridge.stage_times_eq pd d.j).1, (Bridge.stage_times_eq pd d.j).2.2.2.1] at ht; exact ht
  rw [← hx0]
  exact RhoPrevMonotone.rpm_rho_sub_nonneg hsol' (BoxesGeneric.prevIdx d.j) hz
    (fun s hs k hk ↦ (hfacts s (Ioo_subset_Icc_self hs)).chart k hk)
    (fun s _ k _ ↦ (RecoverGParentCore.eta_mem_unit hst.hP _).1)
    (fun s hs k hk ↦ (hfacts s (Ioo_subset_Icc_self hs)).omega k hk)
    (fun s hs k hk ↦ (hfacts s (Ioo_subset_Icc_self hs)).theta k hk) t ht'

end AffineCore.Construction.StageAnalysis.RhoPrevMono
