/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenContinue
public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The plus and (H4) statements from the closing instances

`statements_of`: at a stage `m ≥ 2` of leaf data in standing, the lower, upper and selected
instances of the closing argument give `GenContinue.PlusStatements` and `H4Statements`.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenInstances

open Leaves StageAnalysis

/-- From `LowerAt`, `UpperAt`, `SelectedAt` and the coefficient rates at stage `m ≥ 2`, the plus
statements and the (H4) statements of the stage. -/
theorem statements_of (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m)
    (lo : CloseInstances.LowerAt d m) (up : CloseInstancesB.UpperAt d m)
    (sel : CloseInstancesC.SelectedAt d m)
    (hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 1))
    (hs0 : 0 ≤ (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k m)
    (htails : HoldTails d.L d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m)
    (hplant : (Protocol.readout d.W d.P d.N1 d.k).Omega m
      ((Protocol.readout d.W d.P d.N1 d.k).tIn m) =
      Real.sqrt ((Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 m
        ((Protocol.readout d.W d.P d.N1 d.k).tIn m) / (Protocol.readout d.W d.P d.N1 d.k).acoef d.P
        d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).tIn m)) *
        (Protocol.readout d.W d.P d.N1 d.k).Theta m ((Protocol.readout d.W d.P d.N1 d.k).tIn m))
    (hconst2 : m = 2 →
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
      ((Protocol.readout d.W d.P d.N1 d.k).tA m),
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k m) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
          ((Protocol.readout d.W d.P d.N1 d.k).tA m)) t ∧
      HasDerivWithinAt ((Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 m) 0
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
          ((Protocol.readout d.W d.P d.N1 d.k).tA m)) t) :
    GenContinue.PlusStatements d.W d.L d.P d.eps d.epsS d.N1 d.k m ∧
      GenContinue.H4Statements d.W d.L d.P d.eps d.epsS d.N1 d.k m := by
  obtain ⟨h01, h12, h23⟩ := sel.times
  have hfal : FamilyAtLam d.W d.P d.N1 d.k m := up.root.2.2.2.2.2.2
  have htA : (Protocol.readout d.W d.P d.N1 d.k).tA m ∈
      Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m) ((Protocol.readout d.W d.P d.N1 d.k).tB m) :=
    ⟨h01.le, (h12.trans h23).le⟩
  have htOne : (Protocol.readout d.W d.P d.N1 d.k).tOne m ∈
      Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m) ((Protocol.readout d.W d.P d.N1 d.k).tB m) :=
    ⟨(h01.trans h12).le, h23.le⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, -, hhitBoxG, -, -, hcoeffG, hratesG, htrackG, htopG, -⟩ :=
    lo.stepG ((Protocol.readout d.W d.P d.N1 d.k).lam m) sel.lam_mem
        ((Protocol.readout d.W d.P d.N1 d.k).tA m)
  have gJ := sel.bootBJ _ htA
  have gB := sel.bootB_fam _ (h12.trans h23).le
  have hLam : SkeletonReadout.Lam d.P d.N1 d.k m = logGain d.P d.N1 d.k m := by
    unfold SkeletonReadout.Lam steerRate; rw [ite_eq_right (by omega)]
  have hhit : (Protocol.readout d.W d.P d.N1 d.k).tA m - (Protocol.readout d.W d.P d.N1 d.k).tIn m ≤
      (1 + d.L.kTau * d.epsS) *
      (logGain d.P d.N1 d.k m / (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m) := by
    have h := (hhitBoxG hm gJ sel.hypH_fam gB sel.control_fam).1
    rw [hLam] at h
    exact h
  have hcoeff := hcoeffG hm gJ sel.hypH_fam gB sel.control_fam
  have hrates := hratesG hm gJ sel.hypH_fam gB sel.control_fam
  have htrack := htrackG hm gJ sel.hypH_fam gB sel.control_fam
  have htop := htopG hm gJ sel.hypH_fam gB sel.control_fam
  obtain ⟨-, -, htrackB, -⟩ :=
    lo.stepB ((Protocol.readout d.W d.P d.N1 d.k).lam m) sel.lam_mem
        ((Protocol.readout d.W d.P d.N1 d.k).tOne m)
  obtain ⟨-, hblend, -⟩ := lo.clos ((Protocol.readout d.W d.P d.N1 d.k).lam m) sel.lam_mem
  have hbs := hst.hsmall.blend_strict
  have henv :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA m)
      ((Protocol.readout d.W d.P d.N1 d.k).tOne m),
      |(Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).phi
          (m - 1) t| ≤ blendScale d.W * (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k m ∧
      |(Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Omega
          (m - 1) t| ≤ blendScale d.W * (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 1) := by
    intro t ht
    obtain ⟨a, b, -⟩ := hblend t ht
    exact ⟨a.trans (mul_le_mul_of_nonneg_right hbs.le hs0),
        b.trans (mul_le_mul_of_nonneg_right hbs.le hσ.le)⟩
  have hB :=
    (htrackB hm (sel.bootBJ _ htOne) sel.hypH_fam (sel.bootB_fam _ h23.le) h12.le le_rfl henv).1
  have tr :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
      ((Protocol.readout d.W d.P d.N1 d.k).tB m),
      (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).acoef
        d.P d.N1 d.k m t = (Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k m t ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k m
          ((Protocol.readout d.W d.P d.N1 d.k).lam m)).bcoef d.P d.N1 m t =
        (Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 m t ∧
      (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).slope
        m t = (Protocol.readout d.W d.P d.N1 d.k).slope m t ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k m
          ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Theta m t =
        (Protocol.readout d.W d.P d.N1 d.k).Theta m t ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k m
          ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Omega m t =
        (Protocol.readout d.W d.P d.N1 d.k).Omega m t ∧
      (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Pamp m
        t = (Protocol.readout d.W d.P d.N1 d.k).Pamp m t := fun t ht ↦
    ⟨CloseInstancesC.atLam_acoef_eq hfal ht hm1 le_rfl,
      CloseInstancesC.atLam_bcoef_eq hfal ht hm1 le_rfl,
      CloseInstancesC.atLam_slope_eq hfal ht hm1 le_rfl,
        FamilyAtLam.atLam_Theta_eq hfal ht hm1 le_rfl,
      FamilyAtLam.atLam_Omega_eq hfal ht hm1 le_rfl, FamilyAtLam.atLam_Pamp_eq hfal ht hm1 le_rfl⟩
  refine
    ⟨{ closure := lo.clos
       familyAtLam := hfal
       root := up.root
       landingValues := up.landingValues
       topPair := fun t ht ↦ ?_ },
     { coeff := fun t ht ↦ ?_
       track := fun t ht ↦ ?_
       rates := fun t ht ↦ ?_
       hit := hhit
       plant := hplant
       mass := ?_
       tails := htails }⟩
  · have htW : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
        ((Protocol.readout d.W d.P d.N1 d.k).tB m) := ⟨ht.1, ht.2.trans h23.le⟩
    obtain ⟨-, -, -, eΘ, eΩ, eP⟩ := tr t htW
    rcases le_or_gt t ((Protocol.readout d.W d.P d.N1 d.k).tA m) with hle | hgt
    · obtain ⟨hΘ, -, hΩ⟩ := htop t ⟨ht.1, hle⟩
      rw [eΘ] at hΘ; rw [eΩ, eP] at hΩ
      exact ⟨hΘ, hΩ⟩
    · obtain ⟨-, -, -, -, -, hΘ, -, hΩ⟩ := hB t ⟨hgt.le, ht.2⟩
      rw [eΘ] at hΘ; rw [eΩ, eP] at hΩ
      exact ⟨hΘ, hΩ⟩
  · have htW : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
        ((Protocol.readout d.W d.P d.N1 d.k).tB m) := ⟨ht.1, ht.2.trans htA.2⟩
    obtain ⟨ea, eb, -, -, -, -⟩ := tr t htW
    obtain ⟨-, ha, hb, hG, -, hE⟩ := hcoeff t ht
    rw [ea] at ha; rw [eb] at hb; rw [ea, eb] at hG hE
    exact ⟨ha, hb, hG, hE⟩
  · have htW : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
        ((Protocol.readout d.W d.P d.N1 d.k).tB m) := ⟨ht.1, ht.2.trans htA.2⟩
    obtain ⟨ea, eb, es, -, -, -⟩ := tr t htW
    obtain ⟨hT, -, -⟩ := htrack t ht
    rw [es, ea, eb] at hT
    exact hT
  · have htW : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
        ((Protocol.readout d.W d.P d.N1 d.k).tB m) := ⟨ht.1, ht.2.trans htA.2⟩
    obtain ⟨ea, eb, -, -, -, -⟩ := tr t htW
    obtain ⟨da, db, hda, hdb, -, -, hsum⟩ := hrates t ht
    rw [ea, eb] at hsum
    have hnn : 0 ≤ 2 * d.L.kLogCoef * d.epsS * (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k
        m / logGain d.P d.N1 d.k m :=
      le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hsum
    by_cases hm2 : m = 2
    · obtain ⟨ha0, hb0⟩ := hconst2 hm2 t ht
      refine ⟨0, 0, ha0, hb0, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
      simpa using hnn
    · have eqa :
          ∀ y ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
          ((Protocol.readout d.W d.P d.N1 d.k).tA m),
          (Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k m y =
          (Protocol.familyReadout d.W d.P d.N1 d.k m
            ((Protocol.readout d.W d.P d.N1 d.k).lam m)).acoef d.P d.N1 d.k m y :=
        fun y hy ↦ (tr y ⟨hy.1, hy.2.trans htA.2⟩).1.symm
      have eqb :
          ∀ y ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
          ((Protocol.readout d.W d.P d.N1 d.k).tA m),
          (Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 m y =
          (Protocol.familyReadout d.W d.P d.N1 d.k m
            ((Protocol.readout d.W d.P d.N1 d.k).lam m)).bcoef d.P d.N1 m y :=
        fun y hy ↦ (tr y ⟨hy.1, hy.2.trans htA.2⟩).2.1.symm
      exact ⟨da, db, hda.congr eqa (eqa t ht), hdb.congr eqb (eqb t ht), hsum, fun h2 ↦
          absurd h2 (by omega)⟩
  · refine GenContinue.mass_of_steerMasses up.steerMasses sel.lam_mem (h12.trans h23).le
        (fun t ht ↦ ?_)
    have htW : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
        ((Protocol.readout d.W d.P d.N1 d.k).tB m) := ⟨htA.1.trans ht.1, ht.2⟩
    constructor
    · unfold SkeletonReadout.ahat
      rw [CloseInstancesC.atLam_calG_eq hfal htW le_rfl,
          FamilyAtLam.atLam_zeta_eq hfal htW hm1 le_rfl]
      rfl
    · unfold SkeletonReadout.bhat
      rw [FamilyAtLam.atLam_zeta_eq hfal htW hm1 le_rfl]
      rfl

end GenInstances
end StageAux
end Skeleton
end AffineCore
