/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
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
import Mathlib.Tactic.Basify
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The blend and steer start inside their recovered bands

The state at `ta`, where the growth ends, must lie in the recovered blend bands, and the state at
`t1` in the recovered steer bands. `InitBCompatible` lists the inequalities between the growth and
blend edges (and the compact sets) that make the first true given the recovered growth bands at `ta`
(`initB_lists`), and `InitSCompatible` those between the blend and steer edges for the second
(`initS_lists`). Both follow from the bundle `GrowthAdequate.InitBSFacts`
(`InitBCompatible.of_facts`, `InitSCompatible.of_facts`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitBlendSteer

open Protocol Protocol.StageSetup

/-- The two tilt charts `BoxesGeneric.tiltIdx` and `BoxesGrowth.tiltChart` agree. -/
theorem tiltIdx_eq {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1)) (i : Fin (m + 1)) :
    BoxesGeneric.tiltIdx P x i = BoxesGrowth.tiltChart P x i := by rfl

/-- `BoxesGeneric.setupAt` is the readout stage setup. -/
theorem setupAt_eq (pd : ProtocolData) (j : ℕ) : BoxesGeneric.setupAt pd j =
    Readout.stageSetup pd j := by rfl

/-- The two definitions of the previous index agree. -/
theorem prevIdx_eq (j : ℕ) : BoxesGeneric.prevIdx j = BoxesGrowth.prevIdx j := by rfl

/-- Inequalities between the growth and blend constants at stage `j`: the blend compact set contains
the growth one, and every recovered growth edge lies inside the recovered blend band of the same
quantity. -/
structure InitBCompatible (cG : BoxesGrowth.GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : Prop where
  /-- The growth horizon does not precede the entry time. -/
  tin_le_thor : (BoxesGeneric.setupAt pd j).tin ≤ (BoxesGeneric.setupAt pd j).thor
  /-- The target temperature magnitude at the growth-to-blend junction is positive. -/
  target_pos : 0 < (BoxesGeneric.setupAt pd j).inp.target
  /-- The recovered blend top-amplitude ratio interval contains the hit value one. -/
  pTop : cB.pTopLoR ≤ 1 ∧ 1 ≤ cB.pTopHiR
  /-- The lower growth slope-ratio edge lies above the lower blend edge. -/
  rLo : cB.rLoR ≤ cG.box.rLoR
  /-- The upper growth slope-ratio edge lies below the upper blend edge. -/
  rHi : cG.box.rHiR ≤ cB.rHiR
  /-- The growth lower angle edge lies above the blend lower angle edge, both scaled by s_*. -/
  psi_lo : (1 - cB.psiTolR) * BoxesGeneric.sStarAt pd ≤
    (1 - cG.box.psiTolR) * BoxesGeneric.sStarAt pd
  /-- The growth upper angle edge lies below the blend upper angle edge, both scaled by s_*. -/
  psi_hi : (1 + cG.box.psiTolR) * BoxesGeneric.sStarAt pd ≤
    (1 + cB.psiTolR) * BoxesGeneric.sStarAt pd
  /-- The growth angle cap fits the blend compact-set angle cap. -/
  psiCap : cG.box.psiCap ≤ cB.conf.psiMax
  /-- For each of the j+1 layers, the frozen growth frame cap fits frameK divided by that layer
  tilt scale. -/
  frame : ∀ i : Fin (j + 1), (BoxesGrowth.Frozen.ofStage cG.cap pd j).normCap i ≤
    cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i
  /-- For every non-top layer i ≠ j, the frozen growth temperature cap fits its blend cap. -/
  theta_old : ∀ i : Fin (j + 1), i.val ≠ j →
    (BoxesGrowth.Frozen.ofStage cG.cap pd j).ThetaCap i ≤ BoxesGeneric.thetaCap cB.conf pd j i
  /-- The hit target fits the blend temperature cap of the top layer i = j. -/
  theta_top : (BoxesGeneric.setupAt pd j).inp.target ≤
    BoxesGeneric.thetaCap cB.conf pd j (Fin.last j)
  /-- For every non-top layer i ≠ j, the frozen growth vorticity cap fits its blend cap. -/
  omega_old : ∀ i : Fin (j + 1), i.val ≠ j →
    (BoxesGrowth.Frozen.ofStage cG.cap pd j).OmegaCap i ≤ BoxesGeneric.omegaCap cB.conf pd j i
  /-- The extreme growth slope ratio times the frozen growing-mode magnitude at the hit fits the
  top blend vorticity cap. -/
  omega_top : max |cG.box.rLoR| |cG.box.rHiR| *
      |(BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0 *
        min (-(BoxesGeneric.setupAt pd j).inp.target)
          (-((BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp / 2))| ≤
    BoxesGeneric.omegaCap cB.conf pd j (Fin.last j)
  /-- The frozen planted growing-mode slope ustar0 is positive. -/
  ustar0_pos : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0
  /-- The blend compact lower covector-length edge lies below the growth lower edge. -/
  lenLo : cB.conf.lenLo ≤ cG.box.lenLoC
  /-- The growth upper covector-length edge fits the blend compact upper edge. -/
  lenHi : cG.box.lenHiC ≤ cB.conf.lenHi
  /-- The growth vertical-component floor is at least the blend compact floor. -/
  z2 : cB.conf.z2Lo ≤ cG.box.z2C
  /-- The recovered growth angle bound of the previous layer fits its blend bound after changing
  varpi to tiltScale. -/
  phiPrev : cG.box.phiPrevR * BoxesGeneric.varpiAt pd j ≤
          cB.phiPrevR * BoxesGeneric.tiltScaleAt pd j
  /-- The growth lower relative-tilt edge minus the previous-angle uncertainty stays above the
  blend top polar-angle lower edge. -/
  phiTop_lo : cB.phiTopLoR * BoxesGeneric.tiltScaleAt pd j ≤
    cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt pd j - cG.box.phiPrevR * BoxesGeneric.varpiAt pd j
  /-- The growth upper relative-tilt edge plus the previous-angle uncertainty stays below the
  blend top polar-angle upper edge. -/
  phiTop_hi : cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt pd j +
          cG.box.phiPrevR * BoxesGeneric.varpiAt pd j ≤
    cB.phiTopHiR * BoxesGeneric.tiltScaleAt pd j
  /-- The scaled blend tolerance for drift of the newest relative tilt is nonnegative. -/
  vthTopDrift : 0 ≤ cB.vthTopDriftR * BoxesGeneric.tiltScaleAt pd j
  /-- The scaled lower growth vorticity edge of the previous layer is at most its blend
  magnitude cap. -/
  omPrev_lo : cG.box.OmPrevLoR * BoxesGeneric.sigAt pd (j - 1) ≤
          cB.omPrevR * BoxesGeneric.sigAt pd (j - 1)
  /-- The scaled upper growth vorticity edge of the previous layer fits its blend magnitude cap. -/
  omPrev_hi : cG.box.OmPrevHiR * BoxesGeneric.sigAt pd (j - 1) ≤
          cB.omPrevR * BoxesGeneric.sigAt pd (j - 1)
  /-- The blend allowance for top-layer log-length drift is nonnegative. -/
  rhoTopDrift : 0 ≤ cB.rhoTopDriftR
  /-- The growth lower previous-layer log-length drift lies above the negative blend tolerance. -/
  rhoDriftPrev_lo : -cB.carried.rhoDriftPrevR ≤
          cG.box.rhoDriftLoR * BoxesGeneric.tiltScaleAt pd (j - 1)
  /-- For j ≥ 2, the growth upper previous-layer log-length drift fits the blend tolerance. -/
  rhoDriftPrev_hi : 2 ≤ j → cG.box.rhoDriftHiR * BoxesGeneric.tiltScaleAt pd (j - 1) ≤
          cB.carried.rhoDriftPrevR
  /-- The blend allowance for previous-layer log-length drift is nonnegative. -/
  rhoDriftPrevR_nonneg : 0 ≤ cB.carried.rhoDriftPrevR
  /-- The growth tolerance for the previous gradient ratio fits the carried blend tolerance. -/
  aPrev : cG.box.aPrevR ≤ cB.carried.aPrevTolR
  /-- For every i < j-1, the scaled old-layer growth lower vorticity edge lies above the blend
  lower edge. -/
  omOld_lo : ∀ i : Fin (j - 1), cB.carried.omOldLoR * BoxesGeneric.sigAt pd i ≤
    cG.box.OmOldLoR * BoxesGeneric.sigAt pd i
  /-- For every i < j-1, the scaled old-layer growth upper vorticity edge lies below the blend
  upper edge. -/
  omOld_hi : ∀ i : Fin (j - 1), cG.box.OmOldHiR * BoxesGeneric.sigAt pd i ≤
    cB.carried.omOldHiR * BoxesGeneric.sigAt pd i
  /-- The growth tolerance for old gradient ratios fits the carried blend tolerance. -/
  aOld : cG.box.aOldR ≤ cB.carried.aOldTolR
  /-- For every i < j, the scaled old relative-tilt growth lower edge lies above the blend lower
  edge. -/
  vthOld_lo : ∀ i : Fin j, cB.carried.vthOldLoR * BoxesGeneric.tiltScaleAt pd i ≤
    cG.box.vthOldLoR * BoxesGeneric.tiltScaleAt pd i
  /-- For every i < j, the scaled old relative-tilt growth upper edge lies below the blend upper
  edge. -/
  vthOld_hi : ∀ i : Fin j, cG.box.vthOldHiR * BoxesGeneric.tiltScaleAt pd i ≤
    cB.carried.vthOldHiR * BoxesGeneric.tiltScaleAt pd i

/-- For `j ≥ 1`, with the growth boxes recovered at `ta` and `InitBCompatible`, the state at `ta`
lies in the recovered blend bands. -/
theorem initB_lists (cG : BoxesGrowth.GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) (hc : InitBCompatible cG cB pd j)
    (hG : (Boxes.ofList (BoxesGrowth.growthList cG pd j) (BoxesGrowth.growthC cG pd j)).InRecovered
      (BoxesGeneric.blendStart pd j))
    (hhit : Readings.Pamp (BoxesGeneric.blendStart pd j) (Fin.last j) =
      (BoxesGeneric.setupAt pd j).inp.target)
    (hrigid : j = 1 → ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
      (BoxesGeneric.prevIdx j)‖ =
      ‖Readings.zeta (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0
        (BoxesGeneric.prevIdx j)‖) :
    (BoxesGeneric.blendBoxes cB pd j).InRecovered (BoxesGeneric.blendStart pd j) := by
  rw [← BoxesGrowth.growthBoxes_ofStage] at hG
  obtain ⟨hconf, h1, h2, h3, h4, h5, h6, h7, h8, h9, hold, hlow⟩ :=
    (BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG
  have hzeta : ∀ i : Fin (j + 1),
      Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j) i =
      BoxesGrowth.adjT ((BoxesGeneric.blendStart pd j).M i) ((Readout.stageSetup pd j).P.p i) :=
    fun i ↦ BoxesGrowth.zeta_eq_adjT_of_mem_confining hconf i
  unfold BoxesGrowth.confining at hconf
  rw [Set.mem_ofPred_eq] at hconf
  obtain ⟨hpsi, hlay⟩ := hconf
  unfold BoxesGeneric.blendBoxes
  rw [Boxes.ofList_inRecovered]
  refine ⟨?_, ?_⟩
  · unfold BoxesGeneric.blendC BoxesGeneric.confine
    rw [Set.mem_ofPred_eq]
    refine ⟨hpsi.trans hc.psiCap, fun i ↦ ?_⟩
    obtain ⟨hdet, hnorm, hlen1, hlen2, hz2, hth, hom⟩ := hlay i
    rw [← hzeta i] at hlen1 hlen2 hz2
    have hcaps : |(BoxesGeneric.blendStart pd j).Theta i| ≤ BoxesGeneric.thetaCap cB.conf pd j i ∧
        |(BoxesGeneric.blendStart pd j).Omega i| ≤ BoxesGeneric.omegaCap cB.conf pd j i := by
      by_cases hij : i.val = j
      · have hi : i = Fin.last j := Fin.ext (by rw [Fin.val_last]; exact hij)
        subst hi
        have hTh : (BoxesGeneric.blendStart pd j).Theta (Fin.last j) =
            -(BoxesGeneric.setupAt pd j).inp.target := by
          have h := hhit
          unfold Readings.Pamp at h
          linarith
        refine ⟨?_, ?_⟩
        · rw [hTh, abs_neg, abs_of_pos hc.target_pos]
          exact hc.theta_top
        · have hr : cG.box.rLoR ≤ (BoxesGeneric.blendStart pd j).Omega (Fin.last j) /
                ((BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0 *
                  min ((BoxesGeneric.blendStart pd j).Theta (Fin.last j))
                    (-((BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp / 2))) ∧
              (BoxesGeneric.blendStart pd j).Omega (Fin.last j) /
                ((BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0 *
                  min ((BoxesGeneric.blendStart pd j).Theta (Fin.last j))
                    (-((BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp / 2))) ≤
                cG.box.rHiR := h8
          rw [hTh] at hr
          set den := (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0 *
            min (-(BoxesGeneric.setupAt pd j).inp.target)
              (-((BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp / 2))
          have hden_ne : den ≠ 0 := by
            have hmin : min (-(BoxesGeneric.setupAt pd j).inp.target)
                (-((BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp / 2)) < 0 :=
              lt_of_le_of_lt (min_le_left _ _) (by linarith [hc.target_pos])
            exact mul_ne_zero hc.ustar0_pos.ne' hmin.ne
          have hΩ : (BoxesGeneric.blendStart pd j).Omega (Fin.last j) =
              (BoxesGeneric.blendStart pd j).Omega (Fin.last j) / den * den := by grind
          have habs : |(BoxesGeneric.blendStart pd j).Omega (Fin.last j) / den| ≤
              max |cG.box.rLoR| |cG.box.rHiR| := by
            rw [abs_le]
            constructor
            · exact le_trans (by
                have := neg_abs_le cG.box.rLoR
                linarith [le_max_left |cG.box.rLoR| |cG.box.rHiR|]) hr.1
            · exact hr.2.trans ((le_abs_self _).trans (le_max_right _ _))
          rw [hΩ, abs_mul]
          exact (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans hc.omega_top
      · exact ⟨hth.trans (hc.theta_old i hij), hom.trans (hc.omega_old i hij)⟩
    exact ⟨hdet, hnorm.trans (hc.frame i), hcaps.1, hcaps.2,
      hc.lenLo.trans hlen1, hlen2.trans hc.lenHi, hz2.1, fun hji ↦ hc.z2.trans (hz2.2 hji)⟩
  · intro b hb
    unfold BoxesGeneric.blendList BoxesGeneric.carriedSegments at hb
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at hb
    have hsplit := HitsFromBoxes.relTilt_last hj (Readout.stageSetup pd j).P
        (BoxesGeneric.blendStart pd j)
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · dsimp only [BoxesGeneric.specPhiPrevB]
      simp only [setupAt_eq, prevIdx_eq, tiltIdx_eq]
      change -(cG.box.phiPrevR * BoxesGeneric.varpiAt pd j) ≤ _ ∧
          _ ≤ cG.box.phiPrevR * BoxesGeneric.varpiAt pd j at h1
      constructor <;> linarith [h1.1, h1.2, hc.phiPrev]
    · dsimp only [BoxesGeneric.specPhiTopB]
      simp only [setupAt_eq, tiltIdx_eq]
      change -(cG.box.phiPrevR * BoxesGeneric.varpiAt pd j) ≤ _ ∧
          _ ≤ cG.box.phiPrevR * BoxesGeneric.varpiAt pd j at h1
      change cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt pd j ≤ _ ∧
          _ ≤ cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt pd j at h3
      rw [hsplit] at h3
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, hc.phiTop_lo, hc.phiTop_hi]
    · dsimp only [BoxesGeneric.specVarthetaTopB]
      simp only [setupAt_eq, RecoverBPampBoxes.varthetaIdx_eq_relTilt]
      constructor <;> linarith [hc.vthTopDrift]
    · dsimp only [BoxesGeneric.specOmegaPrevB]
      simp only [prevIdx_eq]
      change -(cG.box.OmPrevLoR * BoxesGeneric.sigAt pd (j - 1)) ≤ _ ∧
          _ ≤ cG.box.OmPrevHiR * BoxesGeneric.sigAt pd (j - 1) at h4
      constructor <;> linarith [h4.1, h4.2, hc.omPrev_lo, hc.omPrev_hi]
    · dsimp only [BoxesGeneric.specRhoDriftTopB]
      simp only [setupAt_eq]
      rw [sub_self]
      exact ⟨by linarith [hc.rhoTopDrift], hc.rhoTopDrift⟩
    · dsimp only [BoxesGeneric.specRhoDriftPrev]
      simp only [setupAt_eq, prevIdx_eq]
      change cG.box.rhoDriftLoR * BoxesGeneric.tiltScaleAt pd (j - 1) ≤
          Readings.rho (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
            (BoxesGrowth.prevIdx j) -
            Readings.rho (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0
              (BoxesGrowth.prevIdx j) ∧
        Readings.rho (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
          (BoxesGrowth.prevIdx j) -
            Readings.rho (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0
              (BoxesGrowth.prevIdx j) ≤
          cG.box.rhoDriftHiR * BoxesGeneric.tiltScaleAt pd (j - 1) at h6
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · have h0 : Readings.rho (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
            (BoxesGrowth.prevIdx j) -
            Readings.rho (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0
              (BoxesGrowth.prevIdx j) = 0 := by
          unfold Readings.rho
          rw [show BoxesGrowth.prevIdx j = BoxesGeneric.prevIdx j from rfl,
              hrigid (by omega), sub_self]
        rw [h0]
        exact ⟨by linarith [hc.rhoDriftPrevR_nonneg], hc.rhoDriftPrevR_nonneg⟩
      · constructor <;> linarith [h6.1, h6.2, hc.rhoDriftPrev_lo, hc.rhoDriftPrev_hi hj2]
    · dsimp only [BoxesGeneric.specAratioPrev]
      simp only [setupAt_eq, prevIdx_eq]
      unfold BoxesGrowth.ampRatio at h7
      change 1 - cG.box.aPrevR ≤ _ / BoxesGeneric.sigAt pd (j - 1) ^ 2 ∧
          _ / BoxesGeneric.sigAt pd (j - 1) ^ 2 ≤ 1 + cG.box.aPrevR at h7
      constructor <;> linarith [h7.1, h7.2, hc.aPrev]
    · dsimp only [BoxesGeneric.specPampTopB]
      rw [hhit, div_self hc.target_pos.ne']
      exact hc.pTop
    · dsimp only [BoxesGeneric.specSlopeRatioB]
      change cG.box.rLoR ≤ SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd j)
          (BoxesGeneric.seedAmpAt pd j) (Fin.last j)
          (BoxesGeneric.blendStart pd j) ∧
        SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd j) (BoxesGeneric.seedAmpAt pd j) (Fin.last j)
          (BoxesGeneric.blendStart pd j) ≤ cG.box.rHiR at h8
      exact ⟨hc.rLo.trans h8.1, h8.2.trans hc.rHi⟩
    · dsimp only [BoxesGeneric.specPsiB, BoxesGeneric.psiSpec]
      change (1 - cG.box.psiTolR) * BoxesGeneric.sStarAt pd ≤ _ ∧
          _ ≤ (1 + cG.box.psiTolR) * BoxesGeneric.sStarAt pd at h9
      exact ⟨hc.psi_lo.trans h9.1, h9.2.trans hc.psi_hi⟩
    · dsimp only [BoxesGeneric.spec_OmegaOld]
      have h := (hold ⟨i.val, by omega⟩ (by change i.val + 2 ≤ j; omega)).1
      change cG.box.OmOldLoR * BoxesGeneric.sigAt pd i ≤ _ ∧
          _ ≤ cG.box.OmOldHiR * BoxesGeneric.sigAt pd i at h
      constructor <;> linarith [h.1, h.2, hc.omOld_lo i, hc.omOld_hi i]
    · dsimp only [BoxesGeneric.spec_AratioOld]
      simp only [setupAt_eq]
      have h := (hold ⟨i.val, by omega⟩ (by change i.val + 2 ≤ j; omega)).2
      unfold BoxesGrowth.ampRatio at h
      change 1 - cG.box.aOldR ≤ _ / BoxesGeneric.sigAt pd i ^ 2 ∧ _ / BoxesGeneric.sigAt pd i ^ 2 ≤
          1 + cG.box.aOldR at h
      constructor <;> linarith [h.1, h.2, hc.aOld]
    · dsimp only [BoxesGeneric.specVarthetaAll]
      simp only [setupAt_eq, RecoverBPampBoxes.varthetaIdx_eq_relTilt]
      have h := hlow i.castSucc (by rw [Fin.val_castSucc]; omega)
      change cG.box.vthOldLoR * BoxesGeneric.tiltScaleAt pd i ≤ _ ∧
          _ ≤ cG.box.vthOldHiR * BoxesGeneric.tiltScaleAt pd i at h
      constructor <;> linarith [h.1, h.2, hc.vthOld_lo i, hc.vthOld_hi i]

/-- Inequalities between the blend and steer constants at stage `j`: the steer compact set contains
the blend one, and every recovered blend edge, widened by the blend drifts, lies inside the
recovered steer band. -/
structure InitSCompatible (cG : BoxesGrowth.GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Prop where
  /-- The blend ends no earlier than it starts. -/
  ta_le_t1 : (BoxesGeneric.setupAt pd j).ta pd.pr pd.th ≤ (BoxesGeneric.setupAt pd j).t1 pd.pr pd.th
  /-- The recovered blend interval of top-amplitude ratios lies inside the recovered steer
  interval. -/
  pTop : cS.pTopLoR ≤ cB.pTopLoR ∧ cB.pTopHiR ≤ cS.pTopHiR
  /-- The scaled blend lower angle edge lies above the steer lower angle edge. -/
  psi_lo : (1 - cS.psiTolR) * BoxesGeneric.sStarAt pd ≤ (1 - cB.psiTolR) * BoxesGeneric.sStarAt pd
  /-- The scaled blend upper angle edge lies below the steer upper angle edge. -/
  psi_hi : (1 + cB.psiTolR) * BoxesGeneric.sStarAt pd ≤ (1 + cS.psiTolR) * BoxesGeneric.sStarAt pd
  /-- The blend compact angle cap fits the steer compact angle cap. -/
  psiMax : cB.conf.psiMax ≤ cS.conf.psiMax
  /-- For all j+1 layers, the blend frame bound divided by tilt scale fits the steer frame
  bound. -/
  frame : ∀ i : Fin (j + 1), cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i ≤
    cS.conf.frameK / BoxesGeneric.tiltScaleAt pd i
  /-- For all j+1 layers, the blend temperature cap fits the steer temperature cap. -/
  theta : ∀ i : Fin (j + 1), BoxesGeneric.thetaCap cB.conf pd j i ≤
    BoxesGeneric.thetaCap cS.conf pd j i
  /-- For all j+1 layers, the blend vorticity cap fits the steer vorticity cap. -/
  omega : ∀ i : Fin (j + 1), BoxesGeneric.omegaCap cB.conf pd j i ≤
    BoxesGeneric.omegaCap cS.conf pd j i
  /-- The steer compact lower covector-length edge lies below the blend lower edge. -/
  lenLo : cS.conf.lenLo ≤ cB.conf.lenLo
  /-- The blend compact upper covector-length edge fits the steer upper edge. -/
  lenHi : cB.conf.lenHi ≤ cS.conf.lenHi
  /-- The blend vertical-component floor is at least the steer compact floor. -/
  z2 : cS.conf.z2Lo ≤ cB.conf.z2Lo
  /-- The blend compact lower covector-length bound is positive. -/
  lenLo_pos : 0 < cB.conf.lenLo
  /-- The gradient scale sigAt of layer j-1 is positive. -/
  sig_pos : 0 < BoxesGeneric.sigAt pd (j - 1)
  /-- The recovered blend previous-layer angle bound fits the steer bound after changing
  tiltScale to varpi. -/
  phiPrev : cB.phiPrevR * BoxesGeneric.tiltScaleAt pd j ≤ cS.phiPrevR * BoxesGeneric.varpiAt pd j
  /-- The blend top polar-angle lower edge stays above the negative steer cap formed from varpi
  and tiltScale. -/
  phiTop_lo : -(cS.phiTopVarpiR * BoxesGeneric.varpiAt pd j +
    cS.phiTopSR * BoxesGeneric.tiltScaleAt pd j) ≤
    cB.phiTopLoR * BoxesGeneric.tiltScaleAt pd j
  /-- The blend top polar-angle upper edge fits the steer cap formed from varpi and tiltScale. -/
  phiTop_hi : cB.phiTopHiR * BoxesGeneric.tiltScaleAt pd j ≤
    cS.phiTopVarpiR * BoxesGeneric.varpiAt pd j + cS.phiTopSR * BoxesGeneric.tiltScaleAt pd j
  /-- The growth lower relative-tilt edge minus the allowed blend drift stays above the steer
  lower edge. -/
  vthTop_lo : cS.vthTopLoR * BoxesGeneric.tiltScaleAt pd j ≤
    cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt pd j -
      cB.vthTopDriftR * BoxesGeneric.tiltScaleAt pd j
  /-- The growth upper relative-tilt edge plus the allowed blend drift stays below the steer
  upper edge. -/
  vthTop_hi : cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt pd j +
    cB.vthTopDriftR * BoxesGeneric.tiltScaleAt pd j ≤
    cS.vthTopHiR * BoxesGeneric.tiltScaleAt pd j
  /-- The negative blend vorticity cap of the previous layer stays above its scaled steer lower
  edge. -/
  omPrev_lo : cS.omPrevLoR * BoxesGeneric.sigAt pd (j - 1) ≤
    -(cB.omPrevR * BoxesGeneric.sigAt pd (j - 1))
  /-- The blend vorticity cap of the previous layer stays below its scaled steer upper edge. -/
  omPrev_hi : cB.omPrevR * BoxesGeneric.sigAt pd (j - 1) ≤
    cS.omPrevHiR * BoxesGeneric.sigAt pd (j - 1)
  /-- The growth lower bound chiLoR for the newest covector length is positive. -/
  chiLo_pos : 0 < cG.box.chiLoR
  /-- The top covector lower length edge survives the worst negative blend log-length drift. -/
  lenTop_lo : cS.lenLoR ≤ cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)
  /-- The top covector upper length edge contains the growth bound after positive blend
  log-length drift. -/
  lenTop_hi : cG.box.chiHiR * Real.exp cB.rhoTopDriftR ≤ cS.lenHiR
  /-- The blend previous-layer log-length drift tolerance fits the carried steer tolerance. -/
  rhoDriftPrev : cB.carried.rhoDriftPrevR ≤ cS.carried.rhoDriftPrevR
  /-- The blend previous-layer gradient-ratio tolerance fits the carried steer tolerance. -/
  aPrev : cB.carried.aPrevTolR ≤ cS.carried.aPrevTolR
  /-- The recovered steer covector-length ratio interval contains its initial value one. -/
  chiRat : cS.chiRatLoR ≤ 1 ∧ 1 ≤ cS.chiRatHiR
  /-- The sharp recovered steer covector-length ratio interval contains its initial value one. -/
  chiSharp : cS.chiSharpLoR ≤ 1 ∧ 1 ≤ cS.chiSharpHiR
  /-- The negative normalized blend vorticity cap lies above the recovered steer lower edge. -/
  w_lo : cS.wLoR ≤ -cB.omPrevR
  /-- The normalized blend vorticity cap lies below the recovered steer upper edge. -/
  w_hi : cB.omPrevR ≤ cS.wHiR
  /-- The negative normalized blend vorticity cap lies above the sharp steer lower edge. -/
  wSharp_lo : cS.wSharpLoR ≤ -cB.omPrevR
  /-- For every i < j-1, the scaled old-layer blend vorticity interval lies inside the steer
  interval. -/
  omOld : ∀ i : Fin (j - 1), cS.carried.omOldLoR * BoxesGeneric.sigAt pd i ≤
    cB.carried.omOldLoR * BoxesGeneric.sigAt pd i ∧
    cB.carried.omOldHiR * BoxesGeneric.sigAt pd i ≤ cS.carried.omOldHiR * BoxesGeneric.sigAt pd i
  /-- The blend tolerance for old gradient ratios fits the carried steer tolerance. -/
  aOld : cB.carried.aOldTolR ≤ cS.carried.aOldTolR
  /-- For every i < j, the scaled old relative-tilt blend interval lies inside the steer
  interval. -/
  vthOld : ∀ i : Fin j, cS.carried.vthOldLoR * BoxesGeneric.tiltScaleAt pd i ≤
    cB.carried.vthOldLoR * BoxesGeneric.tiltScaleAt pd i ∧
    cB.carried.vthOldHiR * BoxesGeneric.tiltScaleAt pd i ≤
      cS.carried.vthOldHiR * BoxesGeneric.tiltScaleAt pd i

/-- With the blend boxes recovered at `t1` and `InitSCompatible`, the pre-steer state at `t1` lies
in the recovered steer bands. -/
theorem initS_lists (cG : BoxesGrowth.GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) {j : ℕ}
    (hc : InitSCompatible cG cB cS pd j)
    (hG : (Boxes.ofList (BoxesGrowth.growthList cG pd j) (BoxesGrowth.growthC cG pd j)).InRecovered
      (BoxesGeneric.blendStart pd j))
    (hB : (BoxesGeneric.blendBoxes cB pd j).InRecovered
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))) :
    (BoxesGeneric.steerBoxes cS pd j).InRecovered
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th
        ((Readout.stageSetup pd j).t1 pd.pr pd.th)) := by
  rw [← BoxesGrowth.growthBoxes_ofStage] at hG
  obtain ⟨-, -, -, g3, -, g5, -, -, -, -, -⟩ := (BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG
  change cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt pd j ≤ _ ∧
      _ ≤ cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt pd j at g3
  have gpos : 0 < ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
      (Fin.last j)‖ :=
    hc.chiLo_pos.trans_le g5.1
  have grho :
      Real.exp (Readings.rho (Readout.stageSetup pd j).P
        (BoxesGeneric.blendStart pd j) (Fin.last j)) =
      ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j) (Fin.last j)‖ := by
    unfold Readings.rho
    exact Real.exp_log gpos
  unfold BoxesGeneric.blendBoxes at hB
  rw [Boxes.ofList_inRecovered] at hB
  obtain ⟨hconf, hbox⟩ := hB
  have bphiPrev := hbox _ (BoxesGeneric.spec_phiPrevB_mem cB pd j)
  have bphiTop := hbox _ (BoxesGeneric.spec_phiTopB_mem cB pd j)
  have bvth := hbox _ (BoxesGeneric.spec_varthetaTopB_mem cB pd j)
  have bom := hbox _ (BoxesGeneric.spec_OmegaPrevB_mem cB pd j)
  have brho := hbox _ (BoxesGeneric.spec_rhoDriftTopB_mem cB pd j)
  have brhoP := hbox _ (BoxesGeneric.spec_rhoDriftPrev_mem_blend cB pd j)
  have baP := hbox _ (BoxesGeneric.spec_AratioPrev_mem_blend cB pd j)
  have bpT := hbox _ (BoxesGeneric.spec_PampTopB_mem cB pd j)
  have bpsi := hbox _ (BoxesGeneric.spec_psiB_mem cB pd j)
  dsimp only [BoxesGeneric.specPhiPrevB, BoxesGeneric.specPhiTopB, BoxesGeneric.specVarthetaTopB,
    BoxesGeneric.specOmegaPrevB, BoxesGeneric.specRhoDriftTopB, BoxesGeneric.specRhoDriftPrev,
    BoxesGeneric.specAratioPrev, BoxesGeneric.specPampTopB, BoxesGeneric.specPsiB,
    BoxesGeneric.psiSpec] at bphiPrev bphiTop bvth bom brho brhoP baP bpT bpsi
  unfold BoxesGeneric.blendC BoxesGeneric.confine at hconf
  rw [Set.mem_ofPred_eq] at hconf
  obtain ⟨hpsi, hlay⟩ := hconf
  have hlenpos : 0 < ‖Readings.zeta (BoxesGeneric.setupAt pd j).P
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
        (Fin.last j)‖ :=
    hc.lenLo_pos.trans_le (hlay (Fin.last j)).2.2.2.2.1
  have hlen_eq : ‖Readings.zeta (BoxesGeneric.setupAt pd j).P
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
        (Fin.last j)‖ =
      Real.exp (Readings.rho (BoxesGeneric.setupAt pd j).P
        ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
          (Fin.last j)) := by
    unfold Readings.rho
    rw [Real.exp_log hlenpos]
  have hchi1 : BoxesGeneric.steerChi1 pd j = ‖Readings.zeta (BoxesGeneric.setupAt pd j).P
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
        (Fin.last j)‖ := rfl
  have hratio : ‖Readings.zeta (BoxesGeneric.setupAt pd j).P
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
        (Fin.last j)‖ /
      BoxesGeneric.steerChi1 pd j = 1 := by grind
  have hσ := hc.sig_pos
  unfold BoxesGeneric.steerBoxes
  rw [Boxes.ofList_inRecovered]
  refine ⟨?_, ?_⟩
  · unfold BoxesGeneric.steerC BoxesGeneric.confine
    rw [Set.mem_ofPred_eq]
    refine ⟨hpsi.trans hc.psiMax, fun i ↦ ?_⟩
    obtain ⟨hdet, hnorm, hth, hom, hlen1, hlen2, h8, hsharp⟩ := hlay i
    exact ⟨hdet, hnorm.trans (hc.frame i), hth.trans (hc.theta i), hom.trans (hc.omega i),
      hc.lenLo.trans hlen1, hlen2.trans hc.lenHi, h8, fun hji ↦ hc.z2.trans (hsharp hji)⟩
  · intro b hb
    unfold BoxesGeneric.steerList BoxesGeneric.carriedSegments at hb
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · dsimp only [BoxesGeneric.specPhiPrevS]
      constructor <;> linarith [bphiPrev.1, bphiPrev.2, hc.phiPrev]
    · dsimp only [BoxesGeneric.specPhiTopS]
      constructor <;> linarith [bphiTop.1, bphiTop.2, hc.phiTop_lo, hc.phiTop_hi]
    · dsimp only [BoxesGeneric.specVarthetaTopS]
      simp only [setupAt_eq, RecoverBPampBoxes.varthetaIdx_eq_relTilt] at bvth ⊢
      constructor <;> linarith [bvth.1, bvth.2, g3.1, g3.2, hc.vthTop_lo, hc.vthTop_hi]
    · dsimp only [BoxesGeneric.specOmegaPrevS]
      constructor <;> linarith [bom.1, bom.2, hc.omPrev_lo, hc.omPrev_hi]
    · dsimp only [BoxesGeneric.specZetaLenTopS]
      rw [hlen_eq]
      simp only [setupAt_eq] at brho ⊢
      have e1 :
          Real.exp (Readings.rho (Readout.stageSetup pd j).P
            (BoxesGeneric.blendStart pd j) (Fin.last j) -
          cB.rhoTopDriftR) = ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd
            j) (Fin.last j)‖ *
            Real.exp (-cB.rhoTopDriftR) := by
        rw [sub_eq_add_neg, Real.exp_add, grho]
      have e2 :
          Real.exp (Readings.rho (Readout.stageSetup pd j).P
            (BoxesGeneric.blendStart pd j) (Fin.last j) +
          cB.rhoTopDriftR) = ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd
            j) (Fin.last j)‖ *
            Real.exp cB.rhoTopDriftR := by
        rw [Real.exp_add, grho]
      constructor
      · have h1 : cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR) ≤
            ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
              (Fin.last j)‖ *
              Real.exp (-cB.rhoTopDriftR) := mul_le_mul_of_nonneg_right g5.1 (Real.exp_pos _).le
        rw [← e1] at h1
        exact (hc.lenTop_lo.trans h1).trans (Real.exp_le_exp.2 (by linarith [brho.1]))
      · have h2 : ‖Readings.zeta (Readout.stageSetup pd j).P (BoxesGeneric.blendStart pd j)
            (Fin.last j)‖ *
            Real.exp cB.rhoTopDriftR ≤ cG.box.chiHiR * Real.exp cB.rhoTopDriftR :=
          mul_le_mul_of_nonneg_right g5.2 (Real.exp_pos _).le
        rw [← e2] at h2
        exact ((Real.exp_le_exp.2 (by linarith [brho.2])).trans h2).trans hc.lenTop_hi
    · dsimp only [BoxesGeneric.specRhoDriftPrev]
      constructor <;> linarith [brhoP.1, brhoP.2, hc.rhoDriftPrev]
    · dsimp only [BoxesGeneric.specAratioPrev]
      constructor <;> linarith [baP.1, baP.2, hc.aPrev]
    · dsimp only [BoxesGeneric.specChiRatio]
      rw [hratio]
      exact hc.chiRat
    · dsimp only [BoxesGeneric.specWnorm]
      constructor
      · refine hc.w_lo.trans ((le_div_iff₀ hσ).2 ?_)
        linarith [bom.1]
      · refine ((div_le_iff₀ hσ).2 ?_).trans hc.w_hi
        linarith [bom.2]
    · dsimp only [BoxesGeneric.specChiRatioSharp]
      rw [hratio]
      exact hc.chiSharp
    · dsimp only [BoxesGeneric.specWnormSharp]
      constructor
      · refine hc.wSharp_lo.trans ((le_div_iff₀ hσ).2 ?_)
        linarith [bom.1]
      · refine ((div_le_iff₀ hσ).2 ?_).trans hc.w_hi
        linarith [bom.2]
    · dsimp only [BoxesGeneric.specPampTop]
      exact ⟨hc.pTop.1.trans bpT.1, bpT.2.trans hc.pTop.2⟩
    · dsimp only [BoxesGeneric.specPsiS, BoxesGeneric.psiSpec]
      exact ⟨hc.psi_lo.trans bpsi.1, bpsi.2.trans hc.psi_hi⟩
    · dsimp only [BoxesGeneric.spec_OmegaOld]
      have h := hbox _ (BoxesGeneric.spec_OmegaOld_mem_blend cB pd j i)
      dsimp only [BoxesGeneric.spec_OmegaOld] at h
      constructor <;> linarith [h.1, h.2, (hc.omOld i).1, (hc.omOld i).2]
    · dsimp only [BoxesGeneric.spec_AratioOld]
      have h := hbox _ (BoxesGeneric.spec_AratioOld_mem_blend cB pd j i)
      dsimp only [BoxesGeneric.spec_AratioOld] at h
      constructor <;> linarith [h.1, h.2, hc.aOld]
    · dsimp only [BoxesGeneric.specVarthetaAll]
      have h := hbox _ (BoxesGeneric.spec_varthetaAll_mem_blend cB pd j i)
      dsimp only [BoxesGeneric.specVarthetaAll] at h
      constructor <;> linarith [h.1, h.2, (hc.vthOld i).1, (hc.vthOld i).2]

/-- `InitBCompatible` from the bundle `InitBSFacts`. -/
theorem InitBCompatible.of_facts {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {cG : BoxesGrowth.GrowthBoxConsts} {cB : BoxesGeneric.BlendBoxConsts}
    {cS : BoxesGeneric.SteerBoxConsts}
    {j : ℕ} (h : GrowthAdequate.InitBSFacts W P N1 k cG cB cS j) :
    InitBCompatible cG cB (Protocol.protocolData W.CS P N1 k) j where
  tin_le_thor := h.b_tin_le_thor
  target_pos := h.b_target_pos
  pTop := h.b_pTop
  rLo := h.b_rLo
  rHi := h.b_rHi
  psi_lo := h.b_psi_lo
  psi_hi := h.b_psi_hi
  psiCap := h.b_psiCap
  frame := h.b_frame
  theta_old := h.b_theta_old
  theta_top := h.b_theta_top
  omega_old := h.b_omega_old
  omega_top := h.b_omega_top
  ustar0_pos := h.b_ustar0_pos
  lenLo := h.b_lenLo
  lenHi := h.b_lenHi
  z2 := h.b_z2
  phiPrev := h.b_phiPrev
  phiTop_lo := h.b_phiTop_lo
  phiTop_hi := h.b_phiTop_hi
  vthTopDrift := h.b_vthTopDrift
  omPrev_lo := h.b_omPrev_lo
  omPrev_hi := h.b_omPrev_hi
  rhoTopDrift := h.b_rhoTopDrift
  rhoDriftPrev_lo := h.b_rhoDriftPrev_lo
  rhoDriftPrev_hi := h.b_rhoDriftPrev_hi
  rhoDriftPrevR_nonneg := h.b_rhoDriftPrevR_nonneg
  aPrev := h.b_aPrev
  omOld_lo := h.b_omOld_lo
  omOld_hi := h.b_omOld_hi
  aOld := h.b_aOld
  vthOld_lo := h.b_vthOld_lo
  vthOld_hi := h.b_vthOld_hi

/-- `InitSCompatible` from the bundle `InitBSFacts`. -/
theorem InitSCompatible.of_facts {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {cG : BoxesGrowth.GrowthBoxConsts} {cB : BoxesGeneric.BlendBoxConsts}
    {cS : BoxesGeneric.SteerBoxConsts}
    {j : ℕ} (h : GrowthAdequate.InitBSFacts W P N1 k cG cB cS j) :
    InitSCompatible cG cB cS (Protocol.protocolData W.CS P N1 k) j where
  ta_le_t1 := h.s_ta_le_t1
  pTop := h.s_pTop
  psi_lo := h.s_psi_lo
  psi_hi := h.s_psi_hi
  psiMax := h.s_psiMax
  frame := h.s_frame
  theta := h.s_theta
  omega := h.s_omega
  lenLo := h.s_lenLo
  lenHi := h.s_lenHi
  z2 := h.s_z2
  lenLo_pos := h.s_lenLo_pos
  sig_pos := h.s_sig_pos
  phiPrev := h.s_phiPrev
  phiTop_lo := h.s_phiTop_lo
  phiTop_hi := h.s_phiTop_hi
  vthTop_lo := h.s_vthTop_lo
  vthTop_hi := h.s_vthTop_hi
  omPrev_lo := h.s_omPrev_lo
  omPrev_hi := h.s_omPrev_hi
  chiLo_pos := h.s_chiLo_pos
  lenTop_lo := h.s_lenTop_lo
  lenTop_hi := h.s_lenTop_hi
  rhoDriftPrev := h.s_rhoDriftPrev
  aPrev := h.s_aPrev
  chiRat := h.s_chiRat
  chiSharp := h.s_chiSharp
  w_lo := h.s_w_lo
  w_hi := h.s_w_hi
  wSharp_lo := h.s_wSharp_lo
  omOld := h.s_omOld
  aOld := h.s_aOld
  vthOld := h.s_vthOld

end InitBlendSteer
end StageAux
end Skeleton
end AffineCore
