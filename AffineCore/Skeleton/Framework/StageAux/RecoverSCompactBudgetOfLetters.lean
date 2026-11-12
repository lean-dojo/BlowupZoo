/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverPsi
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToE
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperFromRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGUpperFromRec.GrowthList
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The compact budget of the steer from the letters

We build the `SteerCompactBudget` of a later stage in standing (`steerCompactBudgetOfStanding`). The
caps of the compact set `ConfineConsts.ofLetters` dominate the steer box bands given by the letters:
the older and previous vorticity bands, the amplitude band of the newest layer, the angle window and
the amplitude tolerances. Two further groups, `ScaleItems` and `LetterGaps`, collect the
scale-dependent inequalities that the budget needs.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverSCompactBudgetOfLetters

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Leaves AffineCore.LemmaS
open AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.RecoverSCompactGlue

/-- For valid windows, the older vorticity bound of the steer is at most the vorticity cap
`omegaK`. -/
private theorem omOld_cap_ofLetters {W : LemmaSWindows} (hW : W.Valid)
    (L : StageLetters) (ε εs : ℝ) :
    OldStrainSteer.omOldMax (CarriedConsts.ofLettersSteer W L ε εs) ≤
      (ConfineConsts.ofLetters W).omegaK := by
  have hcW : 0 < W.cW := hW.cW_pos
  have hcW3 : W.cW < 1 / 3 := hW.cW_lt
  have hCW : 1 < W.CW := by have := hW.CW_gt; have := hW.vbar_gt; linarith
  change max |W.cW / 2| |2 * W.CW| ≤ 2 * max W.CW W.CWall
  have h1 : |W.cW / 2| ≤ 2 * max W.CW W.CWall := by grind
  have h2 : |2 * W.CW| ≤ 2 * max W.CW W.CWall := by grind
  exact max_le h1 h2

/-- For an admissible compatible design and `0 < ε ≤ 1/4`, the vorticity band of the layer below the
newest is within the cap `omegaK`. -/
private theorem omPrev_cap_ofLetters {W : LemmaSWindows} {P : DesignParams} (hP : P.Admissible)
    (hPW : P.Compatible W) (L : StageLetters) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (εs : ℝ) :
    max |(SteerBoxConsts.ofLetters W L P ε εs).omPrevLoA|
        |(SteerBoxConsts.ofLetters W L P ε εs).omPrevHiA| ≤ (ConfineConsts.ofLetters W).omegaK := by
  have hCWall : 1 < W.CWall := by have := hPW.CWall_gt; have := hP.cLam_pos; linarith
  change max |-(2 * ε)| |2 * W.CWall| ≤ 2 * max W.CW W.CWall
  have hm := le_max_right W.CW W.CWall
  refine max_le ?_ ?_
  · rw [abs_neg, abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by positivity)]; linarith

/-- The upper amplitude band of the newest layer is at most the cap `thetaTopK`. -/
private theorem thetaTop_cap_ofLetters (W : LemmaSWindows) (L : StageLetters)
    (P : DesignParams) (ε εs : ℝ) :
    (SteerBoxConsts.ofLetters W L P ε εs).pTopHiA ≤ (ConfineConsts.ofLetters W).thetaTopK := by
  change Real.exp (W.GallHi + steerPTopExp W) + 1 ≤ Real.exp (W.GallHi + steerPTopExp W) + 2
  linarith

/-- For valid letters and small `εs`, the angle tolerance lies in `[0, 1]`. -/
private theorem psiTol_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hL : L.Valid) (hεs : 0 < εs) (hsm : SmallEnough W L P ε εs) :
    0 ≤ (SteerBoxConsts.ofLetters W L P ε εs).psiTolA ∧
      (SteerBoxConsts.ofLetters W L P ε εs).psiTolA ≤ 1 := by
  change 0 ≤ 2 * psiTolBase L εs ∧ 2 * psiTolBase L εs ≤ 1
  have h := hsm.psi_window3.2
  have h1 := hL.kPsi_pos
  have h2 := hL.kPsiG_pos
  have h0 : 0 ≤ psiTolBase L εs := by unfold psiTolBase; positivity
  refine ⟨by positivity, ?_⟩
  unfold psiTolBase
  linarith

/-- For a compatible design and small `εs`, `(1 + psiTolA) s* ≤ psiMax`. -/
private theorem psi_cap_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hPW : P.Compatible W) (hsm : SmallEnough W L P ε εs) :
    (1 + (SteerBoxConsts.ofLetters W L P ε εs).psiTolA) * P.sStar ≤
      (ConfineConsts.ofLetters W).psiMax := by
  change (1 + 2 * psiTolBase L εs) * P.sStar ≤ 1
  have h1 := hsm.psi_window3.1
  have h2 := Stage1UpToE.psiPlus_lt_half hPW
  have e : (1 + 2 * psiTolBase L εs) * P.sStar =
      (1 + 2 * ((L.kPsi + L.kPsiG * εs) * εs)) * P.sStar := by
    rfl
  linarith

/-- Under the ladder `kClock + 4 kRhoIncr + 4 kARate CT ≤ kEpsA`, the amplitude tolerances of the
steer are below `1`. -/
theorem aTol_lt_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs)
    (hsm : SmallEnough W L P ε εs)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    (SteerBoxConsts.ofLetters W L P ε εs).carried.aPrevTolA < 1 ∧
      (SteerBoxConsts.ofLetters W L P ε εs).carried.aOldTolA < 1 := by
  have hq : 4 * L.kEpsA * εs ≤ 1 := hsm.epsA_quarter
  constructor
  · change 2 * steerAPrevTol W L εs < 1
    have h := steerAPrevTol_le_of_ladder (P := P) (ε := ε) hW hL hεs hsm hLad
    linarith
  · change 2 * ε < 1
    linarith

/-- For valid windows and small `εs`, both lower length constants are positive. -/
private theorem lenLo_pos_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hsm : SmallEnough W L P ε εs) :
    0 < (ConfineConsts.ofLetters W).lenLo ∧ 0 < (HypConsts.ofLetters W L P εs).lenLo := by
  refine ⟨by change (0 : ℝ) < confLenLo W; unfold confLenLo; norm_num, ?_⟩
  change 0 < 1 - L.kZetaLen * εs
  have h := hsm.zetaLen_window.1
  have := hW.zetaLo_pos
  linarith

/-- The scale-dependent caps of the steer compact budget: the amplitude caps of the layer below the
newest and of the older layers fit below `thetaMax`. -/
structure ScaleItems (d : LeafData) : Prop where
  /-- The previous layer amplitude bound, including its exponential log-length loss, fits
  thetaMax. -/
  thetaPrev : (1 + d.cS.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 /
      ((Readout.stageSetup d.pd d.j).P.Nlay (prevIdx d.j) * (d.C.lenLo *
        Real.exp (-d.cS.carried.rhoDriftPrevA))) ≤ d.cS.conf.thetaMax
  /-- For every older layer i+1 < j, the gradient-to-temperature bound divided by its frequency
  and minimum covector length fits thetaMax. -/
  thetaOld : ∀ i : Fin (d.j + 1), i.val + 1 < d.j →
      (1 + d.cS.carried.aOldTolA) * sigAt d.pd i ^ 2 /
        ((Readout.stageSetup d.pd d.j).P.Nlay i * d.cS.conf.lenLo) ≤ d.cS.conf.thetaMax

/-- The remaining gaps between the steer bands and the compact caps: the vertical components and the
covector length bands of the two newest layers, and the vorticity of the newest layer through the
slope bound `S`. -/
structure LetterGaps (d : LeafData) (S : ℝ) : Prop where
  /-- The top covector minimum length times the cosine of its maximum angle stays above z2Lo. -/
  z2Top : d.cS.conf.z2Lo ≤ d.cS.lenLoA *
      Real.cos (d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j)
  /-- The slope cap S times the top amplitude cap fits the compact vorticity cap
  omTopK*Nlay*target/σ_{j-1}. -/
  omTop : S * (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target) ≤
      d.cS.conf.omTopK * (Readout.stageSetup d.pd d.j).inp.Nlay *
        (Readout.stageSetup d.pd d.j).inp.target / sigAt d.pd (d.j - 1)
  /-- The compact minimum covector length is below the assumed top-layer lower length edge. -/
  lenTop_lo : d.cS.conf.lenLo ≤ d.cS.lenLoA
  /-- The assumed top-layer upper length edge fits the compact maximum length. -/
  lenTop_hi : d.cS.lenHiA ≤ d.cS.conf.lenHi
  /-- The previous layer minimum length after exponential drift stays above the compact minimum. -/
  lenPrev_lo : d.cS.conf.lenLo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA)
  /-- The previous layer maximum length after exponential drift stays below the compact maximum. -/
  lenPrev_hi : d.C.lenHi * Real.exp d.cS.carried.rhoDriftPrevA ≤ d.cS.conf.lenHi
  /-- The previous layer minimum length after drift times its worst-angle cosine stays above
  z2Lo. -/
  z2Prev : d.cS.conf.z2Lo ≤ d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA) *
      Real.cos (d.cS.phiPrevA * varpiAt d.pd d.j)

/-- In standing, `2 Cvth tiltScale ≤ εs s*`, `(Cphi + 2 Cvth) varpi ≤ εs s*` and `varpi ≥ 0`. -/
theorem tilt_scales_small (d : LeafData) (hst : GenStanding d) :
    2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ d.epsS * d.P.sStar ∧
      (d.W.Cphi + 2 * d.W.Cvth) * varpiAt d.pd d.j ≤ d.epsS * d.P.sStar ∧ 0 ≤ varpiAt d.pd d.j := by
  have s3 := RecoverPsiGlue.sched_S3_rec d hst
  have hj2 : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have h := (s3.1 (d.j + 1) hj2 le_rfl).2.2.2.2.2.1
  rw [show tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) = tiltScaleAt d.pd d.j from
    Leaves.LemSGenRecoverSUpperFromRec.stC_sTilt_eq d d.j] at h
  refine ⟨h, RecoverPsiGlue.cone_varpi d hst, ?_⟩
  change 0 ≤ varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
  rw [RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hst.one_le]
  exact mul_nonneg hst.sched.logGain_pos.le (hst.boxFacts.scales.tilt d.j le_rfl).le

/-- In standing, the tilt bounds of the newest layer and of the layer below are at most `π`. -/
private theorem angles_le_pi (d : LeafData) (hst : GenStanding d) :
    d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j ≤ Real.pi ∧
      d.cS.phiPrevA * varpiAt d.pd d.j ≤ Real.pi := by
  obtain ⟨hs, hϖ, hϖ0⟩ := tilt_scales_small d hst
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hs0 : 0 < d.P.sStar := hst.hP.sStar_pos
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hπ := Real.pi_gt_three
  have hprod : d.epsS * d.P.sStar ≤ 1 / 16 := by nlinarith
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j ≤ 2 * (d.epsS * d.P.sStar) := by nlinarith
  rw [hst.hcSeq]
  constructor
  · change 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j +
        2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ Real.pi
    linarith
  · change 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j ≤ Real.pi
    linarith

/-- The steer compact budget in standing, from a slope bound `S ≥ 0`, the scale items and the letter
gaps. -/
@[expose] def steerCompactBudgetOfStanding (d : LeafData) (hst : GenStanding d) (S : ℝ) (hS : 0 ≤ S)
    (sc : ScaleItems d) (gaps : LetterGaps d S) :
    SteerCompactBudget d := by
  have hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA := by
    have h := hst.hDom.kEpsA_dom2; linarith
  have hS_eq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS := hst.hcSeq
  have hC_eq : d.C = HypConsts.ofLetters d.W d.L d.P d.epsS := hst.hCdef
  have hW := hst.hW
  have hL := hst.hL
  have hP := hst.hP
  have hPW := hst.hPW
  have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεs := hst.hεs
  have hsm := hst.hsmall
  have hsStar : sStarAt d.pd = d.P.sStar :=
    (by exact RecoverPsi.sStarAt_eq d.W d.P d.N1 d.k)
  -- Parentheses keep these Prop proofs from being lifted into the data-valued tactic block.
  have hψ :
      0 ≤ (SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS).psiTolA ∧
        (SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS).psiTolA ≤ 1 :=
    (by
      exact psiTol_ofLetters (W := d.W) (P := d.P) (ε := d.eps) hL hεs hsm)
  have ha := aTol_lt_ofLetters (P := d.P) hW hL hε4 hεs hsm hLad
  have hl :
      0 < (ConfineConsts.ofLetters d.W).lenLo ∧
        0 < (HypConsts.ofLetters d.W d.L d.P d.epsS).lenLo :=
    (by
      exact lenLo_pos_ofLetters (L := d.L) (P := d.P) (ε := d.eps) (εs := d.epsS) hW hsm)
  exact
    { S := S
      S_nonneg := hS
      target_pos := hst.initBS.b_target_pos
      sStar_nonneg := by rw [hsStar]; exact hP.sStar_pos.le
      sig_pos := fun i hi ↦ hst.boxFacts.scales.sig i hi
      Nlay_pos := by exact Leaves.LemSGenRecoverGUpperFromRec.v9t_nlay_pos d hst
      psiTol_nonneg := by rw [hS_eq]; exact hψ.1
      psiTol_le := by rw [hS_eq]; exact hψ.2
      psi_cap := by rw [hsStar, hS_eq]; exact psi_cap_ofLetters hPW hsm
      pTopLoA_pos := by rw [hS_eq]; change (0 : ℝ) < 1 / 4; norm_num
      aPrevTolA_lt := by rw [hS_eq]; exact ha.1
      aOldTolA_lt := by rw [hS_eq]; exact ha.2
      omOld_cap := by rw [hS_eq]; exact omOld_cap_ofLetters hW d.L d.eps d.epsS
      omPrev_cap := by rw [hS_eq]; exact omPrev_cap_ofLetters hP hPW d.L hε hε4 d.epsS
      omTop_cap := gaps.omTop
      thetaTop_cap := by rw [hS_eq]; exact thetaTop_cap_ofLetters d.W d.L d.P d.eps d.epsS
      thetaPrev_cap := sc.thetaPrev
      thetaOld_cap := sc.thetaOld
      lenTop_lo := gaps.lenTop_lo
      lenTop_hi := gaps.lenTop_hi
      lenPrev_lo := gaps.lenPrev_lo
      lenPrev_hi := gaps.lenPrev_hi
      conf_lenLo_pos := by rw [hS_eq]; exact hl.1
      eighth_le_z2Lo := by rw [hS_eq]; change (1 / 8 : ℝ) ≤ 1 / 4; norm_num
      C_lenLo_pos := by rw [hC_eq]; exact hl.2
      phiTop_le_pi := by exact (angles_le_pi d hst).1
      phiPrev_le_pi := by exact (angles_le_pi d hst).2
      z2Top_cap := gaps.z2Top
      z2Prev_cap := gaps.z2Prev }

end AffineCore.Skeleton.StageAux.RecoverSCompactBudgetOfLetters
