/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.HitsSigns

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Proofs.Leaves.LandingNegAtZero
import AffineCore.Framework.ODE.Hitting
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Upper recovery of steer box 11: the amplitude `-Θ` of the top layer over its target

We prove `SteerTopAmplitudeUpperStatement`, the stage-schema leaf for the upper edge of steer box 11
at every generic stage. The box is the amplitude `-Θ` of the top layer over its target, recovered in
`[pTopLoR, pTopHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace SteerTopAmplitudeUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
    AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- A state in the recovered blend boxes has its top amplitude below `pTopHiR` times the target,
  its top slope below `rHiR` times `u*`, and `0 ≤ rHiR`. -/
private theorem blendEnd_upper_bounds (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    {y : StageState (j + 1 + 1)}
    (hB : (Boxes.ofList (blendList cB pd (j + 1)) (blendC cB pd (j + 1))).InRecovered y)
    (hplo : 0 < cB.pTopLoR) (htarget : 0 < (Readout.stageSetup pd (j + 1)).inp.target)
    (hu : 0 < ustarAt pd (j + 1)) (hseed : 0 < seedAmpAt pd (j + 1)) (hslo : 0 < cB.rLoR)
    (hclamp : seedAmpAt pd (j + 1) / 2 ≤ cB.pTopLoR * (Readout.stageSetup pd (j + 1)).inp.target) :
    Readings.Pamp y (Fin.last (j + 1)) ≤ cB.pTopHiR * (Readout.stageSetup pd (j + 1)).inp.target ∧
      Readings.slope y (Fin.last (j + 1)) ≤ cB.rHiR * ustarAt pd (j + 1) ∧ 0 ≤ cB.rHiR := by
  obtain ⟨_, _, hP1lo⟩ := RecoverSPamp.blendEnd_signs cB pd (j + 1) hB hplo htarget hu hseed hslo
  have hrec := ((Boxes.ofList_inRecovered _ _ _).1 hB).2
  have h2 : Readings.Pamp y (Fin.last (j + 1)) / (Readout.stageSetup pd (j + 1)).inp.target ≤
      cB.pTopHiR := (hrec _ (spec_PampTopB_mem cB pd (j + 1))).2
  rw [div_le_iff₀ htarget] at h2
  have hr := hrec _ (spec_slopeRatioB_mem cB pd (j + 1))
  change cB.rLoR ≤ SlopeRatio.slopeRatio (ustarAt pd (j + 1)) (seedAmpAt pd (j + 1))
      (Fin.last (j + 1)) y ∧
    SlopeRatio.slopeRatio (ustarAt pd (j + 1)) (seedAmpAt pd (j + 1)) (Fin.last (j + 1)) y ≤
      cB.rHiR at hr
  have hΘle : y.Theta (Fin.last (j + 1)) ≤ -(seedAmpAt pd (j + 1) / 2) := by
    have hP1lo' : cB.pTopLoR * (Readout.stageSetup pd (j + 1)).inp.target ≤
        -y.Theta (Fin.last (j + 1)) := hP1lo
    exact le_neg.1 (hclamp.trans hP1lo')
  have hsl := hr.2
  rw [SlopeRatio.slopeRatio_eq_div hΘle, div_le_iff₀ hu] at hsl
  exact ⟨h2, hsl, hslo.le.trans (hr.1.trans hr.2)⟩

/-- For a state in the recovered blend boxes whose top covector has length at most `lenHiA`, the
  first component of that covector lies in `[0, lenHiA * (phiTopHiR * s)]`, with `s` the tilt
  scale. -/
private theorem blendEnd_zeta_one_bounds (cB : BlendBoxConsts) (cS : SteerBoxConsts)
    (pd : ProtocolData) (j : ℕ) {y : StageState (j + 1 + 1)}
    (hB : (Boxes.ofList (blendList cB pd (j + 1)) (blendC cB pd (j + 1))).InRecovered y)
    (hs0 : 0 ≤ tiltScaleAt pd (j + 1)) (hphiTopLo : 0 ≤ cB.phiTopLoR)
    (hlen : ‖Readings.zeta (Readout.stageSetup pd (j + 1)).P y (Fin.last (j + 1))‖ ≤ cS.lenHiA) :
    0 ≤ (Readings.zeta (Readout.stageSetup pd (j + 1)).P y (Fin.last (j + 1))) 0 ∧
      (Readings.zeta (Readout.stageSetup pd (j + 1)).P y (Fin.last (j + 1))) 0 ≤
        cS.lenHiA * (cB.phiTopHiR * tiltScaleAt pd (j + 1)) := by
  set Q := (Readout.stageSetup pd (j + 1)).P
  have hphi := ((Boxes.ofList_inRecovered _ _ _).1 hB).2 _ (spec_phiTopB_mem cB pd (j + 1))
  have htilt0 : 0 ≤ tiltIdx Q y (Fin.last (j + 1)) := le_trans (mul_nonneg hphiTopLo hs0) hphi.1
  have htiltHi : tiltIdx Q y (Fin.last (j + 1)) ≤ cB.phiTopHiR * tiltScaleAt pd (j + 1) := hphi.2
  refine ⟨?_, ?_⟩
  · have h := htilt0
    unfold tiltIdx at h
    rw [Real.arcsin_nonneg] at h
    rw [Angles.zeta_one_eq_norm_mul_ehat_one]
    exact mul_nonneg (norm_nonneg _) h
  · have h := Angles.abs_zeta_one_le_norm_mul_abs_tilt Q y (Fin.last (j + 1))
    have habs : |Real.arcsin (Readings.ehat Q y (Fin.last (j + 1)) 0)| ≤
        cB.phiTopHiR * tiltScaleAt pd (j + 1) := by
      have e : Real.arcsin (Readings.ehat Q y (Fin.last (j + 1)) 0) =
          tiltIdx Q y (Fin.last (j + 1)) := rfl
      rw [e, abs_of_nonneg htilt0]; exact htiltHi
    refine (le_abs_self _).trans (h.trans ?_)
    exact mul_le_mul hlen habs (abs_nonneg _) ((norm_nonneg _).trans hlen)

/-- The ceiling `acoefHiSteer` of the top coefficient during the steer is nonnegative as soon as
  one state lies in the assumed steer boxes. -/
private theorem acoefHiSteer_nonneg (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    {y : StageState (j + 1 + 1)} (hAt1 : (steerBoxes cS pd (j + 1)).InAssumed y)
    (hNinp : 0 < (Readout.stageSetup pd (j + 1)).inp.Nlay) (hlenLoA : 0 < cS.lenLoA)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt pd (j + 1))
    (hangHi : cS.vthTopHiA * tiltScaleAt pd (j + 1) ≤ Real.pi / 2) :
    0 ≤ SteerAcoefState.acoefHiSteer cS pd (j + 1) := by
  unfold SteerAcoefState.acoefHiSteer
  refine div_nonneg (add_nonneg (add_nonneg ?_ (abs_nonneg _)) ?_)
      (mul_nonneg hNinp.le hlenLoA.le)
  · have haprev := bound_of_inAssumed_steer hAt1 (spec_AratioPrev_mem_steer cS pd (j + 1))
    have ha'0 : 0 ≤ cS.carried.aPrevTolA := by
      have h1 := haprev.1; have h2 := haprev.2
      change 1 - cS.carried.aPrevTolA ≤ _ at h1
      change _ ≤ 1 + cS.carried.aPrevTolA at h2
      linarith only [h1, h2]
    refine mul_nonneg (mul_nonneg (by linarith only [ha'0]) (sq_nonneg _)) ?_
    have hvth := bound_of_inAssumed_steer hAt1 (spec_varthetaTopS_mem cS pd (j + 1))
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hang0.trans (hvth.1.trans hvth.2))
        (by linarith only [hangHi, Real.pi_pos])
  · unfold SteerAcoefState.oldMassS
    exact Finset.sum_nonneg fun kk _ ↦ by
      split_ifs with hk2
      · have hold := bound_of_inAssumed_steer hAt1
            (spec_AratioOld_mem_steer cS pd (j + 1) ⟨kk.val, by omega⟩)
        have h1 := hold.1; have h2 := hold.2
        change 1 - cS.carried.aOldTolA ≤ _ at h1
        change _ ≤ 1 + cS.carried.aOldTolA at h2
        exact mul_nonneg (by linarith only [h1, h2]) (sq_nonneg _)
      · exact le_rfl

/-- The upper recovery of steer box 11, the top amplitude over its target, at stage `j + 1`, under a
budget that keeps the growth of `-Θ` during the steer below `pTopHiR`. -/
private theorem main (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (haPrevTol : cS.carried.aPrevTolA ≤ 1) (hlenLoA : 0 < cS.lenLoA) (hphiTopLo : 0 ≤ cB.phiTopLoR)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1))
    (hangHi : cS.vthTopHiA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1) ≤ Real.pi / 2)
    (hnum : 0 < (1 - cS.carried.aPrevTolA) * sigAt (protocolData W.CS P N1 k) (j + 1 - 1) ^ 2 *
        Real.sin (cS.vthTopLoA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1)) -
      |(setupAt (protocolData W.CS P N1 k) (j + 1)).P.A0| -
      SteerAcoefState.oldMassS cS (protocolData W.CS P N1 k) (j + 1))
    (hcap : cB.pTopHiR * Real.exp
          (SteerAcoefState.acoefHiSteer cS (protocolData W.CS P N1 k) (j + 1) *
        SteerAcoefState.slopeHiSteer cB cS P (protocolData W.CS P N1 k) (j + 1) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.steerLen /
          (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.Gam)) ≤ cS.pTopHiR) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 11 < (steerList cS pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
          (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
          (Sset.preSteer pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
      (Boxes.ofList (blendList cB pd (j + 1)) (blendC cB pd (j + 1))).InRecovered
          (Sset.preSteer pd.pr pd.th t)) →
    ∀ l ∈ Icc 0 Sset.inp.lamMax,
    ∀ c ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes cS pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c,
        ((steerList cS pd (j + 1)).get ⟨11, hn⟩).f (x t) ≤
          ((steerList cS pd (j + 1)).get ⟨11, hn⟩).hi' := by
  intro pd Sset hn _ _ _ _ _ hB l hl cc hcc x hx hx0 hA t ht
  rw [steerList_get_eleven]
  have hP := hst.hP
  have hpr : Regularity.ProfileFacts pd.pr := Protocol.profileFacts_of_admissible hP
  have hpf : Stage1SteerMass.ProfileFacts pd.pr := Stage1SteerMass.ProfileFacts.of_admissible hP
  have hH2 : ∀ y : ℝ, |pd.pr.eta2 y| ≤ P.H2 := hP.eta2_bound
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 := fun τ ↦ hpf.eta_range τ
  have hz2 : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hΓ : 0 < Sset.inp.Gam := by
    have := hst.sched.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < Sset.inp.Lam := by
    have := hst.sched.Lam_pos
    rwa [ReadoutDict.readout_Lam_succ] at this
  have hbl1 : Sset.inp.blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k (j + 1)
  have hbl : 1 ≤ Sset.inp.blendLen := by rw [hbl1]
  have hNpos : 0 < Sset.P.Nlay (Fin.last (j + 1)) := hst.growthFacts.nlay_pos
  have htarget : 0 < Sset.inp.target := hst.initBS.b_target_pos
  have hu : 0 < ustarAt pd (j + 1) := hst.boxFacts.scales.ustar_pos
  have hseed : 0 < seedAmpAt pd (j + 1) := hst.boxFacts.scales.seedAmp_pos
  have hsig : ∀ kk : Fin (j + 1 + 1), kk.val + 1 ≤ j + 1 → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  have hNP : Sset.P.Nlay (Fin.last (j + 1)) = Sset.inp.Nlay := by
    rw [← (StageAux.Bridge.stage_times_eq pd (j + 1)).2.2.2.2.2.2, show (Fin.last (j + 1)) =
        ⟨j + 1, by omega⟩ from rfl,
      ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (j + 1) (j + 1) (by omega)]
    exact (ReadoutDict.inputs_Nlay W P N1 k (j + 1)).symm
  have hNinp : 0 < Sset.inp.Nlay := by rw [← hNP]; exact hNpos
  have hploS : 0 < cS.pTopLoA := hst.boxFacts.steer.pTopLoA_pos
  have hΘ : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) cc, (x s).Theta (Fin.last (j + 1)) < 0 := by
    intro s hs
    have hb := bound_of_inAssumed_steer (hA s hs) (spec_PampTop_mem cS pd (j + 1))
    have hPq : cS.pTopLoA ≤ Readings.Pamp (x s) (Fin.last (j + 1)) / Sset.inp.target := hb.1
    rw [le_div_iff₀ htarget] at hPq
    exact (Pamp_pos_iff (x s) _).1 (lt_of_lt_of_le (mul_pos hploS htarget) hPq)
  have ht1 : Sset.t1 pd.pr pd.th ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th) := by
    refine ⟨?_, le_rfl⟩
    change Sset.ta pd.pr pd.th ≤ Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam
    have : 0 ≤ Sset.inp.blendLen / Sset.inp.Gam := div_nonneg (by rw [hbl1]; norm_num) hΓ.le
    linarith
  have hBt1 := hB _ ht1
  obtain ⟨hP1', hu1', hrHi0⟩ := blendEnd_upper_bounds cB pd j hBt1
    (lt_trans hst.boxFacts.blend.pTopLoA_pos hst.boxFacts.strictB.pTopLo) htarget hu hseed
    hst.steerPamp.slopeRatio_lo_pos hst.steerData.clamp
  have hP1 : Readings.Pamp (x (Sset.t1 pd.pr pd.th)) (Fin.last (j + 1)) ≤
      cB.pTopHiR * Sset.inp.target := by rw [hx0]; exact hP1'
  have hu1 : Readings.slope (x (Sset.t1 pd.pr pd.th)) (Fin.last (j + 1)) ≤
      cB.rHiR * ustarAt pd (j + 1) := by rw [hx0]; exact hu1'
  have hramp : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc,
      Readings.ramp pd.pr.eta Sset.P s (prevIdx (j + 1)) = 1 := fun _ hs ↦
    RecoverGTop.growth_ramp_prev_one _ hst
      ((ODE.hitTime_mem hst.initBS.b_tin_le_thor).1.trans (ht1.1.trans hs.1.le))
  have hAt1 : (steerBoxes cS pd (j + 1)).InAssumed
      (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) := by
    have := hA (Sset.t1 pd.pr pd.th) ⟨le_rfl, hcc.1⟩; rwa [hx0] at this
  have hlen1 := bound_of_inAssumed_steer hAt1 (spec_zetaLenTopS_mem cS pd (j + 1))
  have hchi1 : |Sset.chi1 pd.pr pd.th| ≤ cS.lenHiA := by
    change |‖Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
        (Fin.last (j + 1))‖| ≤ cS.lenHiA
    rw [abs_of_nonneg (norm_nonneg _)]; exact hlen1.2
  have hlenHiA0 : 0 ≤ cS.lenHiA := (norm_nonneg _).trans hlen1.2
  obtain ⟨hz1nn, hz1hi⟩ := blendEnd_zeta_one_bounds cB cS pd j hBt1
    (hst.boxFacts.scales.tilt (j + 1) le_rfl).le hphiTopLo hlen1.2
  change 0 ≤ Sset.z1 pd.pr pd.th at hz1nn
  change Sset.z1 pd.pr pd.th ≤ cS.lenHiA * (cB.phiTopHiR * tiltScaleAt pd (j + 1)) at hz1hi
  have hH2nn : 0 ≤ P.H2 := le_trans (abs_nonneg _) (hH2 0)
  set B₁ := Sset.inp.Nlay * (cS.lenHiA * (cB.phiTopHiR * tiltScaleAt pd (j + 1))) with hB₁
  set B₂ := Sset.inp.Nlay * (Sset.inp.lamMax * cS.lenHiA * P.H2) with hB₂
  have hB₁0 : 0 ≤ B₁ := mul_nonneg hNinp.le (hz1nn.trans hz1hi)
  have hB₂0 : 0 ≤ B₂ :=
    mul_nonneg hNinp.le (mul_nonneg (mul_nonneg (hl.1.trans hl.2) hlenHiA0) hH2nn)
  have hb₁ : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc, s ≤ Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam →
      Readings.bcoef Sset.P (x s) (Fin.last (j + 1)) ≤ B₁ := by
    intro s hs hfirst
    rw [RecoverSPamp.bcoef_top_eq hpr hpf hΓ hΛ.le hbl hz2 hx hx0 s (Ioo_subset_Icc_self hs), hNP,
      Stage1SteerMass.Zsteer_eq_first hpf (c := Sset.clock) hΓ hΛ
        (Sset.frozenAt pd.pr pd.th l) hfirst]
    obtain ⟨hη0, _⟩ := hη (Sset.clock.Gam * (s - (Sset.frozenAt pd.pr pd.th l).t1))
    have hfac : (Sset.frozenAt pd.pr pd.th l).z1 *
        (1 - pd.pr.eta (Sset.clock.Gam * (s - (Sset.frozenAt pd.pr pd.th l).t1))) ≤
        cS.lenHiA * (cB.phiTopHiR * tiltScaleAt pd (j + 1)) := by
      have : (1 - pd.pr.eta (Sset.clock.Gam * (s - (Sset.frozenAt pd.pr pd.th l).t1))) ≤ 1 := by
        linarith only [hη0]
      exact (mul_le_of_le_one_right hz1nn this).trans hz1hi
    rw [hB₁]; exact mul_le_mul_of_nonneg_left hfac hNinp.le
  have hb₂ : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc, Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam ≤ s →
      Readings.bcoef Sset.P (x s) (Fin.last (j + 1)) ≤ B₂ := by
    intro s hs hdip
    rw [RecoverSPamp.bcoef_top_eq hpr hpf hΓ hΛ.le hbl hz2 hx hx0 s (Ioo_subset_Icc_self hs), hNP,
      Stage1SteerMass.Zsteer_eq_dip hpf (c := Sset.clock) hΓ (Sset.frozenAt pd.pr pd.th l) hdip]
    have hη2 := hH2 (Sset.clock.Lam * (Sset.clock.Gam * (s - (Sset.frozenAt pd.pr pd.th l).t1) - 1))
    have hlabs : |l| ≤ Sset.inp.lamMax := by rw [abs_of_nonneg hl.1]; exact hl.2
    have h2 : -((Sset.frozenAt pd.pr pd.th l).lam * (Sset.frozenAt pd.pr pd.th l).chi1 *
        pd.pr.eta2 (Sset.clock.Lam *
          (Sset.clock.Gam * (s - (Sset.frozenAt pd.pr pd.th l).t1) - 1))) ≤
        |l| * |Sset.chi1 pd.pr pd.th| * P.H2 := by
      refine le_trans (neg_le_abs _) ?_
      change |l * Sset.chi1 pd.pr pd.th * _| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hη2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 : |l| * |Sset.chi1 pd.pr pd.th| * P.H2 ≤ Sset.inp.lamMax * cS.lenHiA * P.H2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hlabs hchi1 (abs_nonneg _) (hl.1.trans hl.2)) hH2nn
    rw [hB₂]; exact mul_le_mul_of_nonneg_left (h2.trans h3) hNinp.le
  set aHi := SteerAcoefState.acoefHiSteer cS pd (j + 1) with haHi
  have hac : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc, 0 <
      Readings.acoef pd.pr.eta Sset.P s (x s) (Fin.last (j + 1)) :=
    fun s hs ↦ Leaves.LandingNegAtZeroStatement.acoef_pos cS pd (j + 1)
      (by omega) s (x s) hz2
      (hx.mem s (Ioo_subset_Icc_self hs)) hη (hramp s hs) hNinp hNP haPrevTol hlenLoA
        hang0 hangHi hsig
      (by simpa using hnum) (hA s (Ioo_subset_Icc_self hs))
  have hale : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc,
      Readings.acoef pd.pr.eta Sset.P s (x s) (Fin.last (j + 1)) ≤ aHi :=
    fun s hs ↦ SteerAcoefState.acoef_top_le_steer cS pd (j + 1) (by omega) s (x s) hz2
      (hx.mem s (Ioo_subset_Icc_self hs)) hη hNinp hlenLoA hang0 hangHi hsig
        (hA s (Ioo_subset_Icc_self hs))
  have hΘne : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) cc, (x s).Theta (Fin.last (j + 1)) ≠ 0 :=
    fun s hs ↦ (hΘ s hs).ne
  have htd : Sset.t1 pd.pr pd.th ≤ Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam :=
    le_add_of_nonneg_right (one_div_pos.2 hΓ).le
  have hslope := SteerAcoefState.slope_le_two_phase hx (Fin.last (j + 1)) hΘne
      (fun s hs ↦ (hac s hs).le) htd hB₁0 hB₂0 hb₁ hb₂
  have hsl : Sset.inp.steerLen = 1 + 1 / Sset.inp.Lam :=
    ReadoutDict.inputs_steerLen W P N1 k (j + 1)
  have hdiplen : max 0 (cc - (Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam)) ≤
      1 / (Sset.inp.Lam * Sset.inp.Gam) := by
    refine max_le (one_div_pos.2 (mul_pos hΛ hΓ)).le ?_
    have htb : Sset.tb pd.pr pd.th = Sset.t1 pd.pr pd.th + Sset.inp.steerLen / Sset.inp.Gam := rfl
    have e : Sset.inp.steerLen / Sset.inp.Gam =
        1 / Sset.inp.Gam + 1 / (Sset.inp.Lam * Sset.inp.Gam) := by
      rw [hsl]; field_simp
    linarith only [hcc.2, htb, e]
  set U := SteerAcoefState.slopeHiSteer cB cS P pd (j + 1) with hUdef
  have hUeq : U = cB.rHiR * ustarAt pd (j + 1) + B₁ * (1 / Sset.inp.Gam) +
      B₂ * (1 / (Sset.inp.Lam * Sset.inp.Gam)) := by
    rw [hUdef, hB₁, hB₂]; rfl
  have huU : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) cc, Readings.slope (x s) (Fin.last (j + 1)) ≤ U := by
    intro s hs
    have h1 := hslope s hs
    have e1 : Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam - Sset.t1 pd.pr pd.th =
        1 / Sset.inp.Gam := by ring
    rw [e1] at h1
    have h2 : B₂ * max 0 (cc - (Sset.t1 pd.pr pd.th + 1 / Sset.inp.Gam)) ≤
        B₂ * (1 / (Sset.inp.Lam * Sset.inp.Gam)) :=
      mul_le_mul_of_nonneg_left hdiplen hB₂0
    rw [hUeq]
    linarith only [h1, h2, hu1]
  have hU0 : 0 ≤ U := by
    rw [hUeq]
    exact add_nonneg (add_nonneg (mul_nonneg hrHi0 hu.le) (mul_nonneg hB₁0 (one_div_pos.2 hΓ).le))
      (mul_nonneg hB₂0 (one_div_pos.2 (mul_pos hΛ hΓ)).le)
  have haHi0 : 0 ≤ aHi := acoefHiSteer_nonneg cS pd j hAt1 hNinp hlenLoA hang0 hangHi
  have hhi : 0 ≤ aHi * U := mul_nonneg haHi0 hU0
  have hrate : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc,
      Readings.acoef pd.pr.eta Sset.P s (x s) (Fin.last (j + 1)) * Readings.slope (x s)
        (Fin.last (j + 1)) ≤ aHi * U := fun s hs ↦ by
    nlinarith [hac s hs, hale s hs, huU s (Ioo_subset_Icc_self hs), haHi0, hU0]
  exact RecoverSPamp.PampTop_upper cS pd (j + 1) hcc hx hΘ htarget hP1 hhi hrate hcap t ht

end SteerTopAmplitudeUpperStatement

open Leaves.SteerTopAmplitudeUpperStatement AffineCore.Skeleton.StageAux in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the amplitude `-Θ` of the top layer over its target stays at or below the upper edge
of its recovered band `[pTopLoR, pTopHiR]`. -/
theorem SteerTopAmplitudeUpperStatement.proof : SteerTopAmplitudeUpperStatement := by
  intro d hst
  have hsp := hst.steerPamp
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst
      hsp.s11_aPrevTolA_le_one
    hsp.s11_lenLoA_pos hsp.s11_phiTopLoR_nonneg hsp.s11_vthTopLo_nonneg hsp.s11_vthTopHi_le
      hsp.s11_floor_num_pos
    hsp.s11_pTop_upper

end AffineCore.Leaves

end
