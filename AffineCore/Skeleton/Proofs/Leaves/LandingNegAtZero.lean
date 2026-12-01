/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.BoxesGenericWF
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Framework.ODE.Hitting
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The landing function at zero kick

We prove `LandingNegAtZeroStatement`, the stage-schema leaf saying that at every generic stage the
landing function is negative at `λ = 0`: without a kick the vorticity of the new layer is still
negative at `t_b`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace LandingNegAtZeroStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
    AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- In the assumed steer bands, with the gradient margin positive, the growth coefficient `a` of the
top layer is positive. -/
theorem acoef_pos (cS : SteerBoxConsts) (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : cS.carried.aPrevTolA ≤ 1) (hlenLo : 0 < cS.lenLoA)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt pd j)
    (hangHi : cS.vthTopHiA * tiltScaleAt pd j ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hnum : 0 < (1 - cS.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin (cS.vthTopLoA * tiltScaleAt pd j) -
      |(setupAt pd j).P.A0| - SteerAcoefState.oldMassS cS pd j)
    (hA : (steerBoxes cS pd j).InAssumed x) :
    0 < Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) := by
  have hlenB := bound_of_inAssumed_steer hA (spec_zetaLenTopS_mem cS pd j)
  have hlenHi : 0 < cS.lenHiA := lt_of_lt_of_le (hlenLo.trans_le hlenB.1) hlenB.2
  have hfl := SteerAcoefState.acoef_top_ge_steer cS pd j hj t x hz2th hU hη hw hN hNP
      haPrev hang0 hangHi
    hsig hnum.le hA
  refine lt_of_lt_of_le ?_ hfl
  unfold SteerAcoefState.acoefLoSteer
  exact div_pos hnum (mul_pos hN hlenHi)

/-- For well-formed boxes a state in the recovered bands lies in the assumed bands. -/
theorem inAssumed_of_inRecovered {m : ℕ} {B : Boxes m}
    {U : Set (StageState (m + 1))} (hwf : B.WellFormed U) {y : StageState (m + 1)}
    (h : B.InRecovered y) : B.InAssumed y :=
  fun i ↦ ⟨(hwf.lo_strict i).le.trans (h.2 i).1, (h.2 i).2.trans (hwf.hi_strict i).le⟩

/-- With no kick and a nonnegative starting component, the steer prescription `Zsteer` is
nonnegative. -/
private theorem Zsteer_nonneg {pr : SteerProfiles}
    (hη : ∀ τ : ℝ, 0 ≤ pr.eta τ ∧ pr.eta τ ≤ 1) (c : StageClock) {F : StageFrozen}
    (hlam : F.lam = 0) (hz1 : 0 ≤ F.z1) (t : ℝ) : 0 ≤ StageField.Zsteer pr c F t := by
  unfold StageField.Zsteer
  rw [hlam, zero_mul, zero_mul, sub_zero]
  exact mul_nonneg hz1 (by linarith [(hη (c.Gam * (t - F.t1))).2])

/-- The sign at zero kick at stage `j + 1`, under the positivity of the gradient margin in the
steer. -/
theorem main (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hwfS : (steerBoxes cS (protocolData W.CS P N1 k) (j + 1)).WellFormed
      ((Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).U (protocolData W.CS P N1 k).th))
    (haPrevTol : cS.carried.aPrevTolA ≤ 1) (hlenLoA : 0 < cS.lenLoA) (hphiTopLo : 0 ≤ cB.phiTopLoR)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1))
    (hangHi : cS.vthTopHiA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1) ≤ Real.pi / 2)
    (hnum : 0 < (1 - cS.carried.aPrevTolA) * sigAt (protocolData W.CS P N1 k) (j + 1 - 1) ^ 2 *
        Real.sin (cS.vthTopLoA * tiltScaleAt (protocolData W.CS P N1 k) (j + 1)) -
      |(setupAt (protocolData W.CS P N1 k) (j + 1)).P.A0| -
      SteerAcoefState.oldMassS cS (protocolData W.CS P N1 k) (j + 1)) :
    let pd := protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    (∀ t ∈ Icc Sset.tin (Sset.ta pd.pr pd.th), (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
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
    (∀ l ∈ Icc 0 Sset.inp.lamMax,
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) Sset.tin (Sset.tb pd.pr pd.th)
          (Sset.family pd.pr pd.th l) ∧
      EqOn (Sset.family pd.pr pd.th l) (Sset.preSteer pd.pr pd.th)
          (Icc Sset.tin (Sset.t1 pd.pr pd.th)) ∧
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
        (Boxes.ofList (steerList cS pd (j + 1)) (steerC cS pd (j + 1))).InRecovered
          (Sset.family pd.pr pd.th l t)) →
    Sset.landing pd.pr pd.th 0 < 0 := by
  intro pd Sset _ _ _ _ _ hB hfam
  have hP := hst.hP
  have hpr : Regularity.ProfileFacts pd.pr := Protocol.profileFacts_of_admissible hP
  have hpf : Stage1SteerMass.ProfileFacts pd.pr := Stage1SteerMass.ProfileFacts.of_admissible hP
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 := fun τ ↦ hpf.eta_range τ
  have hz2 : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  have hΓ : 0 < Sset.inp.Gam := by
    have := hst.sched.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < Sset.inp.Lam := by
    have := hst.sched.Lam_pos
    rwa [ReadoutDict.readout_Lam_succ] at this
  have hbl : 1 ≤ Sset.inp.blendLen := by rfl
  have hsl : Sset.inp.steerLen = 1 + 1 / Sset.inp.Lam :=
    ReadoutDict.inputs_steerLen W P N1 k (j + 1)
  have hNpos : 0 < Sset.P.Nlay (Fin.last (j + 1)) := hst.growthFacts.nlay_pos
  have hplo : 0 < cB.pTopLoR := lt_trans hst.boxFacts.blend.pTopLoA_pos hst.boxFacts.strictB.pTopLo
  have htarget : 0 < Sset.inp.target := hst.initBS.b_target_pos
  have hu : 0 < ustarAt pd (j + 1) := hst.boxFacts.scales.ustar_pos
  have hseed : 0 < seedAmpAt pd (j + 1) := hst.boxFacts.scales.seedAmp_pos
  have hslo : 0 < cB.rLoR := hst.steerPamp.slopeRatio_lo_pos
  have hsig : ∀ kk : Fin (j + 1 + 1), kk.val + 1 ≤ j + 1 → 0 < sigAt pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  have hNP : Sset.P.Nlay (Fin.last (j + 1)) = Sset.inp.Nlay := by
    rw [← (StageAux.Bridge.stage_times_eq pd (j + 1)).2.2.2.2.2.2, show (Fin.last (j + 1)) =
        ⟨j + 1, by omega⟩ from rfl,
      ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (j + 1) (j + 1) (by omega)]
    exact (ReadoutDict.inputs_Nlay W P N1 k (j + 1)).symm
  have hNinp : 0 < Sset.inp.Nlay := by rw [← hNP]; exact hNpos
  have hta : Sset.tin ≤ Sset.ta pd.pr pd.th := (ODE.hitTime_mem hst.initBS.b_tin_le_thor).1
  have ht1 : Sset.t1 pd.pr pd.th ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th) := by
    refine ⟨?_, le_rfl⟩
    change Sset.ta pd.pr pd.th ≤ Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam
    have : 0 ≤ Sset.inp.blendLen / Sset.inp.Gam := div_nonneg (by linarith) hΓ.le
    linarith
  have htin1 : Sset.tin ≤ Sset.t1 pd.pr pd.th := hta.trans ht1.1
  have h1b : Sset.t1 pd.pr pd.th ≤ Sset.tb pd.pr pd.th := by
    change Sset.t1 pd.pr pd.th ≤ Sset.t1 pd.pr pd.th + Sset.inp.steerLen / Sset.inp.Gam
    have : 0 ≤ Sset.inp.steerLen / Sset.inp.Gam := by
      rw [hsl]; exact div_nonneg (by positivity) hΓ.le
    linarith
  have hlam0 : (0 : ℝ) ∈ Icc 0 Sset.inp.lamMax := by
    refine ⟨le_rfl, ?_⟩
    change 0 ≤ (Readout.inputs pd (j + 1)).lamMax
    have := hst.sched.lamMax_pos
    dsimp only [LeafData.S] at this
    rw [ReadoutDict.readout_lamMax_succ] at this
    exact this.le
  have hBt1 := hB _ ht1
  have hs0 : 0 ≤ tiltScaleAt pd (j + 1) := (hst.boxFacts.scales.tilt (j + 1) le_rfl).le
  have hz1 : 0 ≤ Sset.z1 pd.pr pd.th := by
    have hphi := ((Boxes.ofList_inRecovered _ _ _).1 hBt1).2 _ (spec_phiTopB_mem cB pd (j + 1))
    have hlo : cB.phiTopLoR * tiltScaleAt pd (j + 1) ≤
        tiltIdx Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
          (Fin.last (j + 1)) := hphi.1
    have htilt : 0 ≤ tiltIdx Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
        (Fin.last (j + 1)) :=
      le_trans (mul_nonneg hphiTopLo hs0) hlo
    unfold tiltIdx at htilt
    rw [Real.arcsin_nonneg] at htilt
    change 0 ≤
        (Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
          (Fin.last (j + 1))) 0
    rw [Angles.zeta_one_eq_norm_mul_ehat_one]
    exact mul_nonneg (norm_nonneg _) htilt
  obtain ⟨hsol, heqOn, hSrec⟩ := hfam 0 hlam0
  have hx : ODE.SolvesOn (Sset.fieldAt pd.pr pd.th 0) (Sset.U pd.th) (Sset.t1 pd.pr pd.th)
      (Sset.tb pd.pr pd.th) (Sset.family pd.pr pd.th 0) := hsol.mono htin1 le_rfl
  have hx0 : Sset.family pd.pr pd.th 0 (Sset.t1 pd.pr pd.th) =
      Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) :=
    heqOn ⟨htin1, le_rfl⟩
  have hA : ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      (steerBoxes cS pd (j + 1)).InAssumed (Sset.family pd.pr pd.th 0 t) := fun t ht ↦
    inAssumed_of_inRecovered hwfS (hSrec t ht)
  have hramp : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      Readings.ramp pd.pr.eta Sset.P s (prevIdx (j + 1)) = 1 := by
    intro s hs
    have hprev : (prevIdx (j + 1) : Fin (j + 1 + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp [prevIdx])
    rw [hprev, ← (StageAux.Bridge.stage_times_eq pd (j + 1)).2.2.2.2.2.2]
    change Readings.ramp P.eta (Readout.stageOut (protocolData W.CS P N1 k) (j + 1)).P s
        ⟨j, by omega⟩ = 1
    rw [← ReadoutDict.readout_ramp_succ W P N1 k (j + 1) ⟨j, by omega⟩ s]
    refine SteerSystemBridge.ramp_eq_one_of_hypH hst.hH hP.eta_one ?_ (j + 1)
        (Finset.mem_Ico.2 ⟨by omega, by dsimp only; omega⟩)
    change (Protocol.readout W P N1 k).tIn (j + 1 + 1) ≤ s
    rw [StageAux.Bridge.readout_tIn_succ, (StageAux.Bridge.stage_times_eq pd (j + 1)).1]
    linarith [hs.1, hta, ht1.1]
  have hac : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      0 < Readings.acoef pd.pr.eta Sset.P s (Sset.family pd.pr pd.th 0 s) (Fin.last (j + 1)) :=
    fun s hs ↦ acoef_pos cS pd (j + 1) (by omega) s _ hz2
      (hx.mem s (Ioo_subset_Icc_self hs)) hη (hramp s hs) hNinp hNP haPrevTol hlenLoA
        hang0 hangHi hsig
      (by simpa using hnum) (hA s (Ioo_subset_Icc_self hs))
  have hbc : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      0 ≤ Readings.bcoef Sset.P (Sset.family pd.pr pd.th 0 s) (Fin.last (j + 1)) := by
    intro s hs
    rw [RecoverSPamp.bcoef_top_eq hpr hpf hΓ hΛ.le hbl hz2 hx hx0 s (Ioo_subset_Icc_self hs)]
    exact mul_nonneg hNpos.le (Zsteer_nonneg hη Sset.clock rfl hz1 s)
  obtain ⟨hΘ1, hΩ1, -⟩ := RecoverSPamp.blendEnd_signs cB pd (j + 1) hBt1 hplo htarget hu hseed hslo
  rw [← hx0] at hΘ1 hΩ1
  have hq := TopPairSign.pair_neg_of_solvesOn hx (Fin.last (j + 1)) hac hbc hΘ1 hΩ1
      (Sset.tb pd.pr pd.th)
    ⟨h1b, le_rfl⟩
  exact hq.2.1

end LandingNegAtZeroStatement

open Leaves.LandingNegAtZeroStatement AffineCore.Skeleton.StageAux in
/-- At every generic stage, given recovered runs of all three phases for every kick, the landing
function at `λ = 0` is negative. -/
theorem LandingNegAtZeroStatement.proof : LandingNegAtZeroStatement := by
  intro d hst
  have hsp := hst.steerPamp
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  have hwfS := BoxesGenericWF.steerBoxes_wellFormed cS (Protocol.protocolData W.CS P N1 k)
      (j + 1) (by omega)
    hst.thNonneg hst.boxFacts.insideS hst.boxFacts.strictS hst.boxFacts.scales
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst hwfS
      hsp.s11_aPrevTolA_le_one
    hsp.s11_lenLoA_pos hsp.s11_phiTopLoR_nonneg hsp.s11_vthTopLo_nonneg hsp.s11_vthTopHi_le
      hsp.s11_floor_num_pos

end AffineCore.Leaves

end
