/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lower recovery of steer box 11: the amplitude `-Θ` of the top layer over its target

We prove `SteerTopAmplitudeLowerStatement`, the stage-schema leaf for the lower edge of steer box 11
at every generic stage. The box is the amplitude `-Θ` of the top layer over its target, recovered in
`[pTopLoR, pTopHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace SteerTopAmplitudeLowerStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
    AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The lower recovery of steer box 11, the top amplitude over its target, at stage `j + 1`, under
positivity of the growth coefficient in the steer and a budget that keeps the dip of `-Θ` during the
steer above `pTopLoR`. -/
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
    (hdip : ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * SteerAcoefState.acoefHiSteer cS (protocolData W.CS P N1 k) (j + 1) *
          (1 / ((Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.Lam *
            (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.Gam)) ≤ θ ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.Nlay *
          ((Readout.stageSetup (protocolData W.CS P N1 k) (j + 1)).inp.lamMax * cS.lenHiA * P.H2) ≤
        c₀ * (c₀ * SteerAcoefState.acoefHiSteer cS (protocolData W.CS P N1 k) (j + 1)) ∧
      cS.pTopLoR ≤ cB.pTopLoR * Real.exp (-(θ * Real.tan θ))) :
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
        ((steerList cS pd (j + 1)).get ⟨11, hn⟩).lo' ≤
          ((steerList cS pd (j + 1)).get ⟨11, hn⟩).f (x t) := by
  intro pd Sset hn _ _ _ _ _ hB l hl cc hcc x hx hx0 hA t ht
  rw [steerList_get_eleven]
  obtain ⟨θ, c₀, hc₀, hθ0, hθ, hkθ, hbk0, hlo⟩ := hdip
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
  have hbl : 1 ≤ Sset.inp.blendLen := by rfl
  have hsl : Sset.inp.steerLen = 1 + 1 / Sset.inp.Lam :=
    ReadoutDict.inputs_steerLen W P N1 k (j + 1)
  have hNpos : 0 < Sset.P.Nlay (Fin.last (j + 1)) := hst.growthFacts.nlay_pos
  have hN : 0 ≤ Sset.P.Nlay (Fin.last (j + 1)) := hNpos.le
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
  have ht1 : Sset.t1 pd.pr pd.th ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th) := by
    refine ⟨?_, le_rfl⟩
    change Sset.ta pd.pr pd.th ≤ Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam
    have : 0 ≤ Sset.inp.blendLen / Sset.inp.Gam := div_nonneg (by linarith) hΓ.le
    linarith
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
  have hramp : ∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) cc,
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
    have h1 : Sset.tin ≤ Sset.ta pd.pr pd.th := (ODE.hitTime_mem hst.initBS.b_tin_le_thor).1
    have h2 : Sset.ta pd.pr pd.th ≤ Sset.t1 pd.pr pd.th := ht1.1
    linarith [hs.1]
  have hchi1 : |Sset.chi1 pd.pr pd.th| ≤ cS.lenHiA := by
    have hAt1 := hA (Sset.t1 pd.pr pd.th) ⟨le_rfl, hcc.1⟩
    rw [hx0] at hAt1
    have hlen := bound_of_inAssumed_steer hAt1 (spec_zetaLenTopS_mem cS pd (j + 1))
    change |‖Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
        (Fin.last (j + 1))‖| ≤ cS.lenHiA
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hlen.2
  set aHi := SteerAcoefState.acoefHiSteer cS pd (j + 1)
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
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∈ Ioo (Sset.t1 pd.pr pd.th) cc ∨ cc = Sset.t1 pd.pr pd.th := by
    rcases eq_or_lt_of_le hcc.1 with h | h
    · exact ⟨cc, Or.inr h.symm⟩
    · exact ⟨(Sset.t1 pd.pr pd.th + cc) / 2, Or.inl ⟨by linarith, by linarith⟩⟩
  rcases hs₀ with hs₀ | hdeg
  · have haHipos : 0 < aHi := (hac s₀ hs₀).trans_le (hale s₀ hs₀)
    have hkk : 0 < c₀ * aHi := mul_pos hc₀ haHipos
    have hbk : Sset.P.Nlay (Fin.last (j + 1)) * (|l| * |Sset.chi1 pd.pr pd.th| * P.H2) ≤
        c₀ * (c₀ * aHi) := by
      refine le_trans ?_ hbk0
      rw [hNP]
      refine mul_le_mul_of_nonneg_left ?_ hNinp.le
      have hH2nn : 0 ≤ P.H2 := le_trans (abs_nonneg _) (hH2 0)
      have hl' : |l| ≤ Sset.inp.lamMax := by rw [abs_of_nonneg hl.1]; exact hl.2
      exact mul_le_mul (mul_le_mul hl' hchi1 (abs_nonneg _) (hl.1.trans hl.2)) le_rfl hH2nn
        (mul_nonneg (hl.1.trans hl.2) ((abs_nonneg _).trans hchi1))
    exact RecoverSPamp.PampTop_lower_of_runs cB cS pd (j + 1) hpr hpf hH2 hz2 hΓ hΛ hbl
        hsl hN hz1 hplo
      htarget hu hseed hslo hBt1 hcc hx hx0 hac hkk hc₀ hθ hkθ
      (fun s hs _ ↦ by
        have := mul_le_mul_of_nonneg_left (hale s hs) hc₀.le
        linarith) hbk hlo t ht
  · have htt : t = Sset.t1 pd.pr pd.th := by rcases ht with ⟨h1, h2⟩; rw [hdeg] at h2; linarith
    obtain ⟨-, -, hP1⟩ := RecoverSPamp.blendEnd_signs cB pd (j + 1) hBt1 hplo htarget hu hseed hslo
    rw [htt, hx0]
    change cS.pTopLoR ≤ Readings.Pamp (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
        (Fin.last (j + 1)) / Sset.inp.target
    rw [le_div_iff₀ htarget]
    refine le_trans ?_ hP1
    refine mul_le_mul_of_nonneg_right (hlo.trans ?_) htarget.le
    have : Real.exp (-(θ * Real.tan θ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hθ0.le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0.le hθ.le)
    nlinarith [hplo]

end SteerTopAmplitudeLowerStatement

open Leaves.SteerTopAmplitudeLowerStatement AffineCore.Skeleton.StageAux in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the amplitude `-Θ` of the top layer over its target stays at or above the lower edge
of its recovered band `[pTopLoR, pTopHiR]`. -/
theorem SteerTopAmplitudeLowerStatement.proof : SteerTopAmplitudeLowerStatement := by
  intro d hst
  have hsp := hst.steerPamp
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst
      hsp.s11_aPrevTolA_le_one
    hsp.s11_lenLoA_pos hsp.s11_phiTopLoR_nonneg hsp.s11_vthTopLo_nonneg hsp.s11_vthTopHi_le
      hsp.s11_floor_num_pos
    hsp.s11_dip

end AffineCore.Leaves

end
