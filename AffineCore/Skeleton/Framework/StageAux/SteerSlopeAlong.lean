/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.SlopeTop
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7
import CAS.CEGA
import AffineCore.Framework.ODE.Hitting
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The slope of the top layer along the steer

We bound `|Omega / Theta|` of the newest layer along any steer run in the assumed boxes. The slope
solves `slope' = b - a slope^2` with `0 < a ≤ abar` and a forcing that has three parts: the slope
`uOne` carried from the blend, the growth of `b` with the horizontal covector component during the
first unit of model time, and the kick of size `bbar` during the dip of length `ell = 1/(Lam Γ)`. On
the dip the Riccati comparison gives the term `cDip tan(kDip ell)` with `kDip = sqrt(abar bbar)`.

`slope_top_along_steer_z1` proves `|slope| ≤ slopeBoundZ z1` with the starting component `z1`,
`slope_top_along_steer_sharp` replaces `z1` by its box bound, and `slope_top_along_steer_sharp_lin`
linearizes the tangent when `kDip ell ≤ 1`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerSlopeAlong

open AffineCore.Leaves AffineCore.Protocol BoxesGeneric

/-- The ceiling `acoefHiSteer` of the top coefficient during the steer. -/
@[expose] def abar (d : LeafData) : ℝ := SteerAcoefState.acoefHiSteer d.cS d.pd d.j

/-- The size `N lamMax lenHiA H2` of the kick term in the coefficient `b` of the top layer. -/
@[expose] def bbar (d : LeafData) : ℝ :=
  (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * (Readout.stageSetup d.pd d.j).inp.lamMax *
    d.cS.lenHiA * d.P.H2

/-- The length `1/(Lam Γ)` of the dip. -/
@[expose] def ell (d : LeafData) : ℝ :=
  1 / ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam)

/-- The dip rate `sqrt(abar bbar)`. -/
@[expose] def kDip (d : LeafData) : ℝ := Real.sqrt (abar d * bbar d)

/-- The dip amplitude `bbar / kDip`. -/
def cDip (d : LeafData) : ℝ := bbar d / kDip d

/-- The slope carried from the blend, `|rHiR| ustar`. -/
@[expose] def uOne (d : LeafData) : ℝ := |d.cB.rHiR| * ustarAt d.pd d.j

/-- The slope bound for a starting horizontal component `z`:
`uOne + N z / Γ + bbar ell + cDip tan(kDip ell)`. -/
def slopeBoundZ (d : LeafData) (z : ℝ) : ℝ :=
  uOne d + (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * z *
      (1 / (Readout.stageSetup d.pd d.j).inp.Gam) +
    bbar d * ell d + cDip d * Real.tan (kDip d * ell d)

/-- `slopeBoundZ` at the box bound `lenHiA sin(phiTopHiR s_j)` of the horizontal component. -/
def slopeBoundSharp (d : LeafData) : ℝ :=
  slopeBoundZ d (d.cS.lenHiA * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j))

/-- The linearized slope bound, with the dip terms replaced by `3 bbar ell`. -/
@[expose] def slopeBoundSharpLin (d : LeafData) : ℝ :=
  uOne d + (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      (d.cS.lenHiA * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j)) *
      (1 / (Readout.stageSetup d.pd d.j).inp.Gam) +
    3 * (bbar d * ell d)

/-- `slopeBoundZ` is monotone in `z` when `N` and `Γ` are nonnegative. -/
private theorem slopeBoundZ_mono (d : LeafData)
    (hN : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))
    (hΓ : 0 ≤ (Readout.stageSetup d.pd d.j).inp.Gam) {z z' : ℝ} (h : z ≤ z') :
    slopeBoundZ d z ≤ slopeBoundZ d z' := by
  unfold slopeBoundZ
  have : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * z *
      (1 / (Readout.stageSetup d.pd d.j).inp.Gam) ≤
      (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * z' *
        (1 / (Readout.stageSetup d.pd d.j).inp.Gam) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hN) (by positivity)
  linarith

/-- From stage `1` on, the steer boxes of the record are `steerBoxes`. -/
theorem recordOf_sBoxes_pos (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).sBoxes pd j = steerBoxes d.cS pd j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- In standing, with the pre-steer in the recovered blend boxes, for a steer run with kick
`l ∈ [0, lamMax]` up to `c ∈ [t1, tb]`, `abar > 0` and `kDip ell < π/2`, the top slope satisfies
`|slope| ≤ slopeBoundZ z1` on `[t1, c]`. -/
private theorem slope_top_along_steer_z1 (d : LeafData) (hst : GenStanding d)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (hR : GenSteerRun d l c x) (hā : 0 < abar d) (hlen : kDip d * ell d < Real.pi / 2) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x t) (Fin.last d.j)| ≤
        slopeBoundZ d ((Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th) := by
  have ⟨hx, h0x, hass⟩ := hR
  have hj := hst.one_le
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
  set S := Readout.stageSetup d.pd d.j
  have hP := hst.hP
  have hpr : Regularity.ProfileFacts d.pd.pr := Protocol.profileFacts_of_admissible hP
  have hpf : Stage1SteerMass.ProfileFacts d.pd.pr := Stage1SteerMass.ProfileFacts.of_admissible hP
  have hη : ∀ τ : ℝ, 0 ≤ d.pd.pr.eta τ ∧ d.pd.pr.eta τ ≤ 1 := fun τ ↦ hpf.eta_range τ
  have hH2 : ∀ y : ℝ, |d.pd.pr.eta2 y| ≤ d.P.H2 := hP.eta2_bound
  have hz2 : 0 ≤ d.pd.th.z2Lo := hst.thNonneg.z2
  have hΓ : 0 < S.inp.Gam := by
    have := hst.sched.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < S.inp.Lam := by
    have := hst.sched.Lam_pos
    rwa [ReadoutDict.readout_Lam_succ] at this
  have hbl : 1 ≤ S.inp.blendLen := by rfl
  have hsl : S.inp.steerLen = 1 + 1 / S.inp.Lam := ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
  have hNpos : 0 < S.P.Nlay (Fin.last d.j) := hst.growthFacts.nlay_pos
  have hplo : 0 < d.cB.pTopLoR :=
    lt_trans hst.boxFacts.blend.pTopLoA_pos hst.boxFacts.strictB.pTopLo
  have htarget : 0 < S.inp.target := hst.initBS.b_target_pos
  have hu : 0 < ustarAt d.pd d.j := hst.boxFacts.scales.ustar_pos
  have hseed : 0 < seedAmpAt d.pd d.j := hst.boxFacts.scales.seedAmp_pos
  have hslo : 0 < d.cB.rLoR := hst.steerPamp.slopeRatio_lo_pos
  have hsig : ∀ kk : Fin (d.j + 1), kk.val + 1 ≤ d.j → 0 < sigAt d.pd kk := fun kk hkk ↦
    hst.boxFacts.scales.sig kk.val hkk
  have hsp := hst.steerPamp
  have hNP : S.P.Nlay (Fin.last d.j) = S.inp.Nlay := by
    change (Readout.stageSetup (protocolData d.W.CS d.P d.N1 d.k) d.j).P.Nlay (Fin.last d.j) =
      (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Nlay
    rw [← (StageAux.Bridge.stage_times_eq (protocolData d.W.CS d.P d.N1 d.k) d.j).2.2.2.2.2.2,
      show (Fin.last d.j) = ⟨d.j, by omega⟩ from rfl,
      ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j d.j (by omega)]
    exact (ReadoutDict.inputs_Nlay d.W d.P d.N1 d.k d.j).symm
  have hNinp : 0 < S.inp.Nlay := by rw [← hNP]; exact hNpos
  have hta : S.tin ≤ S.ta d.pd.pr d.pd.th := (ODE.hitTime_mem hst.initBS.b_tin_le_thor).1
  have hta1 : S.ta d.pd.pr d.pd.th ≤ S.t1 d.pd.pr d.pd.th := by
    change S.ta d.pd.pr d.pd.th ≤ S.ta d.pd.pr d.pd.th + S.inp.blendLen / S.inp.Gam
    have : 0 ≤ S.inp.blendLen / S.inp.Gam := div_nonneg (by linarith) hΓ.le
    linarith
  have hBt1 := hB _ ⟨hta1, le_rfl⟩
  have hBt1' :
      (StageSetup.Boxes.ofList (blendList d.cB d.pd d.j) (blendC d.cB d.pd d.j)).InRecovered
      (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) := by
    have h := hBt1
    rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
    exact h
  have hIn : ∀ t ∈ Icc (S.t1 d.pd.pr d.pd.th) c, (steerBoxes d.cS d.pd d.j).InAssumed (x t) := by
    intro t ht
    have h := hass t ht
    rw [recordOf_sBoxes_pos d d.pd hj] at h
    exact h
  have hs0 : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hz1 : 0 ≤ S.z1 d.pd.pr d.pd.th := by
    have hphi :=
      ((StageSetup.Boxes.ofList_inRecovered _ _ _).1 hBt1').2 _ (spec_phiTopB_mem d.cB d.pd d.j)
    have hlo : d.cB.phiTopLoR * tiltScaleAt d.pd d.j ≤
        tiltIdx S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) (Fin.last d.j) := hphi.1
    have htilt :
        0 ≤ tiltIdx S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) (Fin.last d.j) :=
      le_trans (mul_nonneg hsp.s11_phiTopLoR_nonneg hs0) hlo
    unfold tiltIdx at htilt
    rw [Real.arcsin_nonneg] at htilt
    change 0 ≤
      (Readings.zeta S.P (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) (Fin.last d.j)) 0
    rw [Angles.zeta_one_eq_norm_mul_ehat_one]
    exact mul_nonneg (norm_nonneg _) htilt
  have hχ1 : |S.chi1 d.pd.pr d.pd.th| ≤ d.cS.lenHiA := by
    have h := bound_of_inAssumed_steer (hIn _ ⟨le_rfl, hc.1⟩) (spec_zetaLenTopS_mem d.cS d.pd d.j)
    rw [h0x] at h
    unfold StageSetup.chi1
    rw [abs_of_nonneg (norm_nonneg _)]
    exact h.2
  have hramp : ∀ s ∈ Ioo (S.t1 d.pd.pr d.pd.th) c,
      Readings.ramp d.pd.pr.eta S.P s (prevIdx d.j) = 1 := by
    intro s hs
    have hprev : (prevIdx d.j : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ := Fin.ext (by simp [prevIdx])
    rw [hprev, ← (StageAux.Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2]
    change Readings.ramp d.P.eta (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P s
      ⟨d.j - 1, by omega⟩ = 1
    have hr := ReadoutDict.readout_ramp_succ d.W d.P d.N1 d.k d.j ⟨d.j - 1, by omega⟩ s
    simp only at hr
    rw [show d.j - 1 + 1 = d.j by omega] at hr
    rw [← hr]
    refine SteerSystemBridge.ramp_eq_one_of_hypH hst.hH hP.eta_one ?_ d.j
      (Finset.mem_Ico.2 ⟨hj, by omega⟩)
    change (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) ≤ s
    rw [StageAux.Bridge.readout_tIn_succ,
      (StageAux.Bridge.stage_times_eq (protocolData d.W.CS d.P d.N1 d.k) d.j).1]
    change S.tin ≤ s
    linarith [hs.1, hta, hta1]
  have hac : ∀ s ∈ Ioo (S.t1 d.pd.pr d.pd.th) c,
      0 < Readings.acoef d.pd.pr.eta S.P s (x s) (Fin.last d.j) := by
    intro s hs
    have hfl := SteerAcoefState.acoef_top_ge_steer d.cS d.pd d.j hj s (x s) hz2
      (hx.mem s (Ioo_subset_Icc_self hs)) hη (hramp s hs) hNinp hNP hsp.s11_aPrevTolA_le_one
      hsp.s11_vthTopLo_nonneg hsp.s11_vthTopHi_le hsig hsp.s11_floor_num_pos.le
      (hIn s (Ioo_subset_Icc_self hs))
    refine lt_of_lt_of_le ?_ hfl
    have hlenB := bound_of_inAssumed_steer (hIn s (Ioo_subset_Icc_self hs))
      (spec_zetaLenTopS_mem d.cS d.pd d.j)
    have hlenHi : 0 < d.cS.lenHiA := lt_of_lt_of_le (hsp.s11_lenLoA_pos.trans_le hlenB.1) hlenB.2
    unfold SteerAcoefState.acoefLoSteer
    exact div_pos hsp.s11_floor_num_pos (mul_pos hNinp hlenHi)
  have hale : ∀ s ∈ Ioo (S.t1 d.pd.pr d.pd.th) c,
      Readings.acoef d.pd.pr.eta S.P s (x s) (Fin.last d.j) ≤ abar d := fun s hs ↦
    SteerAcoefState.acoef_top_le_steer d.cS d.pd d.j hj s (x s) hz2
      (hx.mem s (Ioo_subset_Icc_self hs)) hη hNinp hsp.s11_lenLoA_pos hsp.s11_vthTopLo_nonneg
      hsp.s11_vthTopHi_le hsig (hIn s (Ioo_subset_Icc_self hs))
  have hlenHiA : 0 < d.cS.lenHiA := by
    have hlenB :=
      bound_of_inAssumed_steer (hIn _ ⟨le_rfl, hc.1⟩) (spec_zetaLenTopS_mem d.cS d.pd d.j)
    exact lt_of_lt_of_le (hsp.s11_lenLoA_pos.trans_le hlenB.1) hlenB.2
  have hH2pos : 0 < d.P.H2 := zero_lt_one.trans_le hP.one_le_H2
  have hlamMax : 0 < S.inp.lamMax := by
    have := hst.sched.lamMax_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_lamMax_succ] at this
  have hbb : 0 < bbar d := by unfold bbar; positivity
  have hk : 0 < kDip d := by unfold kDip; exact Real.sqrt_pos.2 (mul_pos hā hbb)
  have hk2 : kDip d ^ 2 = abar d * bbar d := by unfold kDip; rw [Real.sq_sqrt (mul_pos hā hbb).le]
  have hc₀ : 0 < cDip d := by unfold cDip; positivity
  have hck : cDip d * kDip d = bbar d := by unfold cDip; field_simp
  have hcā : cDip d * abar d = kDip d := by grind
  have hℓ0 : 0 ≤ ell d := by unfold ell; positivity
  have hℓ : c - (S.t1 d.pd.pr d.pd.th + 1 / S.inp.Gam) ≤ ell d := by
    have htb : S.tb d.pd.pr d.pd.th = S.t1 d.pd.pr d.pd.th + S.inp.steerLen / S.inp.Gam := rfl
    have h2 := hc.2
    rw [htb, hsl] at h2
    unfold ell
    have : (1 + 1 / S.inp.Lam) / S.inp.Gam = 1 / S.inp.Gam + 1 / (S.inp.Lam * S.inp.Gam) := by ring
    rw [this] at h2
    linarith
  obtain ⟨hΘ1, hΩ1, hP1⟩ :=
    RecoverSPamp.blendEnd_signs d.cB d.pd d.j hBt1' hplo htarget hu hseed hslo
  have hu₁ : Readings.slope (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) (Fin.last d.j) ≤
      uOne d := by
    have hS' := (((StageSetup.Boxes.ofList_inRecovered _ _ _).1 hBt1').2 _
      (spec_slopeRatioB_mem d.cB d.pd d.j)).2
    change SlopeRatio.slopeRatio (ustarAt d.pd d.j) (seedAmpAt d.pd d.j) (Fin.last d.j)
      (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)) ≤ d.cB.rHiR at hS'
    have hclamp : (S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)).Theta (Fin.last d.j) ≤
        -(seedAmpAt d.pd d.j / 2) := by
      have hcl : seedAmpAt d.pd d.j / 2 ≤ d.cB.pTopLoR * S.inp.target := hst.steerData.clamp
      unfold Readings.Pamp at hP1
      linarith
    rw [SlopeRatio.slopeRatio_eq_div hclamp, div_le_iff₀ hu] at hS'
    unfold Readings.slope uOne
    have : d.cB.rHiR * ustarAt d.pd d.j ≤ |d.cB.rHiR| * ustarAt d.pd d.j :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hu.le
    linarith
  rw [← h0x] at hΘ1 hΩ1 hu₁
  have hW := SlopeTop.slope_top_window_steer (S := S) hpr hpf hH2 hΓ hΛ hbl hz2 hNpos.le hz1 hx h0x
    hℓ0 hℓ hac hk hc₀ hlen
    (fun s hs _ ↦ by
      have := mul_le_mul_of_nonneg_left (hale s hs) hc₀.le
      rwa [hcā] at this)
    (by
      rw [hck]
      unfold bbar
      have h1 : |l| ≤ S.inp.lamMax := by rw [abs_of_nonneg hl.1]; exact hl.2
      have : |l| * |S.chi1 d.pd.pr d.pd.th| * d.P.H2 ≤ S.inp.lamMax * d.cS.lenHiA * d.P.H2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 hχ1 (abs_nonneg _) hlamMax.le) hH2pos.le
      calc S.P.Nlay (Fin.last d.j) * (|l| * |S.chi1 d.pd.pr d.pd.th| * d.P.H2)
          ≤ S.P.Nlay (Fin.last d.j) * (S.inp.lamMax * d.cS.lenHiA * d.P.H2) :=
            mul_le_mul_of_nonneg_left this hNpos.le
        _ = _ := by ring)
    hΘ1 hΩ1 hu₁
  intro t ht
  obtain ⟨-, hlo, hhi⟩ := hW t ht
  have htan0 : 0 ≤ Real.tan (kDip d * ell d) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hk.le hℓ0) hlen.le
  have hA0 : 0 ≤ uOne d := by unfold uOne; exact mul_nonneg (abs_nonneg _) hu.le
  have hB0 : 0 ≤ S.P.Nlay (Fin.last d.j) * S.z1 d.pd.pr d.pd.th * (1 / S.inp.Gam) := by positivity
  have hC0 : 0 ≤ bbar d * ell d := mul_nonneg hbb.le hℓ0
  have hD0 : 0 ≤ cDip d * Real.tan (kDip d * ell d) := mul_nonneg hc₀.le htan0
  have hup : Readings.slope (x t) (Fin.last d.j) ≤ slopeBoundZ d (S.z1 d.pd.pr d.pd.th) := by
    refine hhi.trans ?_
    unfold slopeBoundZ
    have h2 : cDip d * kDip d * ell d = bbar d * ell d := by rw [hck]
    linarith
  have hdn : -slopeBoundZ d (S.z1 d.pd.pr d.pd.th) ≤ Readings.slope (x t) (Fin.last d.j) := by
    refine le_trans ?_ hlo
    unfold slopeBoundZ
    linarith
  exact abs_le.2 ⟨hdn, hup⟩

/-- Under the same hypotheses and `phiTopHiR s_j ≤ π/2`, `|slope| ≤ slopeBoundSharp` on the steer
run. -/
private theorem slope_top_along_steer_sharp (d : LeafData) (hst : GenStanding d)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (hR : GenSteerRun d l c x) (hā : 0 < abar d) (hlen : kDip d * ell d < Real.pi / 2)
    (hphiHi : d.cB.phiTopHiR * tiltScaleAt d.pd d.j ≤ Real.pi / 2) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x t) (Fin.last d.j)| ≤ slopeBoundSharp d := by
  have ⟨_, h0x, hass⟩ := hR
  have hj := hst.one_le
  have hcore := slope_top_along_steer_z1 d hst hB hl hc hR hā hlen
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := hst.growthFacts.nlay_pos
  have hΓ : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    have := hst.sched.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_Gam_succ] at this
  set S := Readout.stageSetup d.pd d.j
  set y := S.preSteer d.pd.pr d.pd.th (S.t1 d.pd.pr d.pd.th)
  have hIn1 : (steerBoxes d.cS d.pd d.j).InAssumed (x (S.t1 d.pd.pr d.pd.th)) := by
    have h := hass _ ⟨le_rfl, hc.1⟩
    rw [recordOf_sBoxes_pos d d.pd hj] at h
    exact h
  have hχ := bound_of_inAssumed_steer hIn1 (spec_zetaLenTopS_mem d.cS d.pd d.j)
  rw [h0x] at hχ
  have hnorm : ‖Readings.zeta S.P y (Fin.last d.j)‖ ≤ d.cS.lenHiA := hχ.2
  have hta1 : S.ta d.pd.pr d.pd.th ≤ S.t1 d.pd.pr d.pd.th := by
    change S.ta d.pd.pr d.pd.th ≤ S.ta d.pd.pr d.pd.th + S.inp.blendLen / S.inp.Gam
    have hbl : S.inp.blendLen = 1 := ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
    have : 0 ≤ S.inp.blendLen / S.inp.Gam := div_nonneg (by rw [hbl]; norm_num) hΓ.le
    linarith
  have hBt1' :
      (StageSetup.Boxes.ofList (blendList d.cB d.pd d.j) (blendC d.cB d.pd d.j)).InRecovered y := by
    have h := hB _ ⟨hta1, le_rfl⟩
    rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
    exact h
  have hphi := ((StageSetup.Boxes.ofList_inRecovered _ _ _).1 hBt1').2 _
      (spec_phiTopB_mem d.cB d.pd d.j)
  have hhi : tiltIdx S.P y (Fin.last d.j) ≤ d.cB.phiTopHiR * tiltScaleAt d.pd d.j := hphi.2
  have hlo' : -(Real.pi / 2) ≤ tiltIdx S.P y (Fin.last d.j) := by
    unfold tiltIdx; exact Real.neg_pi_div_two_le_arcsin _
  have hsin : Readings.ehat S.P y (Fin.last d.j) 0 ≤
      Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) := by
    have he : Real.sin (tiltIdx S.P y (Fin.last d.j)) = Readings.ehat S.P y (Fin.last d.j) 0 := by
      unfold tiltIdx
      exact Real.sin_arcsin (abs_le.1 (Angles.abs_ehat_one_le_one S.P y (Fin.last d.j))).1
        (abs_le.1 (Angles.abs_ehat_one_le_one S.P y (Fin.last d.j))).2
    rw [← he]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo' hphiHi hhi
  have hz1le : S.z1 d.pd.pr d.pd.th ≤
      d.cS.lenHiA * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) := by
    change Readings.zeta S.P y (Fin.last d.j) 0 ≤ _
    rw [Angles.zeta_one_eq_norm_mul_ehat_one]
    have hlo0 : 0 ≤ tiltIdx S.P y (Fin.last d.j) :=
      le_trans (mul_nonneg hst.steerPamp.s11_phiTopLoR_nonneg
        (hst.boxFacts.scales.tilt d.j le_rfl).le) hphi.1
    have hsin0 : 0 ≤ Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hlo0.trans hhi) (by linarith [Real.pi_pos])
    calc ‖Readings.zeta S.P y (Fin.last d.j)‖ * Readings.ehat S.P y (Fin.last d.j) 0
        ≤ ‖Readings.zeta S.P y (Fin.last d.j)‖ * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) :=
          mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
      _ ≤ d.cS.lenHiA * Real.sin (d.cB.phiTopHiR * tiltScaleAt d.pd d.j) :=
          mul_le_mul_of_nonneg_right hnorm hsin0
  intro t ht
  unfold slopeBoundSharp
  exact (hcore t ht).trans (slopeBoundZ_mono d hNpos.le hΓ.le hz1le)

/-- Under the same hypotheses with `kDip ell ≤ 1`, `|slope| ≤ slopeBoundSharpLin` on the steer
run. -/
theorem slope_top_along_steer_sharp_lin (d : LeafData) (hst : GenStanding d)
    (hB : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ((recordOf d).bBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (hR : GenSteerRun d l c x) (hā : 0 < abar d) (hlen1 : kDip d * ell d ≤ 1)
    (hphiHi : d.cB.phiTopHiR * tiltScaleAt d.pd d.j ≤ Real.pi / 2) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x t) (Fin.last d.j)| ≤ slopeBoundSharpLin d := by
  have ⟨_, _, hass⟩ := hR
  have hlen : kDip d * ell d < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsharp := slope_top_along_steer_sharp d hst hB hl hc hR hā hlen hphiHi
  have hΓ : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    have := hst.sched.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < (Readout.stageSetup d.pd d.j).inp.Lam := by
    have := hst.sched.Lam_pos
    rwa [ReadoutDict.readout_Lam_succ] at this
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := hst.growthFacts.nlay_pos
  have hℓ0 : 0 ≤ ell d := by unfold ell; positivity
  have hk : 0 ≤ kDip d := Real.sqrt_nonneg _
  have htan : Real.tan (kDip d * ell d) ≤ 2 * (kDip d * ell d) :=
    tan_le_two_mul (mul_nonneg hk hℓ0) hlen1
  have hj := hst.one_le
  have hlenHiA : 0 < d.cS.lenHiA := by
    have hIn1 : (steerBoxes d.cS d.pd d.j).InAssumed
        (x ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) := by
      have h := hass _ ⟨le_rfl, hc.1⟩
      rw [recordOf_sBoxes_pos d d.pd hj] at h
      exact h
    have hlenB := bound_of_inAssumed_steer hIn1 (spec_zetaLenTopS_mem d.cS d.pd d.j)
    exact lt_of_lt_of_le (hst.steerPamp.s11_lenLoA_pos.trans_le hlenB.1) hlenB.2
  have hlamMaxPos : 0 < (Readout.stageSetup d.pd d.j).inp.lamMax := by
    have := hst.sched.lamMax_pos
    dsimp only [LeafData.S] at this
    rw [ReadoutDict.readout_lamMax_succ] at this
    exact this
  have hH2pos : 0 < d.P.H2 := zero_lt_one.trans_le hst.hP.one_le_H2
  have hb : 0 < bbar d := by unfold bbar; positivity
  have hkpos : 0 < kDip d := by unfold kDip; exact Real.sqrt_pos.2 (mul_pos hā hb)
  have hc₀ : 0 ≤ cDip d := by unfold cDip; exact (div_pos hb hkpos).le
  have hck : cDip d * kDip d = bbar d := by unfold cDip; field_simp
  have htan2 : cDip d * Real.tan (kDip d * ell d) ≤ 2 * (bbar d * ell d) := by nlinarith
  intro t ht
  refine (hsharp t ht).trans ?_
  unfold slopeBoundSharp slopeBoundZ slopeBoundSharpLin
  linarith

end SteerSlopeAlong
end StageAux
end Skeleton
end AffineCore
