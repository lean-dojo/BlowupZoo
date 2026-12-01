/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.CloseTimes

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
public import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Construction.OrderChoice
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Lemma S (c) across a generic stage

Part (c) of Lemma S describes each layer on its window: the polar form and windows of its covector,
`Θ < 0` with the size bounds, the ramp done after `1/Γ`, the amplitude floor after `tA` and the
parked amplitude after `tB`. `windowClausesUpTo_iff` unfolds the induction form into a static clause
`CStatic` and the per-time clauses `CovectorAmplitudeBoundsAt`, and `c_continue` extends it across
stage `j + 1` from the hold steps `HoldAfterLanding`, `HoldOlderLayers` and `HoldLengths`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWc

open StageAnalysis

/-- The static clause of part (c) for layer `i`: its ramp is done by `tA`,
`tIn i + 1/Γ_i ≤ tA i`. -/
@[expose]
def CStatic (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (i : ℕ) : Prop :=
  S.tIn i + (S.Gam P N1 k i)⁻¹ ≤ S.tA i

/-- `CovectorAmplitudeBoundsUpTo` up to `T` holds exactly when every layer planted before `T` has
`CStatic` and the clauses `CovectorAmplitudeBoundsAt` at every time of `[tIn i, T)`. -/
private theorem windowClausesUpTo_iff (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) :
    CovectorAmplitudeBoundsUpTo W P ε N1 k S T ↔
      ∀ i : ℕ, 1 ≤ i → PlantedBefore S T i →
        CStatic P N1 k S i ∧ ∀ t ∈ Ico (S.tIn i) T, CovectorAmplitudeBoundsAt W P ε N1 k S i t :=
  Iff.rfl

/-- For an admissible design the ramp of layer `i` is one from `tIn i + 1/Γ_i` on. -/
theorem ramp_eq_one_of_le {P : DesignParams} (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {i : ℕ} (hi : 1 ≤ i) (hG : 0 < S.Gam P N1 k i) {t : ℝ}
    (ht : S.tIn i + (S.Gam P N1 k i)⁻¹ ≤ t) : S.ramp P N1 k i t = 1 := by
  unfold SkeletonReadout.ramp
  rw [ite_eq_right (by omega)]
  apply hP.eta_one
  have h1 : (S.Gam P N1 k i)⁻¹ ≤ t - S.tIn i := by linarith
  calc (1 : ℝ) = S.Gam P N1 k i * (S.Gam P N1 k i)⁻¹ := (mul_inv_cancel₀ hG.ne').symm
    _ ≤ S.Gam P N1 k i * (t - S.tIn i) := mul_le_mul_of_nonneg_left h1 hG.le

/-- If `ζ = |ζ| unitAt (arcsin x)` with `ζ 1 > 0`, then `|arcsin x| < π/2`. -/
private theorem abs_arcsin_lt_of_polar {ζ : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hpol : ζ = ‖ζ‖ • Mat2.unitAt (Real.arcsin x)) (h2 : 0 < ζ 1) :
    |Real.arcsin x| < Real.pi / 2 := by
  have hcos : 0 < Real.cos (Real.arcsin x) := by
    have h := h2
    rw [hpol, PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).2] at h
    by_contra hle
    have : ‖ζ‖ * Real.cos (Real.arcsin x) ≤ 0 :=
      mul_nonpos_iff.2 (Or.inl ⟨norm_nonneg _, not_lt.1 hle⟩)
    exact absurd h (not_lt.2 this)
  rw [abs_lt]
  refine ⟨lt_of_le_of_ne (Real.neg_pi_div_two_le_arcsin x) fun h ↦ ?_,
    lt_of_le_of_ne (Real.arcsin_le_pi_div_two x) fun h ↦ ?_⟩
  · rw [← h, Real.cos_neg, Real.cos_pi_div_two] at hcos; exact lt_irrefl _ hcos
  · rw [h, Real.cos_pi_div_two] at hcos; exact lt_irrefl _ hcos

/-- On the window of a stage, a readout covector with positive vertical component is in polar form
`|ζ| unitAt (phi)` with `|phi| < π/2`. -/
private theorem polar_of_zeta2_pos (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (hidx : ∀ t ∈ Ico (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) j)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = j)
    {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) {t : ℝ}
    (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn (j + 1))
      ((Protocol.readout W P N1 k).tB (j + 1)))
    (hz2 : 0 < ((Protocol.readout W P N1 k).zeta i t) 1) :
    (Protocol.readout W P N1 k).zeta i t =
        ‖(Protocol.readout W P N1 k).zeta i t‖ • Mat2.unitAt ((Protocol.readout W P N1 k).phi i t) ∧
      |(Protocol.readout W P N1 k).phi i t| < Real.pi / 2 := by
  have htB :
      (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 2) := by
    rfl
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨-, -, -, -, -, etraj, eP⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) j
  have h1 : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) j ≤ t := by
    rw [← Bridge.readout_tIn_succ]; exact ht.1
  have h2 : t < Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1) := by
    rw [← Bridge.readout_tIn_succ, ← htB]; exact ht.2
  have hsi := hidx t ⟨h1, h2⟩
  let ii : Fin (j + 1) := ⟨i', by omega⟩
  have hζ := Bridge.readout_zeta_eq W P N1 k hsi ii
  have hφ := Bridge.readout_phi_eq W P N1 k hsi ii
  rw [etraj, eP] at hζ hφ
  have hz2' : 0 <
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) ii 1 := by
    grind
  have hpol := GrowthReadings.chart_zeta_eq_smul_unitAt _ _ ii hz2'
  refine ⟨?_, ?_⟩
  · change (Protocol.readout W P N1 k).zeta (ii.val + 1) t = _
    rw [hζ, show (Protocol.readout W P N1 k).phi (ii.val + 1) t = _ from hφ]
    exact hpol
  · change |(Protocol.readout W P N1 k).phi (ii.val + 1) t| < _
    rw [hφ]
    exact abs_arcsin_lt_of_polar hpol hz2'

/-- From the stage conclusions, the times of the new readout stage are ordered and it ends when the
next begins. -/
theorem genC_times_new (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    {D : Protocol.StageSetup.StageRunData j}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j) D)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hΛ : 0 < SkeletonReadout.Lam P N1 k (j + 1)) :
    (Protocol.readout W P N1 k).tIn (j + 1) < (Protocol.readout W P N1 k).tA (j + 1) ∧
      (Protocol.readout W P N1 k).tA (j + 1) < (Protocol.readout W P N1 k).tOne (j + 1) ∧
      (Protocol.readout W P N1 k).tOne (j + 1) < (Protocol.readout W P N1 k).tB (j + 1) ∧
      (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 1 + 1) := by
  have hG : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam =
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1) :=
    (ReadoutDict.readout_Gam_succ W P N1 k j).symm
  have hB : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k j
  have hS : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.steerLen =
      1 + 1 / SkeletonReadout.Lam P N1 k (j + 1) := by rfl
  have h1 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam := by cas
  have h2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.steerLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam := by
    rw [hG, hS]; exact div_pos (by positivity) hΓ
  exact CloseTimes.times_new_of_conclusions W P N1 k (m := j + 1) (Nat.succ_pos j) hC h1 h2

/-- For valid letters, `SmallEnough` and `ε ≤ 1/4`, `e^{Ghi + ε} ≤ CTheta`. -/
private theorem genC_CTheta {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hsm : SmallEnough W L P ε εs) (hε4 : ε ≤ 1 / 4)
    (hεs : 0 ≤ εs) : Real.exp (W.Ghi + ε) ≤ W.CTheta := by
  have hC1 : 1 ≤ W.COmHat :=
    le_trans (by nlinarith [mul_nonneg hL.kTopPair_pos.le hεs]) hsm.topPair_window.2
  have hCT := hW.CTheta_gt
  have hG : 0 < Real.exp W.Ghi := Real.exp_pos _
  have hEpos : 0 < Real.exp ε := Real.exp_pos _
  have hinv : (1 - ε) * Real.exp ε ≤ 1 := by
    have h := Real.add_one_le_exp (-ε)
    rw [Real.exp_neg] at h
    have h' : (-ε + 1) * Real.exp ε ≤ (Real.exp ε)⁻¹ * Real.exp ε :=
      mul_le_mul_of_nonneg_right h hEpos.le
    rwa [inv_mul_cancel₀ hEpos.ne', show -ε + 1 = 1 - ε by ring] at h'
  have hE2 : Real.exp ε ≤ 2 := by nlinarith
  rw [Real.exp_add]
  nlinarith

/-- `x^{-7/8}` written with the exponent `-(7/8)`. -/
private theorem genC_rpow_eq (x : ℝ) : x ^ (-(7 : ℝ) / 8) = x ^ (-(7 / 8 : ℝ)) := by norm_num

/-- Extends `CovectorAmplitudeBoundsUpTo` from `tIn (j + 1)` to `tB (j + 1)`, from the stage
conclusions and the hold steps `HoldAfterLanding`, `HoldOlderLayers` and `HoldLengths`. -/
theorem c_continue (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) {C : HypConsts} {D : Protocol.StageSetup.StageRunData j}
    (hW : W.Valid) (hL : L.Valid) (hP : P.Admissible) (hsm : SmallEnough W L P ε εs)
    (hε4 : ε ≤ 1 / 4) (hεs : 0 ≤ εs) (hN1 : 0 < N1)
    (H : HypH C P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j) D)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hΛ : 0 < SkeletonReadout.Lam P N1 k (j + 1))
    (hidx : ∀ t ∈ Ico (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) j)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = j)
    (hprev :
      CovectorAmplitudeBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
          ((Protocol.readout W P N1 k).tIn (j + 1)))
    (hstatic : CStatic P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hVI : HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hII : HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hI : HoldAfterLanding L P εs N1 k (Protocol.readout W P N1 k) j) :
    CovectorAmplitudeBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB (j + 1)) :=
    by
  have hCTheta : Real.exp (W.Ghi + ε) ≤ W.CTheta := genC_CTheta hW hL hsm hε4 hεs
  have hnew := genC_times_new W P N1 k hC hΓ hΛ
  have htB : (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 2) :=
    hnew.2.2.2
  have hGam : ∀ i : ℕ, 1 ≤ i → i ≤ j + 1 → 0 < (Protocol.readout W P N1 k).Gam P N1 k i := by
    intro i hi him
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (H.ramp_done i hi h).1
    · rw [le_antisymm him h]; exact hΓ
  have hchain := CloseTimes.times_succ H hnew
  obtain ⟨hzl1, hzl2⟩ := hsm.zetaLen_window
  have hKε : L.kZetaLen * εs ≤ ε := hsm.zetaLen_eps
  have hcA : W.cA ≤ 1 - L.kZetaLen * εs := hsm.cA_window
  have hchart : W.zeta2Lo < 1 - L.kZeta2 * εs := hsm.chart_window
  have hθw : 1 + W.vbar + (L.kGain + L.kGainAll + L.kBlendGain) * εs ≤ W.Ghi := hsm.theta_window
  rw [windowClausesUpTo_iff] at hprev ⊢
  intro i hi hpb
  have him : i ≤ j + 1 := (UpToGlue.plantedBefore_tB_iff_of_hypH H hnew).mp hpb
  have hbody :
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (j + 1)) ((Protocol.readout W P N1 k).tB (j + 1)),
      CovectorAmplitudeBoundsAt W P ε N1 k (Protocol.readout W P N1 k) i t := by
    intro t ht
    have htW : t ∈ (Protocol.readout W P N1 k).Wwin (j + 1) := ⟨ht.1, ht.2.le⟩
    obtain ⟨⟨hl1, hl2⟩, ⟨hz2a, hz2b⟩, hΘ0, hPcap, hafter⟩ := hVI.2.1 i hi him t htW
    have hz2pos : 0 < ((Protocol.readout W P N1 k).zeta i t) 1 :=
      (hW.zeta2Lo_pos.trans hchart).trans_le hz2a
    obtain ⟨hpol, hbranch⟩ := polar_of_zeta2_pos W P N1 k j hidx hi him ht hz2pos
    have hNpos : 0 < N P N1 i :=
      AffineCore.Construction.Cascade.OrderChoice.N_pos P hN1 i hi
    have hN0 : 0 ≤ N P N1 i ^ (-(7 / 8 : ℝ)) := (Real.rpow_pos_of_pos hNpos _).le
    have habs : |(Protocol.readout W P N1 k).Theta i t| = (Protocol.readout W P N1 k).Pamp i t := by
      unfold SkeletonReadout.Pamp; rw [abs_of_neg hΘ0]
    have hcap : (Protocol.readout W P N1 k).Pamp i t ≤
        Real.exp (W.Ghi + ε) * N P N1 i ^ (-(7 / 8 : ℝ)) := by
      rw [← genC_rpow_eq]
      refine hPcap.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) ?_)
      exact (Real.rpow_pos_of_pos hNpos _).le
    refine ⟨hpol, hbranch, hzl1.trans hl1, hl2.trans hzl2, by linarith, by linarith, ?_,
      (le_of_lt hchart).trans hz2a, (le_of_lt hchart).trans hz2b, hΘ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hVI.1 t htW
    · rw [habs]; exact hcap
    · rw [habs]
      unfold thetaStar thetaStarExp
      rw [show (-(7 / 8) : ℝ) = -(7 / 8 : ℝ) from rfl]
      exact hcap.trans (mul_le_mul_of_nonneg_right hCTheta hN0)
    · exact fun hr ↦ ramp_eq_one_of_le hP N1 k _ hi (hGam i hi him) hr
    · intro hta
      obtain ⟨-, hA⟩ := hafter hta
      have hNb : 0 ≤ N P N1 i ^ beta := (Real.rpow_pos_of_pos hNpos _).le
      have h1ε : 1 - ε ≤ 1 - L.kZetaLen * εs := by linarith
      exact ⟨(mul_le_mul_of_nonneg_right hcA hNb).trans hA,
        (mul_le_mul_of_nonneg_right h1ε hNb).trans hA⟩
    · intro htI
      rcases Nat.lt_or_ge i j with hlt | hge
      · exfalso
        have hch : ∀ n, 1 ≤ n → n < j + 1 + 1 →
            (Protocol.readout W P N1 k).tIn n < (Protocol.readout W P N1 k).tIn (n + 1) := by grind
        obtain ⟨-, h2, h3, h4⟩ := hchain (i + 1) (by omega) (by omega)
        have hmono : (Protocol.readout W P N1 k).tIn (i + 2) ≤
            (Protocol.readout W P N1 k).tIn (j + 1) := by
          rcases Nat.lt_or_ge (i + 2) (j + 1) with h | h
          · exact (UpToGlue.tIn_lt_tIn_of_chain hch (i + 2) (j + 1) (by omega) h (by omega)).le
          · rw [show i + 2 = j + 1 by omega]
        linarith [htI.2, ht.1]
      · rcases Nat.lt_or_ge j i with hlt' | hge'
        · exfalso
          have : i = j + 1 := by omega
          subst this
          linarith [htI.1, ht.2]
        · have : i = j := le_antisymm hge' hge
          subst this
          exact (hI.1 t htI).2.2.2.2.1
    · intro htb
      rcases Nat.lt_or_ge j i with hlt' | hge'
      · exfalso
        have : i = j + 1 := by omega
        subst this
        linarith [ht.2]
      · exact ((hII.2.1 i hi (by omega)).2 t htW).2.2.2.2.2.2.2.1
  rcases UpToGlue.plantedBefore_tB_cases H hnew hpb with hold | rfl
  · obtain ⟨hs, hts⟩ := hprev i hi hold
    refine ⟨hs, fun t ht ↦ ?_⟩
    rcases lt_or_ge t ((Protocol.readout W P N1 k).tIn (j + 1)) with h | h
    · exact hts t ⟨ht.1, h⟩
    · exact hbody t ⟨h, ht.2⟩
  · exact ⟨hstatic, fun t ht ↦ hbody t ht⟩

end GenUpToWc
end StageAux
end Skeleton
end AffineCore
