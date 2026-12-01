/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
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
import Mathlib.Topology.Sheaves.Init

/-!
# Reading the landing on the readout

Facts used to read the landing of a later stage off the readout. At `tB` the readout flow map
inverse and tilt are those of the stage trajectory. The slope of the newest layer has the sign of
the normalised slope `vsh` of the steer model, and the end of the model's clock is `tB`. A
normalised kick `muSteer` in `[1/2 - K δ, vbar]` gives the kick window
`[(1/2 - kMu εs) L sin sTilt, vbar L sin sTilt]` (`lam_window_of_mu`, `lam_window_of_links`), and
the model links give opposite slope signs at the kicks `0` and `lamMax` (`slope_signs_of_links`).
-/

public section

noncomputable section

open Real Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RootRow

open Protocol Protocol.StageSetup

/-- At the end `tB` of stage `n`, the readout inverse flow map of layer `j + 1` is the transposed
inverse transpose of the trajectory's flow map. -/
theorem readout_Minv_at_tB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) n) = n + 1) (j : Fin (n + 1)) :
    (Protocol.readout W P N1 k).Minv (j.val + 1) (Readout.tB (protocolData W.CS P N1 k) n) =
      Mat2.transpose (Mat2.cotrans
        (((Readout.stageOut (protocolData W.CS P N1 k) n).traj
          (Readout.tB (protocolData W.CS P N1 k) n)).M j)) := by
  change Mat2.transpose (Mat2.cotrans (Protocol.layerWith _ 0 0 (j.val + 1) _).M) = _
  rw [Protocol.layerWith_plain _ 0 (j.val + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    Bridge.layer_at_tB _ hidx j]
  rfl

/-- At `tB`, the readout tilt of layer `j + 1` is the arcsine of the horizontal unit covector of the
trajectory. -/
theorem readout_phi_at_tB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tB (protocolData W.CS P N1 k) n) = n + 1) (j : Fin (n + 1)) :
    (Protocol.readout W P N1 k).phi (j.val + 1) (Readout.tB (protocolData W.CS P N1 k) n) =
      Real.arcsin ((Readings.ehat (Readout.stageOut (protocolData W.CS P N1 k) n).P
        ((Readout.stageOut (protocolData W.CS P N1 k) n).traj
          (Readout.tB (protocolData W.CS P N1 k) n)) j) 0) := by
  have hz := Bridge.readout_zeta_at_tB W P N1 k hidx j
  obtain ⟨jv, hj⟩ := j
  change Real.arcsin ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith _ 0 0 (jv + 1) _).M
      (Protocol.pCovNo (protocolData W.CS P N1 k) (jv + 1)))) 0) = _
  unfold Readings.ehat
  rw [← hz]
  rfl

/-- A positive normalised slope `vsh` gives a positive slope. -/
private theorem slope_pos_of_vsh_pos {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} (hσ : 0 < S.sigma (m - 1)) (hN : 0 < N P N1 m) (hχ : 0 < StageAnalysis.chiOne S m)
    (h : 0 < StageAnalysis.vsh P N1 S m t) : 0 < S.slope m t := by
  unfold StageAnalysis.vsh at h
  have hden : 0 < N P N1 m * StageAnalysis.chiOne S m := mul_pos hN hχ
  have h2 : 0 < S.sigma (m - 1) * S.slope m t := by
    rcases div_pos_iff.1 h with ⟨hnum, _⟩ | ⟨_, hbad⟩
    · exact hnum
    · exact absurd hbad (not_lt.2 hden.le)
  exact (mul_pos_iff_of_pos_left hσ).1 h2

/-- A negative normalised slope `vsh` gives a negative slope. -/
private theorem slope_neg_of_vsh_neg {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} (hσ : 0 < S.sigma (m - 1)) (hN : 0 < N P N1 m) (hχ : 0 < StageAnalysis.chiOne S m)
    (h : StageAnalysis.vsh P N1 S m t < 0) : S.slope m t < 0 := by
  unfold StageAnalysis.vsh at h
  have hden : 0 < N P N1 m * StageAnalysis.chiOne S m := mul_pos hN hχ
  have h2 : S.sigma (m - 1) * S.slope m t < 0 := by
    rcases div_neg_iff.1 h with ⟨_, hbad⟩ | ⟨hnum, _⟩
    · exact absurd hbad (not_lt.2 hden.le)
    · exact hnum
  by_contra hcon
  have : 0 ≤ S.sigma (m - 1) * S.slope m t := mul_nonneg hσ.le (not_lt.1 hcon)
  linarith

/-- A normalised kick in `[1/2 - K δ, vbar]` with `K δ ≤ kMu εs` puts the kick in
`[(1/2 - kMu εs) L sin sTilt, vbar L sin sTilt]`. -/
private theorem lam_window_of_mu {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (hm : 2 ≤ m) {lam K δ kMu εs vbar : ℝ}
    (hpos : 0 < SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m))
    (hmu : 1 / 2 - K * δ ≤ StageAnalysis.muSteer P N1 k S m lam ∧ StageAnalysis.muSteer P N1 k
        S m lam ≤ vbar)
    (hdom : K * δ ≤ kMu * εs) :
    (1 / 2 - kMu * εs) * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) ≤ lam ∧
      lam ≤ vbar * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) := by
  have hLam : SkeletonReadout.Lam P N1 k m = SkeletonReadout.L P N1 k m := by
    change steerRate P m (logGain P N1 k m) = logGain P N1 k m
    exact ScheduleAux.steerRate_eq P m hm _
  unfold StageAnalysis.muSteer StageAnalysis.sinTilt at hmu
  rw [hLam] at hmu
  obtain ⟨hlo, hhi⟩ := hmu
  rw [le_div_iff₀ hpos] at hlo
  rw [div_le_iff₀ hpos] at hhi
  constructor
  · have : (1 / 2 - kMu * εs) * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) ≤
        (1 / 2 - K * δ) * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    linarith
  · exact hhi

/-- On the family readout, the end `1 + 1/Lam` of the steer clock is the stage end `tB`. -/
theorem family_steerTime_end (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) :
    StageAnalysis.steerTime P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      (1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹) = (Readout.tB (protocolData W.CS P N1 k) n) := by
  obtain ⟨-, -, -, hT1, -, -, hσ⟩ := Protocol.familyReadout_times W P N1 k (n + 1) lam
  unfold StageAnalysis.steerTime
  have hG : (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) =
      (Readout.inputs (protocolData W.CS P N1 k) n).Gam := by
    unfold SkeletonReadout.Gam
    rw [hσ]
    exact ReadoutDict.readout_Gam_succ W P N1 k n
  rw [hT1, Bridge.readout_tOne_succ, hG, ReadoutDict.readout_Lam_succ,
    (Bridge.stage_times_eq (protocolData W.CS P N1 k) n).2.2.1,
      (Bridge.stage_times_eq (protocolData W.CS P N1 k) n).2.2.2.1]
  show (Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th +
      (1 + ((Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Lam)⁻¹) /
      (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam =
    (Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th +
      (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen /
      (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam
  rw [show (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen =
      (Readout.inputs (protocolData W.CS P N1 k) n).steerLen from rfl, ReadoutDict.inputs_steerLen,
    inv_eq_one_div]
  rfl

/-- From the model links at the landing root, the kick lies in
`[(1/2 - kMu εs) L sin sTilt, vbar L sin sTilt]`. -/
theorem lam_window_of_links {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S R : SkeletonReadout} {m : ℕ}
    (hm : 2 ≤ m) (hσ : R.sigma = S.sigma) {lam K δ₀ B εs vbar kMu : ℝ}
    (hrow : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : StageAnalysis.SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
      (1 / 2 - K * δ ≤ M.v 1 ∧ M.v 1 ≤ vbar) ∧
      M.mu = M.v 1 - (∫ τ in (1 : ℝ)..M.steerEnd, M.ksteer τ * M.v τ ^ 2) ∧
      (1 / 2 - K * δ ≤ M.mu ∧ M.mu ≤ vbar))
    (hdom : K * B ≤ kMu) (hsmall : B * εs ≤ δ₀) (hεs : 0 < εs) (hB : 0 < B)
    (hMH : (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).ModelHyp
        (⟨P.eta, P.eta2⟩ : SteerProfiles)
      P.cLam (B * εs))
    (htau : (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).tauEnd =
      (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).steerEnd)
    (hv0 : (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).v
      (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).steerEnd = 0)
    (hpos : 0 < SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) :
    (1 / 2 - kMu * εs) * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) ≤ lam ∧
      lam ≤ vbar * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) := by
  obtain ⟨-, -, hmu⟩ := hrow (B * εs) (by positivity) hsmall _ hMH htau hv0
  have hmuS : (StageAnalysis.steerSystemOf P N1 k R m lam (S.tB m)).mu =
      StageAnalysis.muSteer P N1 k S m lam := by
    change StageAnalysis.muSteer P N1 k R m lam = _
    unfold StageAnalysis.muSteer StageAnalysis.sinTilt SkeletonReadout.sTilt
    rw [hσ]
  rw [hmuS] at hmu
  refine lam_window_of_mu hm hpos hmu ?_
  calc K * (B * εs) = K * B * εs := by ring
    _ ≤ kMu * εs := mul_le_mul_of_nonneg_right hdom hεs.le

/-- From the model links, the slope of the newest layer at `tB` is positive with kick `0` and
negative with kick `lamMax`. -/
theorem slope_signs_of_links {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S R0 RM : SkeletonReadout}
    {m : ℕ} {lamMax K δ₀ B εs vbar : ℝ}
    (hrow : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : StageAnalysis.SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        M.tauEnd = M.steerEnd →
      (M.mu = 0 → 1 / 2 - K * δ ≤ M.v M.steerEnd ∧ 0 < M.v M.steerEnd) ∧
      (M.mu = P.cLam → M.v M.steerEnd ≤ vbar - P.cLam + K * δ ∧ M.v M.steerEnd < 0))
    (hsmall : B * εs ≤ δ₀) (hεs : 0 < εs) (hB : 0 < B)
    (hMH0 : (StageAnalysis.steerSystemOf P N1 k R0 m 0 (S.tB m)).ModelHyp
        (⟨P.eta, P.eta2⟩ : SteerProfiles)
      P.cLam (B * εs))
    (htau0 : (StageAnalysis.steerSystemOf P N1 k R0 m 0 (S.tB m)).tauEnd =
      (StageAnalysis.steerSystemOf P N1 k R0 m 0 (S.tB m)).steerEnd)
    (htime0 : StageAnalysis.steerTime P N1 k R0 m (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) = S.tB m)
    (hMHM : (StageAnalysis.steerSystemOf P N1 k RM m lamMax (S.tB m)).ModelHyp
      (⟨P.eta, P.eta2⟩ : SteerProfiles)
      P.cLam (B * εs))
    (htauM : (StageAnalysis.steerSystemOf P N1 k RM m lamMax (S.tB m)).tauEnd =
      (StageAnalysis.steerSystemOf P N1 k RM m lamMax (S.tB m)).steerEnd)
    (htimeM : StageAnalysis.steerTime P N1 k RM m (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) = S.tB m)
    (hmuM : StageAnalysis.muSteer P N1 k RM m lamMax = P.cLam)
    (hσ0 : 0 < R0.sigma (m - 1)) (hσM : 0 < RM.sigma (m - 1)) (hN : 0 < N P N1 m)
    (hχ0 : 0 < StageAnalysis.chiOne R0 m) (hχM : 0 < StageAnalysis.chiOne RM m) :
    0 < R0.slope m (S.tB m) ∧ RM.slope m (S.tB m) < 0 := by
  have h0 := (hrow (B * εs) (by positivity) hsmall _ hMH0 htau0).1
    (show StageAnalysis.muSteer P N1 k R0 m 0 = 0 by unfold StageAnalysis.muSteer; exact zero_div _)
  have hM := (hrow (B * εs) (by positivity) hsmall _ hMHM htauM).2 hmuM
  have e0 : (StageAnalysis.steerSystemOf P N1 k R0 m 0 (S.tB m)).v
      (StageAnalysis.steerSystemOf P N1 k R0 m 0 (S.tB m)).steerEnd = StageAnalysis.vsh P N1 R0
          m (S.tB m) := by
    change StageAnalysis.vsh P N1 R0 m
        (StageAnalysis.steerTime P N1 k R0 m (1 + (SkeletonReadout.Lam P N1 k m)⁻¹)) = _
    rw [htime0]
  have eM : (StageAnalysis.steerSystemOf P N1 k RM m lamMax (S.tB m)).v
      (StageAnalysis.steerSystemOf P N1 k RM m lamMax (S.tB m)).steerEnd =
        StageAnalysis.vsh P N1 RM m (S.tB m) := by
    change StageAnalysis.vsh P N1 RM m
        (StageAnalysis.steerTime P N1 k RM m (1 + (SkeletonReadout.Lam P N1 k m)⁻¹)) = _
    rw [htimeM]
  rw [e0] at h0
  rw [eM] at hM
  exact ⟨slope_pos_of_vsh_pos hσ0 hN hχ0 h0.2, slope_neg_of_vsh_neg hσM hN hχM hM.2⟩

end RootRow
end StageAux
end Skeleton
end AffineCore
