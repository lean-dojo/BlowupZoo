/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The sign of the landing function at the largest kick

We connect the steer model `steerSystemOf` of Lemma 4.14 with the landing function of a stage. The
model's end time, clock, normalised kick `mu` and normalised slope `v` are identified with the
protocol: on the family readout with kick `l`, the model's end is the stage end `tb`, `v` at that
end is `sigma j` times the slope of the newest layer divided by `N chi1`, and the largest kick
`lamMax` has `mu = cLam`.

`landing_max_nonneg` is the second half of the `signs` leaf of the stage schema: if the model at
`lamMax` satisfies its hypotheses and models ending at `mu = cLam` end with `v < 0`, then the
landing function is nonnegative at `lamMax`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace LandingSigns

open AffineCore.StageAnalysis

/-- The steer model of layer `m` ends at clock time `1 + 1/Lam`. -/
private theorem signs_steerEnd_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) :
    (steerSystemOf P N1 k S m lam t').steerEnd = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹ := rfl

/-- The clock time of the observation time `t'` in the steer model is `Gam (t' - tOne)`. -/
private theorem signs_tauEnd_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) :
    (steerSystemOf P N1 k S m lam t').tauEnd = S.Gam P N1 k m * (t' - S.tOne m) := rfl

/-- The normalised kick of the steer model is `muSteer`, the kick divided by `Lam` times the sine of
the tilt. -/
private theorem signs_mu_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (lam t' : ℝ) :
    (steerSystemOf P N1 k S m lam t').mu = muSteer P N1 k S m lam := rfl

/-- The slope variable of the steer model is the normalised slope `vsh` at the corresponding
time. -/
private theorem signs_v_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (lam t' τ : ℝ) :
    (steerSystemOf P N1 k S m lam t').v τ = vsh P N1 S m (steerTime P N1 k S m τ) := rfl

/-- For `m ≥ 2` with nonzero log gain and tilt, the largest kick `lamMax` has normalised kick
`cLam`. -/
private theorem signs_muSteer_lamMax (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    {m : ℕ} (hm : 2 ≤ m) (hL : logGain P N1 k m ≠ 0) (hs : Real.sin (S.sTilt P N1 k m) ≠ 0) :
    muSteer P N1 k S m (S.lamMax P N1 k m) = P.cLam := by
  have h1 : ¬ m ≤ 1 := by omega
  have hmax : S.lamMax P N1 k m = P.cLam * logGain P N1 k m * Real.sin (S.sTilt P N1 k m) := by
    change steerRange P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1)) = _
    unfold steerRange
    rw [ite_eq_right h1]
    rfl
  have hLam : SkeletonReadout.Lam P N1 k m = logGain P N1 k m := by
    change steerRate P m (logGain P N1 k m) = _
    unfold steerRate
    rw [ite_eq_right h1]
  unfold muSteer sinTilt
  rw [hmax, hLam]
  field_simp

section Family

open Protocol

/-- On the family readout, the end of the steer model corresponds to the stage end `tb`. -/
private theorem signs_steerTime_steerEnd (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (l l' t' : ℝ) :
    steerTime P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1)
        (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1) l' t').steerEnd =
      (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
  rw [signs_steerEnd_eq]
  unfold steerTime
  have hG : (familyReadout W P N1 k (j + 1) l).Gam P N1 k (j + 1) =
      (Readout.inputs (protocolData W.CS P N1 k) j).Gam :=
    ReadoutDict.readout_Gam_succ W P N1 k j
  have hΛ : SkeletonReadout.Lam P N1 k (j + 1) =
      (Readout.inputs (protocolData W.CS P N1 k) j).Lam :=
    ReadoutDict.readout_Lam_succ W P N1 k j
  have h1 : (familyReadout W P N1 k (j + 1) l).tOne (j + 1) =
      (Readout.stageSetup (protocolData W.CS P N1 k) j).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th :=
    Bridge.readout_tOne_succ W P N1 k j
  rw [hG, hΛ, h1]
  change _ = (Readout.stageSetup (protocolData W.CS P N1 k) j).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.steerLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam
  have hs : (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.steerLen =
      1 + 1 / (Readout.inputs (protocolData W.CS P N1 k) j).Lam :=
    ReadoutDict.inputs_steerLen W P N1 k j
  rw [hs, one_div]
  rfl

/-- Observed at `tb`, the steer model has run to its end: `tauEnd = steerEnd`. -/
private theorem signs_tauEnd_steerEnd (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (l l' : ℝ) (hΓ : (readout W P N1 k).Gam P N1 k (j + 1) ≠ 0) :
    (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1) l'
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).tauEnd =
      (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1) l'
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).steerEnd := by
  rw [signs_tauEnd_eq, signs_steerEnd_eq]
  have h := signs_steerTime_steerEnd W P N1 k j l l' 0
  rw [signs_steerEnd_eq] at h
  unfold steerTime at h
  rw [← h]
  have hG : (familyReadout W P N1 k (j + 1) l).Gam P N1 k (j + 1) =
      (readout W P N1 k).Gam P N1 k (j + 1) := rfl
  rw [hG]
  field_simp
  ring

/-- At the end of the steer, the model's slope variable is `sigma j` times the slope of the newest
layer of the run with kick `l`, divided by `N` and `chi1`. -/
private theorem signs_v_steerEnd (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (l : ℝ)
    (htw : (Readout.stageSetup (protocolData W.CS P N1 k) j).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) :
    (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1) l
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).v
      (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1) l
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).steerEnd =
      (readout W P N1 k).sigma j *
          Readings.slope ((Readout.stageSetup (protocolData W.CS P N1 k) j).family
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l
            ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)) (Fin.last j) /
        (N P N1 (j + 1) * chiOne (familyReadout W P N1 k (j + 1) l) (j + 1)) := by
  rw [signs_v_eq, signs_steerTime_steerEnd]
  unfold vsh SkeletonReadout.slope Readings.slope
  have hw : Readout.tIn (protocolData W.CS P N1 k) j ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤ Readout.tB (protocolData W.CS P N1 k) j :=
    ⟨htw, le_rfl⟩
  have hΘ := Bridge.familyReadout_Theta_eq W P N1 k l hw (Fin.last j)
  have hΩ := Bridge.familyReadout_Omega_eq W P N1 k l hw (Fin.last j)
  rw [Fin.val_last] at hΘ hΩ
  rw [hΘ, hΩ, Nat.add_sub_cancel]
  rfl

/-- For `j ≥ 1`, the steer model at the kick `lamMax` has normalised kick `cLam`. -/
private theorem signs_mu_lamMax (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) (l t' : ℝ) (hL : logGain P N1 k (j + 1) ≠ 0)
    (hs : Real.sin ((readout W P N1 k).sTilt P N1 k (j + 1)) ≠ 0) :
    (steerSystemOf P N1 k (familyReadout W P N1 k (j + 1) l) (j + 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax t').mu = P.cLam := by
  rw [signs_mu_eq]
  have h : (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax =
      (familyReadout W P N1 k (j + 1) l).lamMax P N1 k (j + 1) :=
    (ReadoutDict.readout_lamMax_succ W P N1 k j).symm
  rw [h]
  exact signs_muSteer_lamMax P N1 k _ (by omega) hL hs

/-- For a later stage with positive rates and scales, the stage times are ordered
`tin ≤ ta ≤ t1 ≤ tb`. -/
theorem signs_window_order (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) (hCS : 1 < W.CS) (hσ : 0 < (readout W P N1 k).sigma (j - 1))
    (hG' : 0 < (readout W P N1 k).Gam P N1 k (j + 1))
    (hΛ' : 0 < SkeletonReadout.Lam P N1 k (j + 1)) :
    (Readout.stageSetup (protocolData W.CS P N1 k) j).tin ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) j).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) j).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th := by
  have hG : 0 < (Readout.inputs (protocolData W.CS P N1 k) j).Gam := by
    rw [← Skeleton.ReadoutDict.readout_Gam_succ]; exact hG'
  have hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) j).Lam := hΛ'
  have hh : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) j).horizon := by
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change 0 ≤ (if j + 1 ≤ 1 then _ else W.CS / (readout W P N1 k).sigma (j - 1))
    rw [ite_eq_right (by omega)]
    exact (div_pos (by linarith) hσ).le
  have hb : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) j).blendLen /
      (Readout.inputs (protocolData W.CS P N1 k) j).Gam := by
    rw [Skeleton.ReadoutDict.inputs_blendLen]; exact (div_pos one_pos hG).le
  have hs : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) j).steerLen /
      (Readout.inputs (protocolData W.CS P N1 k) j).Gam := by
    rw [Skeleton.ReadoutDict.inputs_steerLen]
    exact (div_pos (by have := one_div_pos.2 hΛ; linarith) hG).le
  obtain ⟨h1, h2, h3⟩ := Bridge.tIn_le_tB (protocolData W.CS P N1 k) j hh hb hs
  obtain ⟨e0, e1, e2, e3, -⟩ := Bridge.stage_times_eq (protocolData W.CS P N1 k) j
  rw [e0, e1] at h1; rw [e1, e2] at h2; rw [e2, e3] at h3
  exact ⟨h1, h2, h3⟩

/-- For an admissible design and `N1 ≥ 1`, every frequency of the tower is positive. -/
theorem signs_N_pos {P : DesignParams} {N1 : ℝ} (hP : P.Admissible) (hN1 : 1 ≤ N1) (m : ℕ) :
    0 < N P N1 m :=
  lt_of_lt_of_le one_pos (ScheduleAux.one_le_N P N1 (ScheduleAux.one_le_N0 P hP.one_le_A0) hN1 m)

/-- The target amplitude of a stage with positive frequency is positive. -/
theorem signs_target_pos (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (hN : 0 < N P N1 (j + 1)) :
    0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.target := by
  change 0 < (Readout.inputs (protocolData W.CS P N1 k) j).target
  rw [ReadoutDict.inputs_eq_scheduleOf]
  exact Real.rpow_pos_of_pos hN _

/-- The kick range of stage `j` is the readout value `lamMax` of layer `j + 1`. -/
theorem signs_lamMax_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax =
      (readout W P N1 k).lamMax P N1 k (j + 1) :=
  (ReadoutDict.readout_lamMax_succ W P N1 k j).symm

/-- If `σ s / (N χ) < 0` with `σ, N, χ > 0`, then `s < 0`. -/
private theorem signs_neg_of_div_neg {σ s N χ : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hχ : 0 < χ)
    (h : σ * s / (N * χ) < 0) : s < 0 := by
  by_contra hs
  have h1 : 0 ≤ σ * s := mul_nonneg hσ.le (not_lt.1 hs)
  have h2 : 0 ≤ σ * s / (N * χ) := div_nonneg h1 (mul_pos hN hχ).le
  exact absurd h (not_lt.2 h2)

/-- Steer data with tolerance `δ < 1` have a positive covector length `chi1`. -/
theorem signs_chi1_pos {M : SteerSystem} {δ : ℝ} (hδ : δ < 1) (h : M.SteerData δ) :
    0 < M.chi1 := by
  have h1 := (abs_sub_le_iff.1 h.2.1).2
  linarith

/-- At the largest kick `lamMax` the landing function of a later stage is nonnegative, given the
model hypotheses there, a negative `Theta` at `tb`, and the end-sign property of models with
`mu = cLam`. -/
theorem landing_max_nonneg (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    {δ : ℝ} (hj : 1 ≤ j) (hσ : 0 < (readout W P N1 k).sigma j) (hN : 0 < N P N1 (j + 1))
    (hΓ : (readout W P N1 k).Gam P N1 k (j + 1) ≠ 0) (hL : logGain P N1 k (j + 1) ≠ 0)
    (hs : Real.sin ((readout W P N1 k).sTilt P N1 k (j + 1)) ≠ 0)
    (hχ₁ : 0 < chiOne (familyReadout W P N1 k (j + 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax) (j + 1))
    (htw : (Readout.stageSetup (protocolData W.CS P N1 k) j).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
    (hΘ : ((Readout.stageSetup (protocolData W.CS P N1 k) j).family (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).Theta (Fin.last j) < 0)
    (hModel : (steerSystemOf P N1 k
      (familyReadout W P N1 k (j + 1) (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax)
      (j + 1) (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)).ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ)
    (hEnd : ∀ M : SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ → M.tauEnd = M.steerEnd →
      (M.mu = 0 → 0 < M.v M.steerEnd) ∧ (M.mu = P.cLam → M.v M.steerEnd < 0)) :
    0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) j).landing (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax := by
  have hτ := signs_tauEnd_steerEnd W P N1 k j
    (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax
    (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax hΓ
  have hμ := signs_mu_lamMax W P N1 k hj
    (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.lamMax
    ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) hL hs
  have hv := (hEnd _ hModel hτ).2 hμ
  rw [signs_v_steerEnd W P N1 k j _ htw] at hv
  exact (landing_nonneg_iff (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th _ _ hΘ).2
    (signs_neg_of_div_neg hσ hN hχ₁ hv).le

end Family

end LandingSigns
end StageAux
end Skeleton
end AffineCore
