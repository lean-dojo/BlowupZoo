/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Propagator

import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
public import AffineCore.Skeleton.Framework.StageAux.SteerCharts
public import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Rate of the tilt of the previous layer during the blend

During the blend the stirring control switches from the feedback of the previous layer to that of
the new one, so the previous layer, landed with zero tilt, starts to tilt again. Its tilt moves at
the rate `-(control) - SigmaIdx prev`, and `rate_le_named` bounds that rate by
`phiPrevAlphaB |tilt| + phiPrevForcingB` in the assumed blend bands. This is the hypothesis `hrate`
of `BlendParentSharp.omegaPrev_sharp_of_rate`, and `BlendParentSharp.PhiSharp` is built from
`phiPrevForcingB`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BlendTiltPrevRate

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
    BoxesGeneric BlendRates

/-- A single strain term `w Ω ⟨ehat_k, ehat_i⟩ ⟨ehat_k^⊥, ehat_i⟩` with `|w| ≤ 1` is at most
`|Ω|`. -/
private theorem abs_term_le {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m) {w Ω : ℝ}
    (hw : |w| ≤ 1) :
    |w * Ω * (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
        inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i))| ≤ |Ω| := by
  have hk : ‖Readings.ehat P x k‖ ≤ 1 := RecoverG.Mat2.norm_unitVec_le _
  have hi : ‖Readings.ehat P x i‖ ≤ 1 := RecoverG.Mat2.norm_unitVec_le _
  have h11 : ‖Readings.ehat P x k‖ * ‖Readings.ehat P x i‖ ≤ 1 * 1 :=
    mul_le_mul hk hi (norm_nonneg _) zero_le_one
  have h1 : |inner ℝ (Readings.ehat P x k) (Readings.ehat P x i)| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [one_mul] at h11; exact h11)
  have h2 : |inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [Mat2.norm_perp_eq]
    rw [one_mul] at h11; exact h11
  rw [abs_mul, abs_mul, abs_mul]
  have h0 : 0 ≤ |Ω| := abs_nonneg _
  calc |w| * |Ω| * (|inner ℝ (Readings.ehat P x k) (Readings.ehat P x i)| *
        |inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)|) ≤ 1 * |Ω| * (1 * 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw h0) (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = |Ω| := by ring

/-- An old vorticity in its assumed blend band `[omOldLoA σ, omOldHiA σ]` has
`|Ω| ≤ omOldAbsB σ`. -/
private theorem abs_Omega_old_le {c : BlendBoxConsts} {σ Ω : ℝ} (hσ : 0 ≤ σ)
    (h : c.carried.omOldLoA * σ ≤ Ω ∧ Ω ≤ c.carried.omOldHiA * σ) : |Ω| ≤ omOldAbsB c * σ := by
  unfold omOldAbsB
  rw [abs_le]
  constructor
  · have h1 : -(max |c.carried.omOldLoA| |c.carried.omOldHiA|) ≤ c.carried.omOldLoA := by grind
    calc -(max |c.carried.omOldLoA| |c.carried.omOldHiA| * σ) =
        -(max |c.carried.omOldLoA| |c.carried.omOldHiA|) * σ := by ring
      _ ≤ c.carried.omOldLoA * σ := mul_le_mul_of_nonneg_right h1 hσ
      _ ≤ Ω := h.1
  · have h2 : c.carried.omOldHiA ≤ max |c.carried.omOldLoA| |c.carried.omOldHiA| :=
      (le_abs_self _).trans (le_max_right _ _)
    exact h.2.trans (mul_le_mul_of_nonneg_right h2 hσ)

/-- In the assumed blend bands, the strain sum of the layers below the previous one, as seen by any
layer, is at most `rhoPrevRateB`. -/
theorem abs_oldSum_le {P : DesignParams} (hP : P.Admissible) {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) (t : ℝ) (i : Fin (j + 1))
    {x : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed x) :
    |∑ q : Fin (j + 1), if q < prevIdx j then
        Readings.ramp (protocolData W.CS P N1 k).pr.eta
            (setupAt (protocolData W.CS P N1 k) j).P t q *
          x.Omega q *
          (inner ℝ (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x q)
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x i) *
            inner ℝ (Mat2.perp (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x q))
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x i))
        else 0| ≤ rhoPrevRateB c (protocolData W.CS P N1 k) j := by
  unfold rhoPrevRateB
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  by_cases hq : q < prevIdx j
  · rw [ite_eq_left hq, ite_eq_left hq]
    have hq2 : q.val + 2 ≤ j := by
      have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    have hw : |Readings.ramp (protocolData W.CS P N1 k).pr.eta
        (setupAt (protocolData W.CS P N1 k) j).P t q| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP
        ((setupAt (protocolData W.CS P N1 k) j).P.Gam q *
          (t - (setupAt (protocolData W.CS P N1 k) j).P.tin q))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    refine (abs_term_le _ x q i hw).trans ?_
    have hb := bound_of_inAssumed_blend hA
      (spec_OmegaOld_mem_blend c (protocolData W.CS P N1 k) j ⟨q.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hqq : (⟨q.val, by omega⟩ : Fin (j + 1)) = q := Fin.eta q _
    rw [hqq] at hb
    exact abs_Omega_old_le (hσ q.val hq2) hb
  · rw [ite_eq_right hq, ite_eq_right hq, abs_zero]

/-- For `j ≥ 1` the angle from the previous layer to the top layer is the relative tilt of the top
layer. -/
theorem thetaIdx_prev_last {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1)) (x : StageState (j + 1)) :
    OldStrainState.thetaIdx P x (prevIdx j) (Fin.last j) = varthetaIdx P x (Fin.last j) := by
  unfold OldStrainState.thetaIdx varthetaIdx BoxesGrowth.tiltChart tiltIdx Readings.ehat
  rw [dite_eq_right (by simp; omega)]
  rfl

/-- If `|u| ≤ Φ ≤ π/2` then `cos Φ ≤ cos u`. -/
private theorem cos_floor {u Φ : ℝ} (hu : |u| ≤ Φ) (hΦ : Φ ≤ Real.pi / 2) :
    Real.cos Φ ≤ Real.cos u := by
  rw [← Real.cos_abs u]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos]) hu

/-- If `|u| ≤ Φ < π/2` then `|tan u| ≤ |u| / cos Φ`. -/
private theorem abs_tan_le {u Φ : ℝ} (hu : |u| ≤ Φ) (hΦ : Φ < Real.pi / 2) :
    |Real.tan u| ≤ |u| / Real.cos Φ := by
  have hΦ0 : 0 ≤ Φ := (abs_nonneg u).trans hu
  have hcΦ : 0 < Real.cos Φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΦ⟩
  have hcu : Real.cos Φ ≤ Real.cos u := cos_floor hu hΦ.le
  have hcu0 : 0 < Real.cos u := hcΦ.trans_le hcu
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcu0]
  calc |Real.sin u| / Real.cos u ≤ |u| / Real.cos u :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_abs) hcu0.le
    _ ≤ |u| / Real.cos Φ := div_le_div_of_nonneg_left (abs_nonneg u) hcΦ hcu

/-- In the assumed blend bands, the angle from an older layer `k` to the previous layer is
nonnegative and at most `oldTiltSumB k`. -/
theorem thetaIdx_prev_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (k : Fin (j + 1))
    (hk : k ≤ prevIdx j) :
    0 ≤ OldStrainState.thetaIdx (setupAt pd j).P y k (prevIdx j) ∧
      |OldStrainState.thetaIdx (setupAt pd j).P y k (prevIdx j)| ≤
          BlendRates.oldTiltSumB c pd j k := by
  set P := (setupAt pd j).P
  have hwin : ∀ l : Fin (j + 1), k < l → l ≤ prevIdx j →
      0 ≤ BoxesGrowth.relTilt P y l ∧
        BoxesGrowth.relTilt P y l ≤ c.carried.vthOldHiA * tiltScaleAt pd l := by
    intro l hkl hlp
    have hl0 : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) hkl
    have hlj : l.val < j := by
      have := hlp; simp only [Fin.le_def, prevIdx] at this; omega
    have hmem := spec_varthetaAll_mem_blend c pd j ⟨l.val, hlj⟩
    have hb2 := bound_of_inAssumed_blend hass hmem
    have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
    simp only [specVarthetaAll, hcast] at hb2
    rw [SteerCharts.relTilt_eq_varthetaIdx P y l hl0]
    exact ⟨le_trans (mul_nonneg hlo (hsc l.val (by omega))) hb2.1, hb2.2⟩
  exact OldStrainState.abs_thetaIdx_le P y k (prevIdx j) hk
    (hi := fun l ↦ c.carried.vthOldHiA * tiltScaleAt pd l) hwin

/-- For an admissible design the blend weight `omega1` and `1 - omega1` have absolute value at most
one. -/
private theorem omega_bounds {P : DesignParams} (hP : P.Admissible) (c : StageClock)
    (F : StageFrozen) (t : ℝ) : |1 - StageField.omega1 ⟨P.eta, P.eta2⟩ c F t| ≤ 1 ∧
    |StageField.omega1 ⟨P.eta, P.eta2⟩ c F t| ≤ 1 := by
  unfold StageField.omega1
  obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP (c.Gam * (t - F.ta))
  constructor
  · rw [abs_le]; constructor <;> [skip; skip] <;> simp only [sub_sub_cancel] <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- The old-strain sums in the previous-tilt rate: in the assumed blend bands, with the relative
tilt of the top layer at most `V`, `|strainE1| ≤ V E1s` and `|strainE2| ≤ E2s`. -/
private theorem rate_le_strain {P : DesignParams} (hP : P.Admissible) {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hcb : SteerCharts.BlendChartBudgetA c (protocolData W.CS P N1 k) j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) (t : ℝ) {V : ℝ}
    {y : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed y)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (Fin.last j)| ≤ V)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1) :
    |OldStrainBlend.strainE1 (protocolData W.CS P N1 k).pr.eta
        (setupAt (protocolData W.CS P N1 k) j).P t y (prevIdx j) (Fin.last j)| ≤
      V * ∑ q : Fin (j + 1), (if q < prevIdx j then
        omOldAbsB c * sigAt (protocolData W.CS P N1 k) q.val *
          ((BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q + V) +
            BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q) else 0) ∧
    |OldStrainBlend.strainE2 (protocolData W.CS P N1 k).pr.eta
        (setupAt (protocolData W.CS P N1 k) j).P t y (prevIdx j) (Fin.last j)| ≤
      ∑ q : Fin (j + 1), (if q < prevIdx j then
        omOldAbsB c * sigAt (protocolData W.CS P N1 k) q.val *
          (BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q + V) else 0) := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set E1s := ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB c * sigAt pd q.val *
      ((BlendRates.oldTiltSumB c pd j q + V) + BlendRates.oldTiltSumB c pd j q) else 0) with hE1s
  set E2s := ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB c * sigAt pd q.val *
      (BlendRates.oldTiltSumB c pd j q + V) else 0) with hE2s
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hθpt : |OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j)| ≤ V := by
    rw [thetaIdx_prev_last hj]; exact hV
  have hΘp : ∀ q : Fin (j + 1), q < prevIdx j →
      |OldStrainState.thetaIdx Pl y q (prevIdx j)| ≤ BlendRates.oldTiltSumB c pd j q := fun q hq ↦
    (thetaIdx_prev_le hcb.vthOldLo_nonneg hcb.scale_nonneg hA q hq.le).2
  have hΘt : ∀ q : Fin (j + 1), q < prevIdx j →
      |OldStrainState.thetaIdx Pl y q (Fin.last j)| ≤ BlendRates.oldTiltSumB c pd j q + V := by
    intro q hq
    rw [← OldStrainState.thetaIdx_add Pl y q (prevIdx j) (Fin.last j)]
    exact (abs_add_le _ _).trans (add_le_add (hΘp q hq) hθpt)
  have hWb : ∀ q : Fin (j + 1), q < prevIdx j → |Readings.ramp pd.pr.eta Pl t q| ≤ 1 := by
    intro q _
    unfold Readings.ramp
    obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP (Pl.Gam q * (t - Pl.tin q))
    exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
  have hBq : ∀ q : Fin (j + 1), q < prevIdx j → |y.Omega q| ≤ omOldAbsB c * sigAt pd q.val := by
    intro q hq
    have hq2 : q.val + 2 ≤ j := by
      have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    have hb := bound_of_inAssumed_blend hA (spec_OmegaOld_mem_blend c pd j ⟨q.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hqq : (⟨q.val, by omega⟩ : Fin (j + 1)) = q := Fin.eta q _
    rw [hqq] at hb
    exact abs_Omega_old_le (hσ q.val hq2) hb
  have hE1 : |OldStrainBlend.strainE1 pd.pr.eta Pl t y (prevIdx j) (Fin.last j)| ≤ V * E1s := by
    have h := OldStrainBlend.abs_strainE1_le pd.pr.eta Pl t y (p := prevIdx j) (i := Fin.last j)
      (Wb := fun _ ↦ 1) (B := fun q ↦ omOldAbsB c * sigAt pd q.val)
      (Θi := fun q ↦ BlendRates.oldTiltSumB c pd j q + V)
        (Θp := fun q ↦ BlendRates.oldTiltSumB c pd j q)
      (hch _) (hch _) (fun q _ ↦ hch q) hWb hBq hΘt hΘp
    refine h.trans ?_
    have hsum0 : 0 ≤ ∑ q : Fin (j + 1),
        (if q < prevIdx j then (1 : ℝ) * (omOldAbsB c * sigAt pd q.val) *
        ((BlendRates.oldTiltSumB c pd j q + V) + BlendRates.oldTiltSumB c pd j q) else 0) := by
      refine Finset.sum_nonneg fun q _ ↦ ?_
      split_ifs with hq
      · have hq2 : q.val + 2 ≤ j := by
          have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
        have hT0 := (abs_nonneg _).trans (hΘp q hq)
        exact mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (omOldAbsB_nonneg c) (hσ q.val hq2)))
            (by linarith)
      · exact le_rfl
    have hE1s' : (∑ q : Fin (j + 1),
        (if q < prevIdx j then (1 : ℝ) * (omOldAbsB c * sigAt pd q.val) *
        ((BlendRates.oldTiltSumB c pd j q + V) + BlendRates.oldTiltSumB c pd j q) else 0)) =
          E1s := by
      rw [hE1s]; refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> ring
    rw [hE1s'] at hsum0 ⊢
    exact mul_le_mul_of_nonneg_right hθpt hsum0
  have hE2 : |OldStrainBlend.strainE2 pd.pr.eta Pl t y (prevIdx j) (Fin.last j)| ≤ E2s := by
    have h := OldStrainBlend.abs_strainE2_le pd.pr.eta Pl t y (p := prevIdx j) (i := Fin.last j)
      (Wb := fun _ ↦ 1) (B := fun q ↦ omOldAbsB c * sigAt pd q.val)
      (Θi := fun q ↦ BlendRates.oldTiltSumB c pd j q + V) (hch _) (fun q _ ↦ hch q) hWb hBq hΘt
    refine h.trans (le_of_eq ?_)
    rw [hE2s]; refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> ring
  exact ⟨hE1, hE2⟩

/-- In the assumed blend bands, with the relative tilt of the top layer at most `V` and
`phiPrevA s + V < π/2`, the rate `-(control) - SigmaIdx prev` of the previous tilt is bounded by an
explicit expression in `|tilt|`, the old strain sums and `V`. -/
theorem rate_le {P : DesignParams} (hP : P.Admissible) {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hcb : SteerCharts.BlendChartBudgetA c (protocolData W.CS P N1 k) j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) (t : ℝ) {V : ℝ}
    {y : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed y)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (Fin.last j)| ≤ V)
    (hΦT_lt : c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j + V < Real.pi / 2)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1) :
    |-(StageField.control (protocolData W.CS P N1 k).pr (setupAt (protocolData W.CS P N1 k) j).P
          (setupAt (protocolData W.CS P N1 k) j).clock
          ((setupAt (protocolData W.CS P N1 k) j).frozenWith (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0 0 0) t y) -
        Readings.SigmaIdx (protocolData W.CS P N1 k).pr.eta
          (setupAt (protocolData W.CS P N1 k) j).P t y
          (prevIdx j)| ≤
      (c.omPrevA * sigAt (protocolData W.CS P N1 k) (j - 1) * V /
            Real.cos (c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j + V) +
          rhoPrevRateB c (protocolData W.CS P N1 k) j /
            Real.cos (c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j)) *
        |tiltIdx (setupAt (protocolData W.CS P N1 k) j).P y (prevIdx j)| +
      (V * ∑ q : Fin (j + 1), (if q <
            prevIdx j then omOldAbsB c * sigAt (protocolData W.CS P N1 k) q.val *
            ((BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q + V) +
              BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q) else 0) +
        (∑ q : Fin (j + 1), (if q <
            prevIdx j then omOldAbsB c * sigAt (protocolData W.CS P N1 k) q.val *
            (BlendRates.oldTiltSumB c (protocolData W.CS P N1 k) j q + V) else 0)) *
          ((c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j + V) /
            Real.cos (c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j + V))) := by
  obtain ⟨hE1, hE2⟩ := rate_le_strain hP c j hj hcb hσ t hA hV hch
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set ΦT := c.phiPrevA * tiltScaleAt pd j + V with hΦT
  set ΦP := c.phiPrevA * tiltScaleAt pd j with hΦP
  set E1s := ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB c * sigAt pd q.val *
      ((BlendRates.oldTiltSumB c pd j q + V) + BlendRates.oldTiltSumB c pd j q) else 0) with hE1s
  set E2s := ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB c * sigAt pd q.val *
      (BlendRates.oldTiltSumB c pd j q + V) else 0) with hE2s
  have hprev_eq : (⟨j - 1, by omega⟩ : Fin (j + 1)) = prevIdx j := rfl
  have hφP : |BoxesGrowth.tiltChart Pl y (prevIdx j)| ≤ ΦP := by
    have hb := bound_of_inAssumed_blend hA (spec_phiPrevB_mem c pd j)
    simp only [specPhiPrevB] at hb
    exact abs_le.2 hb
  have hφT : |BoxesGrowth.tiltChart Pl y (Fin.last j)| ≤ ΦT := by
    have hsplit : BoxesGrowth.tiltChart Pl y (Fin.last j) =
        BoxesGrowth.tiltChart Pl y (prevIdx j) + varthetaIdx Pl y (Fin.last j) := by
      rw [← thetaIdx_prev_last hj Pl y]; unfold OldStrainState.thetaIdx; ring
    rw [hsplit, hΦT, hΦP]
    exact (abs_add_le _ _).trans (add_le_add hφP hV)
  have hΦP_lt : ΦP < Real.pi / 2 := by
    have h := hcb.tilt_lt (prevIdx j) le_rfl
    have h0 : BlendRates.oldTiltSumB c pd j (prevIdx j) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h; exact h
  have hcT : 0 < Real.cos ΦT :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_nonneg _).trans hφT], hΦT_lt⟩
  have hcP : 0 < Real.cos ΦP :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_nonneg _).trans hφP], hΦP_lt⟩
  have hcosT : Real.cos ΦT ≤ Real.cos (BoxesGrowth.tiltChart Pl y (Fin.last j)) :=
    cos_floor hφT hΦT_lt.le
  have hcosP : Real.cos ΦP ≤ Real.cos (BoxesGrowth.tiltChart Pl y (prevIdx j)) :=
    cos_floor hφP hΦP_lt.le
  have hcosT0 : 0 < Real.cos (BoxesGrowth.tiltChart Pl y (Fin.last j)) := hcT.trans_le hcosT
  have hcosP0 : 0 < Real.cos (BoxesGrowth.tiltChart Pl y (prevIdx j)) := hcP.trans_le hcosP
  have hreg := OldStrainBlend.tiltPrev_rate_regroup hj pd.pr Pl (setupAt pd j).clock
    ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) rfl rfl t y hch hcosT0.ne'
      (by rw [hprev_eq]; exact hcosP0.ne')
  rw [hprev_eq] at hreg
  rw [hreg]
  obtain ⟨hw1, hw0⟩ :=
    omega_bounds hP (setupAt pd j).clock ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t
  have hpr : pd.pr = ⟨P.eta, P.eta2⟩ := rfl
  rw [← hpr] at hw1 hw0
  have hrampP : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| ≤ 1 := by
    unfold Readings.ramp
    obtain ⟨h0, h1⟩ :=
      RecoverGParentCore.eta_mem_unit hP (Pl.Gam (prevIdx j) * (t - Pl.tin (prevIdx j)))
    exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
  have hΩ : |y.Omega (prevIdx j)| ≤ c.omPrevA * sigAt pd (j - 1) := by
    have hb := bound_of_inAssumed_blend hA (spec_OmegaPrevB_mem c pd j)
    simp only [specOmegaPrevB] at hb
    exact abs_le.2 ⟨by linarith [hb.1], hb.2⟩
  have hΩ0 : 0 ≤ c.omPrevA * sigAt pd (j - 1) := (abs_nonneg _).trans hΩ
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hθpt : |OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j)| ≤ V := by
    rw [thetaIdx_prev_last hj]; exact hV
  have hE2s0 : 0 ≤ E2s := (abs_nonneg _).trans hE2
  have hρs : |OldStrainBlend.rhoSum pd.pr.eta Pl t y (prevIdx j)| ≤ rhoPrevRateB c pd j := by
    unfold OldStrainBlend.rhoSum
    exact abs_oldSum_le hP c j hσ t (prevIdx j) hA
  have htanT : |Real.tan (BoxesGrowth.tiltChart Pl y (Fin.last j))| ≤ ΦT / Real.cos ΦT :=
    (abs_tan_le hφT hΦT_lt).trans (div_le_div_of_nonneg_right hφT hcT.le)
  have htanP : |Real.tan (BoxesGrowth.tiltChart Pl y (prevIdx j))| ≤
      |tiltIdx Pl y (prevIdx j)| / Real.cos ΦP := abs_tan_le hφP hΦP_lt
  have hsinP : |Real.sin (BoxesGrowth.tiltChart Pl y (prevIdx j))| ≤ |tiltIdx Pl y (prevIdx j)| :=
    Real.abs_sin_le_abs
  have hsinθ : |Real.sin (OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j))| ≤ V :=
    Real.abs_sin_le_abs.trans hθpt
  have hT1 :
      |-((1 - StageField.omega1 pd.pr (setupAt pd j).clock
        ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t) *
        (Readings.ramp pd.pr.eta Pl t (prevIdx j) * y.Omega (prevIdx j)) *
        (Real.sin (OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j)) /
          Real.cos (BoxesGrowth.tiltChart Pl y (Fin.last j))) *
        Real.sin (BoxesGrowth.tiltChart Pl y (prevIdx j)))| ≤
      c.omPrevA * sigAt pd (j - 1) * V / Real.cos ΦT * |tiltIdx Pl y (prevIdx j)| := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hcosT0]
    have h1 : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |y.Omega (prevIdx j)| ≤
        1 * (c.omPrevA * sigAt pd (j - 1)) :=
      mul_le_mul hrampP hΩ (abs_nonneg _) zero_le_one
    have h2 : |Real.sin (OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j))| /
        Real.cos (BoxesGrowth.tiltChart Pl y (Fin.last j)) ≤ V / Real.cos ΦT :=
      (div_le_div_of_nonneg_right hsinθ hcosT0.le).trans (div_le_div_of_nonneg_left hV0 hcT hcosT)
    calc |1 - StageField.omega1 pd.pr (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t| *
          (|Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |y.Omega (prevIdx j)|) *
          (|Real.sin (OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j))| /
            Real.cos (BoxesGrowth.tiltChart Pl y (Fin.last j))) *
          |Real.sin (BoxesGrowth.tiltChart Pl y (prevIdx j))|
        ≤ 1 * (1 * (c.omPrevA * sigAt pd (j - 1))) * (V / Real.cos ΦT) *
              |tiltIdx Pl y (prevIdx j)| :=
          mul_le_mul
              (mul_le_mul (mul_le_mul hw1 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
            h2 (div_nonneg (abs_nonneg _) hcosT0.le) (by positivity)) hsinP (abs_nonneg _)
              (by positivity)
      _ = c.omPrevA * sigAt pd (j - 1) * V / Real.cos ΦT * |tiltIdx Pl y (prevIdx j)| := by ring
  have hT2 : |(1 - StageField.omega1 pd.pr (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t) *
        OldStrainBlend.strainE1 pd.pr.eta Pl t y (prevIdx j) (Fin.last j)| ≤ V * E1s := by
    rw [abs_mul]
    calc _ ≤ 1 * (V * E1s) := mul_le_mul hw1 hE1 (abs_nonneg _) zero_le_one
      _ = V * E1s := one_mul _
  have hT3 : |(1 - StageField.omega1 pd.pr (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t) *
        (-OldStrainBlend.strainE2 pd.pr.eta Pl t y (prevIdx j) (Fin.last j)) *
        Real.tan (BoxesGrowth.tiltChart Pl y (Fin.last j))| ≤ E2s * (ΦT / Real.cos ΦT) := by
    rw [abs_mul, abs_mul, abs_neg]
    calc _ ≤ 1 * E2s * (ΦT / Real.cos ΦT) :=
          mul_le_mul (mul_le_mul hw1 hE2 (abs_nonneg _) zero_le_one) htanT (abs_nonneg _)
            (by positivity)
      _ = E2s * (ΦT / Real.cos ΦT) := by ring
  have hT4 : |(1 - (1 - StageField.omega1 pd.pr (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t)) *
        (-OldStrainBlend.rhoSum pd.pr.eta Pl t y (prevIdx j)) *
        Real.tan (BoxesGrowth.tiltChart Pl y (prevIdx j))| ≤
      rhoPrevRateB c pd j / Real.cos ΦP * |tiltIdx Pl y (prevIdx j)| := by
    rw [sub_sub_cancel, abs_mul, abs_mul, abs_neg]
    have hR0 : 0 ≤ rhoPrevRateB c pd j := (abs_nonneg _).trans hρs
    calc _ ≤ 1 * rhoPrevRateB c pd j * (|tiltIdx Pl y (prevIdx j)| / Real.cos ΦP) :=
          mul_le_mul (mul_le_mul hw0 hρs (abs_nonneg _) zero_le_one) htanP (abs_nonneg _)
            (by positivity)
      _ = rhoPrevRateB c pd j / Real.cos ΦP * |tiltIdx Pl y (prevIdx j)| := by
          field_simp
  have h23 := (abs_sub _ _).trans (add_le_add hT2 hT3)
  have h234 := (abs_sub _ _).trans (add_le_add h23 hT4)
  have hsum := (abs_add_le _ _).trans (add_le_add hT1 h234)
  refine hsum.trans (le_of_eq ?_)
  ring

/-- The coefficient of `|tilt|` in the rate bound for the previous tilt in the blend. -/
@[expose] def phiPrevAlphaB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  cB.omPrevA * sigAt pd (j - 1) * BlendCaps.vthTopCap cG cB pd j /
      Real.cos (cB.phiPrevA * tiltScaleAt pd j + BlendCaps.vthTopCap cG cB pd j) +
    rhoPrevRateB cB pd j / Real.cos (cB.phiPrevA * tiltScaleAt pd j)

/-- The forcing term of the rate bound for the previous tilt in the blend. -/
@[expose] def phiPrevForcingB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  BlendCaps.vthTopCap cG cB pd j *
      (∑ q : Fin (j + 1), (if q < prevIdx j then
        omOldAbsB cB * sigAt pd q.val *
          ((BlendRates.oldTiltSumB cB pd j q + BlendCaps.vthTopCap cG cB pd j) +
            BlendRates.oldTiltSumB cB pd j q)
        else 0)) +
    (∑ q : Fin (j + 1), (if q < prevIdx j then
        omOldAbsB cB * sigAt pd q.val *
            (BlendRates.oldTiltSumB cB pd j q + BlendCaps.vthTopCap cG cB pd j) else 0)) *
      ((cB.phiPrevA * tiltScaleAt pd j + BlendCaps.vthTopCap cG cB pd j) /
        Real.cos (cB.phiPrevA * tiltScaleAt pd j + BlendCaps.vthTopCap cG cB pd j))

/-- `phiPrevAlphaB` is nonnegative under the blend bands and `phiPrevA s + vthTopCap < π/2`. -/
theorem phiPrevAlphaB_nonneg {P : DesignParams} {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ}
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ)
    (hcb : SteerCharts.BlendChartBudgetA cB (protocolData W.CS P N1 k) j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j)
    (hcone : cB.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j +
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j <
      Real.pi / 2) :
    0 ≤ phiPrevAlphaB cG cB (protocolData W.CS P N1 k) j := by
  set pd := protocolData W.CS P N1 k
  have hΩ0 : 0 ≤ cB.omPrevA * sigAt pd (j - 1) := by
    have hb := bound_of_inAssumed_blend hA (spec_OmegaPrevB_mem cB pd j)
    simp only [specOmegaPrevB] at hb
    linarith [hb.1, hb.2]
  have hV0 : 0 ≤ BlendCaps.vthTopCap cG cB pd j := (abs_nonneg _).trans hV
  have hΦP0 : 0 ≤ cB.phiPrevA * tiltScaleAt pd j := by
    have hb := bound_of_inAssumed_blend hA (spec_phiPrevB_mem cB pd j)
    simp only [specPhiPrevB] at hb
    linarith [hb.1, hb.2]
  have hcT : 0 < Real.cos (cB.phiPrevA * tiltScaleAt pd j + BlendCaps.vthTopCap cG cB pd j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcone⟩
  have hcP : 0 < Real.cos (cB.phiPrevA * tiltScaleAt pd j) := by
    have h := hcb.tilt_lt (prevIdx j) le_rfl
    have h0 : BlendRates.oldTiltSumB cB pd j (prevIdx j) = 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [h0, add_zero] at h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  have hR0 : 0 ≤ rhoPrevRateB cB pd j := rhoPrevRateB_nonneg cB pd j hσ
  unfold phiPrevAlphaB
  exact add_nonneg (div_nonneg (mul_nonneg hΩ0 hV0) hcT.le) (div_nonneg hR0 hcP.le)

/-- `phiPrevForcingB` is nonnegative under the blend bands and `phiPrevA s + vthTopCap < π/2`. -/
theorem phiPrevForcingB_nonneg {P : DesignParams} {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ}
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hcb : SteerCharts.BlendChartBudgetA cB (protocolData W.CS P N1 k) j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j)
    (hcone : cB.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j +
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j <
      Real.pi / 2) :
    0 ≤ phiPrevForcingB cG cB (protocolData W.CS P N1 k) j := by
  set pd := protocolData W.CS P N1 k
  set V := BlendCaps.vthTopCap cG cB pd j
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  have hΦP0 : 0 ≤ cB.phiPrevA * tiltScaleAt pd j := by
    have hb := bound_of_inAssumed_blend hA (spec_phiPrevB_mem cB pd j)
    simp only [specPhiPrevB] at hb
    linarith [hb.1, hb.2]
  have hΦT0 : 0 ≤ cB.phiPrevA * tiltScaleAt pd j + V := add_nonneg hΦP0 hV0
  have hcT : 0 < Real.cos (cB.phiPrevA * tiltScaleAt pd j + V) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcone⟩
  have hT0 : ∀ q : Fin (j + 1), q < prevIdx j → 0 ≤ BlendRates.oldTiltSumB cB pd j q :=
    fun q hq ↦ (abs_nonneg _).trans
      (thetaIdx_prev_le hcb.vthOldLo_nonneg hcb.scale_nonneg hA q hq.le).2
  have hsum1 : 0 ≤ ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB cB * sigAt pd q.val *
      ((BlendRates.oldTiltSumB cB pd j q + V) + BlendRates.oldTiltSumB cB pd j q) else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · have hq2 : q.val + 2 ≤ j := by
        have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
      exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg cB) (hσ q.val hq2)) (by linarith [hT0 q hq])
    · exact le_rfl
  have hsum2 : 0 ≤ ∑ q : Fin (j + 1), (if q < prevIdx j then omOldAbsB cB * sigAt pd q.val *
      (BlendRates.oldTiltSumB cB pd j q + V) else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · have hq2 : q.val + 2 ≤ j := by
        have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
      exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg cB) (hσ q.val hq2)) (by linarith [hT0 q hq])
    · exact le_rfl
  unfold phiPrevForcingB
  exact add_nonneg (mul_nonneg hV0 hsum1) (mul_nonneg hsum2 (div_nonneg hΦT0 hcT.le))

/-- `rate_le` with `V = vthTopCap`, in the form `|-(control) - SigmaIdx prev| ≤ phiPrevAlphaB |tilt
prev| + phiPrevForcingB`. -/
theorem rate_le_named {P : DesignParams} (hP : P.Admissible) {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (cG : BoxesGrowth.GrowthBoxConsts) (c : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hcb : SteerCharts.BlendChartBudgetA c (protocolData W.CS P N1 k) j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) (t : ℝ)
    {y : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed y)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (Fin.last j)| ≤
      BlendCaps.vthTopCap cG c (protocolData W.CS P N1 k) j)
    (hΦT_lt : c.phiPrevA * tiltScaleAt (protocolData W.CS P N1 k) j +
      BlendCaps.vthTopCap cG c (protocolData W.CS P N1 k) j <
      Real.pi / 2)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1) :
    |-(StageField.control (protocolData W.CS P N1 k).pr (setupAt (protocolData W.CS P N1 k) j).P
          (setupAt (protocolData W.CS P N1 k) j).clock
          ((setupAt (protocolData W.CS P N1 k) j).frozenWith (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th 0 0 0) t y) -
        Readings.SigmaIdx (protocolData W.CS P N1 k).pr.eta
          (setupAt (protocolData W.CS P N1 k) j).P t y
          (prevIdx j)| ≤
      phiPrevAlphaB cG c (protocolData W.CS P N1 k) j *
          |tiltIdx (setupAt (protocolData W.CS P N1 k) j).P y (prevIdx j)| +
        phiPrevForcingB cG c (protocolData W.CS P N1 k) j := by
  unfold phiPrevAlphaB phiPrevForcingB
  exact rate_le hP c j hj hcb hσ t hA hV hΦT_lt hch

end AffineCore.Skeleton.StageAux.BlendTiltPrevRate

end
