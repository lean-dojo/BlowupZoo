/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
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
# The old strain during the steer

We bound, inside the assumed steer boxes of a later stage, the quantities through which the older
layers act on the two newest ones: the older vorticities (`abs_OmegaOld_le`), the relative tilts
(`relTilt_window`, `relTilt_window_all`), the rotation sum on the layer below the newest
(`abs_rhoRate_prev_le`), the error term `oldE2` of the steer (`abs_oldE2_le`), the older gradient
amplitudes and the log rate of `Pamp` of the layer below the newest (`abs_logPRate_prev_le`). The
bounds are explicit sums of box constants and scales `sigAt`, `tiltScaleAt`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace OldStrainSteer

open BoxesGeneric OldStrainState Protocol Protocol.StageSetup

/-- The larger absolute value of the two edges of the assumed band for the older vorticities. -/
@[expose] def omOldMax (c : CarriedConsts) : ℝ := max |c.omOldLoA| |c.omOldHiA|

/-- `omOldMax` is nonnegative. -/
theorem omOldMax_nonneg (c : CarriedConsts) : 0 ≤ omOldMax c :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- In the assumed steer boxes, the vorticity of each older layer `i` is at most
`omOldMax · |sigAt i|`. -/
theorem abs_OmegaOld_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hA : (steerBoxes c pd j).InAssumed y) (i : Fin (j - 1)) :
    |y.Omega ⟨i.val, by omega⟩| ≤ omOldMax c.carried * |sigAt pd i| := by
  have hb := bound_of_inAssumed_steer hA (spec_OmegaOld_mem_steer c pd j i)
  simp only [spec_OmegaOld] at hb
  rw [abs_le]
  have h1 : |c.carried.omOldLoA * sigAt pd i| ≤ omOldMax c.carried * |sigAt pd i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h2 : |c.carried.omOldHiA * sigAt pd i| ≤ omOldMax c.carried * |sigAt pd i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  constructor
  · linarith [hb.1, neg_abs_le (c.carried.omOldLoA * sigAt pd i)]
  · linarith [hb.2, le_abs_self (c.carried.omOldHiA * sigAt pd i)]

/-- In the assumed steer boxes, the relative tilt of each layer below the newest lies in its band
`[vthOldLoA, vthOldHiA]` times its tilt scale. -/
theorem relTilt_window {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hA : (steerBoxes c pd j).InAssumed y) (i : Fin j) :
    c.carried.vthOldLoA * tiltScaleAt pd i ≤ BoxesGrowth.relTilt (setupAt pd j).P y i.castSucc ∧
      BoxesGrowth.relTilt (setupAt pd j).P y i.castSucc ≤
        c.carried.vthOldHiA * tiltScaleAt pd i := by
  have hb := bound_of_inAssumed_steer hA (spec_varthetaAll_mem_steer c pd j i)
  simp only [specVarthetaAll] at hb
  rwa [RecoverBPampBoxes.varthetaIdx_eq_relTilt] at hb

/-- The bound on the rotation sum on the layer below the newest: older vorticity bounds times the
sum of the tilt bands between each older layer and it. -/
@[expose] def rhoRatePrev (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k < prevIdx j then
    omOldMax c.carried * |sigAt pd k| *
      ∑ l : Fin (j + 1), (if k < l ∧ l ≤ prevIdx j then c.carried.vthOldHiA * tiltScaleAt pd l
        else 0)
    else 0

/-- In the assumed steer boxes, with upward covectors and ramps at most `1`, the rotation sum on the
layer below the newest is at most `rhoRatePrev`. -/
theorem abs_rhoRate_prev_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (eta : ℝ → ℝ) (t : ℝ)
    (hchart : ∀ k : Fin (j + 1), k ≤ prevIdx j → 0 < Readings.zeta (setupAt pd j).P y k 1)
    (hramp : ∀ k : Fin (j + 1), k < prevIdx j → |Readings.ramp eta (setupAt pd j).P t k| ≤ 1)
    (hvlo : 0 ≤ c.carried.vthOldLoA) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l) :
    |∑ k : Fin (j + 1), if k < prevIdx j then
        Readings.ramp eta (setupAt pd j).P t k * y.Omega k *
          (inner ℝ (Readings.ehat (setupAt pd j).P y k)
            (Readings.ehat (setupAt pd j).P y (prevIdx j)) *
            inner ℝ (Mat2.perp (Readings.ehat (setupAt pd j).P y k))
              (Readings.ehat (setupAt pd j).P y (prevIdx j)))
        else 0| ≤ rhoRatePrev c pd j := by
  have h := abs_rhoSum_le eta (setupAt pd j).P t y (prevIdx j)
    (Wb := fun _ ↦ 1) (B := fun k ↦ omOldMax c.carried * |sigAt pd k|)
    (Θ := fun k ↦ ∑ l : Fin (j + 1), (if k < l ∧ l ≤ prevIdx j then
      c.carried.vthOldHiA * tiltScaleAt pd l else 0))
    (hchart (prevIdx j) le_rfl) (fun k hk ↦ hchart k hk.le) hramp ?_ ?_
  · refine h.trans (le_of_eq ?_)
    unfold rhoRatePrev
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  · intro k hk
    have hkv : k.val < j - 1 := by
      have := hk; rw [Fin.lt_def] at this; simpa [prevIdx] using this
    have := abs_OmegaOld_le hA ⟨k.val, hkv⟩
    exact this
  · intro k hk
    refine (abs_thetaIdx_le (setupAt pd j).P y k (prevIdx j) hk.le fun l hkl hlp ↦ ?_).2
    have hlv : l.val < j := by
      rw [Fin.le_def] at hlp; simp [prevIdx] at hlp; omega
    have hw := relTilt_window hA ⟨l.val, hlv⟩
    have hcast : (⟨l.val, hlv⟩ : Fin j).castSucc = l := Fin.ext rfl
    rw [hcast] at hw
    exact ⟨le_trans (mul_nonneg hvlo (hs l.val hlv.le)) hw.1, hw.2⟩

/-- The upper band for the relative tilt of layer `l`: the top band for the newest layer and the old
band for the others, times the tilt scale. -/
@[expose] def relTiltHi (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (l : Fin (j + 1)) : ℝ :=
  if l.val = j then c.vthTopHiA * tiltScaleAt pd j else c.carried.vthOldHiA * tiltScaleAt pd l

/-- The bound on the error term `oldE2` during the steer: older vorticity bounds times the sum of
the upper tilt bands up to the newest layer. -/
@[expose] def E2hiSt (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k < prevIdx j then
    omOldMax c.carried * |sigAt pd k| *
      ∑ l : Fin (j + 1), (if k < l ∧ l ≤ Fin.last j then relTiltHi c pd j l else 0)
    else 0

/-- In the assumed steer boxes with nonnegative lower bands and scales, every relative tilt lies in
`[0, relTiltHi]`. -/
private theorem relTilt_window_all {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y)
    (hvlo : 0 ≤ c.carried.vthOldLoA) (hvtop : 0 ≤ c.vthTopLoA)
    (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (l : Fin (j + 1)) :
    0 ≤ BoxesGrowth.relTilt (setupAt pd j).P y l ∧
      BoxesGrowth.relTilt (setupAt pd j).P y l ≤ relTiltHi c pd j l := by
  unfold relTiltHi
  by_cases hl : l.val = j
  · rw [ite_eq_left hl]
    have htop : l = Fin.last j := Fin.ext (by simp [hl])
    subst htop
    have hw := SteerBoxesState.vartheta_box hj hA
    have hrel : SteerAlong.relTiltTop hj (setupAt pd j).P y =
        BoxesGrowth.relTilt (setupAt pd j).P y (Fin.last j) := by
      unfold SteerAlong.relTiltTop SteerAlong.tiltTop SteerAlong.tiltPrev BoxesGrowth.relTilt
        BoxesGrowth.tiltChart
      rw [dite_eq_right (by simp [Fin.val_last]; omega)]
      rfl
    rw [hrel] at hw
    exact ⟨le_trans (mul_nonneg hvtop (hs j le_rfl)) hw.1, hw.2⟩
  · rw [ite_eq_right hl]
    have hlv : l.val < j := by have := l.isLt; omega
    have hw := relTilt_window hA ⟨l.val, hlv⟩
    have hcast : (⟨l.val, hlv⟩ : Fin j).castSucc = l := Fin.ext rfl
    rw [hcast] at hw
    exact ⟨le_trans (mul_nonneg hvlo (hs l.val hlv.le)) hw.1, hw.2⟩

/-- With upward covectors, the steer error term `oldE2` is minus `strainE2` at the pivot below the
newest layer. -/
private theorem oldE2_eq_neg_strainE2 {j : ℕ} (eta : ℝ → ℝ) (P : Planting (j + 1)) (t : ℝ)
    (y : StageState (j + 1))
    (hchart : ∀ k : Fin (j + 1), k < prevIdx j → 0 < Readings.zeta P y k 1)
    (htop : 0 < Readings.zeta P y (Fin.last j) 1) :
    SteerAlong.oldE2 eta P t y = -OldStrainBlend.strainE2 eta P t y (prevIdx j) (Fin.last j) := by
  unfold SteerAlong.oldE2 OldStrainBlend.strainE2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : (k.val < j - 1) ↔ (k < prevIdx j) := by rfl
  by_cases hk : k < prevIdx j
  · rw [ite_eq_left (hiff.2 hk), ite_eq_left hk,
        inner_ehat_ehat P y k (Fin.last j) (hchart k hk) htop,
      inner_perp_ehat_ehat P y k (Fin.last j) (hchart k hk) htop]
    have hθ : SteerAlong.tiltTop P y - Real.arcsin (Readings.ehat P y k 0) =
        thetaIdx P y k (Fin.last j) := rfl
    rw [hθ]
    ring
  · rw [ite_eq_right (fun h ↦ hk (hiff.1 h)), ite_eq_right hk, neg_zero]

/-- In the assumed steer boxes, `|oldE2| ≤ E2hiSt`. -/
theorem abs_oldE2_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (eta : ℝ → ℝ) (t : ℝ)
    (hchart : ∀ k : Fin (j + 1), k < prevIdx j → 0 < Readings.zeta (setupAt pd j).P y k 1)
    (htop : 0 < Readings.zeta (setupAt pd j).P y (Fin.last j) 1)
    (hramp : ∀ k : Fin (j + 1), k < prevIdx j → |Readings.ramp eta (setupAt pd j).P t k| ≤ 1)
    (hvlo : 0 ≤ c.carried.vthOldLoA) (hvtop : 0 ≤ c.vthTopLoA)
    (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l) :
    |SteerAlong.oldE2 eta (setupAt pd j).P t y| ≤ E2hiSt c pd j := by
  rw [oldE2_eq_neg_strainE2 eta (setupAt pd j).P t y hchart htop, abs_neg]
  have h := OldStrainBlend.abs_strainE2_le eta (setupAt pd j).P t y (p := prevIdx j)
    (i := Fin.last j) (Wb := fun _ ↦ 1) (B := fun k ↦ omOldMax c.carried * |sigAt pd k|)
    (Θi := fun k ↦ ∑ l : Fin (j + 1), (if k < l ∧ l ≤ Fin.last j then relTiltHi c pd j l else 0))
    htop hchart hramp ?_ ?_
  · refine h.trans (le_of_eq ?_)
    unfold E2hiSt
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  · intro k hk
    have hkv : k.val < j - 1 := by
      have := hk; rw [Fin.lt_def] at this; simpa [prevIdx] using this
    exact abs_OmegaOld_le hA ⟨k.val, hkv⟩
  · intro k _
    exact (abs_thetaIdx_le (setupAt pd j).P y k (Fin.last j) (Fin.le_last k) fun l _ _ ↦
      relTilt_window_all hj hA hvlo hvtop hs l).2

/-- The larger absolute value of the edges of the band for the vorticity of the layer below the
newest. -/
@[expose] def omPrevMax (c : SteerBoxConsts) : ℝ := max |c.omPrevLoA| |c.omPrevHiA|

/-- The effective gradient on layer `i` is at most `|A0|` plus the sum of the ramped gradient
amplitudes of the layers below it. -/
private theorem abs_calGState_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) :
    |GrowthReadings.calGState eta P t y i| ≤
      |P.A0| + ∑ k : Fin m, if k <
          i then |Readings.ramp eta P t k| * |Readings.Aamp P y k| else 0 := by
  unfold GrowthReadings.calGState
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_one _)
    · rw [abs_zero]

/-- In the assumed steer boxes, each older gradient amplitude is at most
`(1 + |aOldTolA|) sigAt i ^ 2`. -/
private theorem abs_AampOld_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)}
    (hA : (steerBoxes c pd j).InAssumed y) (hσ : ∀ i : ℕ, i + 1 ≤ j → 0 < sigAt pd i)
    (i : Fin (j - 1)) :
    |Readings.Aamp (setupAt pd j).P y ⟨i.val, by omega⟩| ≤
      (1 + |c.carried.aOldTolA|) * sigAt pd i ^ 2 := by
  have hb := bound_of_inAssumed_steer hA (spec_AratioOld_mem_steer c pd j i)
  simp only [spec_AratioOld] at hb
  have hσ2 : 0 < sigAt pd i ^ 2 := pow_pos (hσ i (by have := i.isLt; omega)) 2
  obtain ⟨hlo, hhi⟩ := hb
  rw [le_div_iff₀ hσ2] at hlo
  rw [div_le_iff₀ hσ2] at hhi
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self c.carried.aOldTolA, neg_abs_le c.carried.aOldTolA]

/-- In the assumed steer boxes, the vorticity of the layer below the newest is at most
`omPrevMax · |sigAt (j - 1)|`. -/
private theorem abs_OmegaPrev_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) :
    |y.Omega (prevIdx j)| ≤ omPrevMax c * |sigAt pd (j - 1)| := by
  have hb := bound_of_inAssumed_steer hA (spec_OmegaPrevS_mem c pd j)
  simp only [specOmegaPrevS] at hb
  rw [abs_le]
  have h1 : |c.omPrevLoA * sigAt pd (j - 1)| ≤ omPrevMax c * |sigAt pd (j - 1)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h2 : |c.omPrevHiA * sigAt pd (j - 1)| ≤ omPrevMax c * |sigAt pd (j - 1)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  constructor
  · linarith [hb.1, neg_abs_le (c.omPrevLoA * sigAt pd (j - 1))]
  · linarith [hb.2, le_abs_self (c.omPrevHiA * sigAt pd (j - 1))]

/-- The bound on the log rate of `Pamp` of the layer below the newest, built from the gradient and
vorticity bounds and its own amplitude band. -/
@[expose] def logPRatePrev (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (A0 : ℝ) : ℝ :=
  (|A0| + ∑ k : Fin (j + 1), if k < prevIdx j then (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2
      else 0) *
    (omPrevMax c * |sigAt pd (j - 1)|) / ((1 - c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2)

/-- In the assumed steer boxes, the log rate `acoef · Omega / Theta` of the layer below the newest
is at most `logPRatePrev`. -/
theorem abs_logPRate_prev_le {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hj : 1 ≤ j) {y : StageState (j + 1)} (hA : (steerBoxes c pd j).InAssumed y) (eta : ℝ → ℝ)
    (t : ℝ)
    (hchart : ∀ k : Fin (j + 1), k ≤ prevIdx j → 0 < Readings.zeta (setupAt pd j).P y k 1)
    (hramp : ∀ k : Fin (j + 1), k < prevIdx j → |Readings.ramp eta (setupAt pd j).P t k| ≤ 1)
    (hσ : ∀ i : ℕ, i + 1 ≤ j → 0 < sigAt pd i) (htol : c.carried.aPrevTolA < 1)
    (hN : 0 < (setupAt pd j).P.Nlay (prevIdx j)) :
    |Readings.acoef eta (setupAt pd j).P t y (prevIdx j) * y.Omega (prevIdx j) /
        y.Theta (prevIdx j)| ≤ logPRatePrev c pd j (setupAt pd j).P.A0 := by
  set P := (setupAt pd j).P
  have hb6 := (SteerBoxesState.Aratio_box hA).1
  have hσ2 : 0 < sigAt pd (j - 1) ^ 2 := pow_pos (hσ (j - 1) (by omega)) 2
  rw [le_div_iff₀ hσ2] at hb6
  have hAfloor : (1 - c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 ≤ Readings.Aamp P y (prevIdx j) :=
    hb6
  have hden : 0 < (1 - c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 := mul_pos (by linarith) hσ2
  have hApos : 0 < Readings.Aamp P y (prevIdx j) := lt_of_lt_of_le hden hAfloor
  have hζ : 0 < ‖Readings.zeta P y (prevIdx j)‖ := by
    have h := hchart (prevIdx j) le_rfl
    exact norm_pos_iff.2 fun h0 ↦ by rw [h0] at h; exact lt_irrefl _ h
  have hacoef := GrowthReadings.acoef_eq_calGState_div eta P t y (prevIdx j)
    (hchart (prevIdx j) le_rfl) (fun k hk ↦ hchart k hk.le)
  have hΘ : y.Theta (prevIdx j) = -(Readings.Aamp P y (prevIdx j) /
      (P.Nlay (prevIdx j) * ‖Readings.zeta P y (prevIdx j)‖)) := by
    unfold Readings.Aamp Readings.Pamp
    field_simp
  have hexpr : Readings.acoef eta P t y (prevIdx j) * y.Omega (prevIdx j) / y.Theta (prevIdx j) =
      -(GrowthReadings.calGState eta P t y (prevIdx j) * y.Omega (prevIdx j) /
        Readings.Aamp P y (prevIdx j)) := by
    rw [hacoef, hΘ]
    field_simp
  rw [hexpr, abs_neg, abs_div, abs_mul, abs_of_pos hApos]
  have hG := abs_calGState_le eta P t y (prevIdx j)
  have hGle : |GrowthReadings.calGState eta P t y (prevIdx j)| ≤
      |P.A0| + ∑ k : Fin (j + 1), if k < prevIdx j then
        (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2 else 0 := by
    refine hG.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_))
    by_cases hk : k < prevIdx j
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hkv : k.val < j - 1 := by
        have := hk; rw [Fin.lt_def] at this; simpa [prevIdx] using this
      have hAk := abs_AampOld_le hA hσ ⟨k.val, hkv⟩
      exact (mul_le_mul (hramp k hk) hAk (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hΩ := abs_OmegaPrev_le hA
  have hnum0 : 0 ≤ |P.A0| + ∑ k : Fin (j + 1), if k < prevIdx j then
      (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2 else 0 :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ by positivity)
  unfold logPRatePrev
  rw [div_le_div_iff₀ hApos hden]
  have hprod : |GrowthReadings.calGState eta P t y (prevIdx j)| * |y.Omega (prevIdx j)| ≤
      (|P.A0| + ∑ k : Fin (j + 1), if k < prevIdx j then
        (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2 else 0) *
      (omPrevMax c * |sigAt pd (j - 1)|) :=
    mul_le_mul hGle hΩ (abs_nonneg _) hnum0
  have hrhs0 : 0 ≤ (|P.A0| + ∑ k : Fin (j + 1), if k < prevIdx j then
      (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2 else 0) * (omPrevMax c * |sigAt pd (j - 1)|) :=
    mul_nonneg hnum0 (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (abs_nonneg _))
  calc |GrowthReadings.calGState eta P t y (prevIdx j)| * |y.Omega (prevIdx j)| *
        ((1 - c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2)
      ≤ (|P.A0| + ∑ k : Fin (j + 1), if k < prevIdx j then
          (1 + |c.carried.aOldTolA|) * sigAt pd k ^ 2 else 0) *
        (omPrevMax c * |sigAt pd (j - 1)|) * Readings.Aamp P y (prevIdx j) :=
        mul_le_mul hprod hAfloor hden.le hrhs0

end OldStrainSteer
end StageAux
end Skeleton
end AffineCore
