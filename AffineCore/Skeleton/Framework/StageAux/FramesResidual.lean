/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun
import AffineCore.Skeleton.Framework.StageAux.FramesAlongStageControl
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems

public import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactGlue
public import AffineCore.Skeleton.Framework.StageAux.FramesAlongStage
public import AffineCore.Skeleton.Framework.StageAux.FramesFeedsGB
import AffineCore.Skeleton.Framework.StageAux.RecoverGBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.SteerSlopeAlong
import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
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
# Flow map caps on the steer, with the new layer done by cells

We prove the flow map caps on the steer of a generic stage for leaf data in standing. The older
layers use the segment factors of `FramesAlongStage` with the steer windows `zloS`, `zhiS` and
vorticity bounds `BS` (`frames_residual_of`). The new layer, whose flow map starts at the identity,
is handled through the frame coefficients of `FrameAlongRun`: `frameAlpha` moves at most at the rate
`cellCoef` on each phase (`cell_segment`, `cell_three_segments`), which gives the bound
`topCellBound` (`frames_top_cell_of`). `frames_residual_split_of` combines the two.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.FramesResidual

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Leaves
open AffineCore.Skeleton.StageAux.BoxesGeneric
open AffineCore.Skeleton.StageAux.RecoverSChiWGlue AffineCore.Skeleton.StageAux.FramesFeedsGB
open AffineCore.Skeleton.StageAux.RecoverSCompactGlue AffineCore.Skeleton.StageAux.FramesAlongStage
open BoussinesqBlowup

/-- Lower covector length on the steer: `lenLo` of `confine` for old layers, the hypothesis floor
shrunk by the `ρ` drift for the previous layer, and `lenLoA` for the new one. -/
@[expose] def zloS (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  if i.val + 1 < d.j then d.cS.conf.lenLo
  else if i.val + 1 = d.j then d.C.lenLo * Real.exp (-d.cS.carried.rhoDriftPrevA)
  else d.cS.lenLoA

/-- Upper covector length on the steer, built like `zloS`. -/
@[expose] def zhiS (d : LeafData) (i : Fin (d.j + 1)) : ℝ :=
  if i.val + 1 < d.j then d.cS.conf.lenHi
  else if i.val + 1 = d.j then d.C.lenHi * Real.exp d.cS.carried.rhoDriftPrevA
  else d.cS.lenHiA

/-- Vorticity bound for layer `k` on the steer: old layers through `omOldMax σ_k`, the previous
layer through its assumed band, and the new layer through the slope bound `S` times its amplitude
cap. -/
@[expose] def BS (d : LeafData) (S : ℝ) (k : Fin (d.j + 1)) : ℝ :=
  if k.val + 1 < d.j then OldStrainSteer.omOldMax d.cS.carried * |sigAt d.pd k|
  else if k.val + 1 = d.j then max |d.cS.omPrevLoA| |d.cS.omPrevHiA| * sigAt d.pd (d.j - 1)
  else S * (d.cS.pTopHiA * (Readout.stageSetup d.pd d.j).inp.target)

/-- For leaf data in standing, a steer run up to `c` with the new slope at most `S`, and caps that
dominate the segment factors, every flow map satisfies `‖M_i‖ ≤ cap i` and `det M_i = 1` on
`[t1, c]`. -/
private theorem frames_residual_of (d : LeafData) (hst : GenStanding d) (cap : Fin (d.j + 1) → ℝ)
    (OB : OldLenBudget d) (B : SteerCompactBudget d) (hP : GenPreSteerPath d)
    {l c : ℝ} (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    (hslope : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x s) (Fin.last d.j)| ≤ B.S)
    (hcap : ∀ i : Fin (d.j + 1),
      (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
          d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) *
        segFactor i (zloG d i) (zhiG d i) (BG d)
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin) *
        segFactor i (zloB d i) (zhiB d i) (BB d)
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) *
        segFactor i (zloS d i) (zhiS d i) (BS d B.S)
          (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ≤ cap i) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
      ‖(x t).M i‖ ≤ cap i ∧ Mat2.det ((x t).M i) = 1 := by
  have ⟨hx, h0x, hass⟩ := hR
  have ⟨hG, hgsol, hpre, hpsol, hB⟩ := hP
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hzb := RecoverGBudgetsOfStanding.zetaBudget_of_standing d hst
  have hBass := blendAssumed_along_preSteer_of_standing d hst hB
  have hassS : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      (steerBoxes d.cS d.pd d.j).InAssumed (x t) := fun t ht ↦ by
    have h := hass t ht
    rw [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
    exact h
  have hζS : ∀ i : Fin (d.j + 1), ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      zloS d i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ ≤ zhiS d i := by
    intro i s hs
    unfold zloS zhiS
    rcases Nat.lt_trichotomy (i.val + 1) d.j with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have h := oldLen_of d hst OB hP hc hR s hs i hlt
      exact ⟨h.1, h.2.1⟩
    · rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_right (by omega), ite_eq_left heq]
      have hi : i = BoxesGeneric.prevIdx d.j := Fin.ext (by change i.val = d.j - 1; omega)
      subst hi
      have hz : Readings.zeta (setupAt d.pd d.j).P (x s) (BoxesGeneric.prevIdx d.j) ≠ 0 :=
        Along.zeta_ne_zero_of_mem_Uopen hth.len (hx.mem s hs) _
      have hz0 := (zeta_prev_x0_pos d hst).ne'
      have hw := RecoverSCompactItems.zetaPrev_norm_window (hassS s hs) hz (norm_ne_zero_iff.1 hz0)
      have hpl := zeta_prev_x0_window d hst
      have he : 0 < Real.exp (-d.cS.carried.rhoDriftPrevA) := Real.exp_pos _
      have he' : 0 < Real.exp d.cS.carried.rhoDriftPrevA := Real.exp_pos _
      exact ⟨(mul_le_mul_of_nonneg_right hpl.1 he.le).trans hw.1,
        hw.2.trans (mul_le_mul_of_nonneg_right hpl.2 he'.le)⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have hi : i = Fin.last d.j := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst hi
      exact RecoverSCompactItems.zetaTop_norm_mem (hassS s hs)
  have hζloG : ∀ i, 0 < zloG d i := zloG_pos d hst
  have hζloB : ∀ i, 0 < zloB d i := fun i ↦ mul_pos (zloG_pos d hst i) (Real.exp_pos _)
  have hζloS : ∀ i, 0 < zloS d i := by
    intro i
    unfold zloS
    split_ifs with h1 h2
    · exact hst.thNonneg.len.trans_lt hst.boxFacts.insideS.len
    · exact mul_pos OB.lenLo_pos (Real.exp_pos _)
    · rw [hst.hcSeq]
      change (0 : ℝ) < 1 / 2
      norm_num
  have hBS0 : ∀ _ k : Fin (d.j + 1), 0 ≤ BS d B.S k := by
    intro _ k
    unfold BS
    split_ifs with h1 h2
    · exact mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _)
    · exact mul_nonneg (le_max_of_le_left (abs_nonneg _))
          (TrackLettersOfStanding.sigAt_prev_pos d hst).le
    · have hp : 0 ≤ d.cS.pTopHiA := by
        rw [hst.hcSeq]
        change 0 ≤ Real.exp (d.W.GallHi + steerPTopExp d.W) + 1
        positivity
      exact mul_nonneg B.S_nonneg (mul_nonneg hp B.target_pos.le)
  have hΩS := omega_bounds_steer d hst B hassS hslope
  exact frames_along_stage d hst cap hc hgsol hpre hpsol hx h0x hζloG hζloB hζloS
    (zeta_feed_growth d hst hzb hG hgsol)
    (zeta_feed_blend d hst hzb hζloG hG hgsol hpre hpsol hBass) hζS
    (fun _ ↦ BG d) (fun _ ↦ BB d) (fun _ ↦ BS d B.S)
    (fun _ k ↦ BG_nonneg d hst k) (fun _ k ↦ BB_nonneg d hst k) hBS0
    (omega_feed_growth d hst hG) (omega_feed_blend d hst hB)
    (fun i s hs k _ ↦ hΩS s hs k) hcap

/-- On one segment of a run with covector lengths at least `ζlo` and vorticities below bounded by
`B`, `frameAlpha` moves by at most `2 |frameBeta| cellCoef (t - a)`. -/
private theorem cell_segment {m : ℕ} {eta : ℝ → ℝ}
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta P (x s) i‖ ∧ ‖Readings.zeta P (x s) i‖ ≤ ζhi)
    (B : Fin m → ℝ) (hB : ∀ s ∈ Icc a b, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ B k)
    (η₀ : R2) {t : ℝ} (ht : t ∈ Icc a b) :
    FrameAlongRun.frameBeta P (x t) i η₀ = FrameAlongRun.frameBeta P (x a) i η₀ ∧
    |FrameAlongRun.frameAlpha P (x t) i η₀ - FrameAlongRun.frameAlpha P (x a) i η₀| ≤
      2 * |FrameAlongRun.frameBeta P (x a) i η₀| *
        ((((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) / ζlo ^ 2) *
          (t - a)) := by
  have hdet' : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0 := fun s hs ↦ by rw [hdet s hs]; norm_num
  have hζne : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0 := fun s hs ↦
    norm_pos_iff.1 (hζlo.trans_le (hζ s hs).1)
  refine ⟨FrameAlongRun.frameBeta_const hx i η₀ hdet' t ht, ?_⟩
  set c : ℝ := ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) / ζlo ^ 2 with hc
  have hxt := hx.mono le_rfl ht.2
  have h := FrameAlongRun.frameAlpha_increment hxt i η₀
    (fun s hs ↦ hdet' s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hζne s ⟨hs.1, hs.2.trans ht.2⟩) (hD.mono (Icc_subset_Icc_right ht.2))
    (g := fun _ ↦ c) intervalIntegrable_const (fun s hs ↦ ?_) (t := t) ⟨ht.1, le_rfl⟩
  · rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc |FrameAlongRun.frameAlpha P (x t) i η₀ - FrameAlongRun.frameAlpha P (x a) i η₀|
        ≤ 2 * |FrameAlongRun.frameBeta P (x a) i η₀| * ((t - a) * c) := h
      _ = 2 * |FrameAlongRun.frameBeta P (x a) i η₀| * (c * (t - a)) := by ring
  · have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hnum := (FrameAlongRun.opNorm_sym_Dbelow_le eta P s (x s) (u s (x s)) (i.val + 1)).trans
      (FrameAlongRun.shearMajorant_le_of_boxes heta01 P x (i.val + 1) s B (hB s hs'))
    have hsum0 : 0 ≤ (2 : ℝ)⁻¹ * ∑ k : Fin m, (if k.val + 1 < i.val + 1 then B k else 0) := by
      have : ∀ k : Fin m, 0 ≤ (if k.val + 1 < i.val + 1 then B k else 0) := fun k ↦ by grind
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ this k)
    have hz : ζlo ^ 2 ≤ ‖Readings.zeta P (x s) i‖ ^ 2 :=
      pow_le_pow_left₀ hζlo.le (hζ s hs').1 2
    rw [hc]
    exact div_le_div₀ hsum0 hnum (pow_pos hζlo 2) hz

/-- The rate `(1/2) Σ B / ζlo²` at which `frameAlpha` can move on a segment. -/
@[expose] def cellCoef {m : ℕ} (i : Fin m) (ζlo : ℝ) (B : Fin m → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) / ζlo ^ 2

/-- `cellCoef` is nonnegative for nonnegative `B`. -/
theorem cellCoef_nonneg {m : ℕ} (i : Fin m) (ζlo : ℝ) {B : Fin m → ℝ} (hB : ∀ k, 0 ≤ B k) :
    0 ≤ cellCoef i ζlo B := by
  unfold cellCoef
  refine div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)) (sq_nonneg _)
  split_ifs
  · exact hB k
  · exact le_rfl

/-- Across the growth, blend and steer, the flow map of a layer starting with norm at most `K0`
satisfies the cell bound `‖M_i‖ ≤ (K0 / ζloG + 2 K0 ζhiG Σ cellCoef · length) ζhiS + K0 ζhiG /
ζloS`. -/
private theorem cell_three_segments {m : ℕ} {eta : ℝ → ℝ}
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m}
    {uG uB uS : ℝ → StageState m → ℝ} {U : Set (StageState m)} {t0 ta t1 c : ℝ}
    (h0a : t0 ≤ ta) (ha1 : ta ≤ t1)
    {xG xB xS : ℝ → StageState m}
    (hxG : ODE.SolvesOn (StageField.fieldWith eta P uG) U t0 ta xG)
    (hxB : ODE.SolvesOn (StageField.fieldWith eta P uB) U ta t1 xB)
    (hxS : ODE.SolvesOn (StageField.fieldWith eta P uS) U t1 c xS)
    (hjoinB : xB ta = xG ta) (hjoinS : xS t1 = xB t1) (i : Fin m)
    (hdet0 : Mat2.det ((xG t0).M i) = 1) {K0 : ℝ} (hK0 : ‖(xG t0).M i‖ ≤ K0)
    (hDG : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (xG s) (uG s (xG s)) (i.val + 1))
      (Icc t0 ta))
    (hDB : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (xB s) (uB s (xB s)) (i.val + 1))
      (Icc ta t1))
    (hDS : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (xS s) (uS s (xS s)) (i.val + 1))
      (Icc t1 c))
    {ζloG ζhiG ζloB ζhiB ζloS ζhiS : ℝ} (hζloG : 0 < ζloG) (hζloB : 0 < ζloB) (hζloS : 0 < ζloS)
    (hζG : ∀ s ∈ Icc t0 ta, ζloG ≤ ‖Readings.zeta P (xG s) i‖ ∧ ‖Readings.zeta P (xG s) i‖ ≤ ζhiG)
    (hζB : ∀ s ∈ Icc ta t1, ζloB ≤ ‖Readings.zeta P (xB s) i‖ ∧ ‖Readings.zeta P (xB s) i‖ ≤ ζhiB)
    (hζS : ∀ s ∈ Icc t1 c, ζloS ≤ ‖Readings.zeta P (xS s) i‖ ∧ ‖Readings.zeta P (xS s) i‖ ≤ ζhiS)
    (BG BB BS : Fin m → ℝ) (hBG0 : ∀ k, 0 ≤ BG k) (hBB0 : ∀ k, 0 ≤ BB k) (hBS0 : ∀ k, 0 ≤ BS k)
    (hBG : ∀ s ∈ Icc t0 ta, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xG s).Omega k| ≤ BG k)
    (hBB : ∀ s ∈ Icc ta t1, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xB s).Omega k| ≤ BB k)
    (hBS : ∀ s ∈ Icc t1 c, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xS s).Omega k| ≤ BS k)
    {t : ℝ} (ht : t ∈ Icc t1 c) :
    ‖(xS t).M i‖ ≤
      (K0 / ζloG + 2 * (K0 * ζhiG) *
          (cellCoef i ζloG BG * (ta - t0) + cellCoef i ζloB BB * (t1 - ta) +
            cellCoef i ζloS BS * (t - t1))) * ζhiS + K0 * ζhiG / ζloS := by
  have hdetG := RecoverSCompactItems.det_eq_one_along hxG i hdet0
  have hdetB : ∀ s ∈ Icc ta t1, Mat2.det ((xB s).M i) = 1 :=
    RecoverSCompactItems.det_eq_one_along hxB i (by rw [hjoinB]; exact hdetG ta ⟨h0a, le_rfl⟩)
  have hdetS : ∀ s ∈ Icc t1 c, Mat2.det ((xS s).M i) = 1 :=
    RecoverSCompactItems.det_eq_one_along hxS i (by rw [hjoinS]; exact hdetB t1 ⟨ha1, le_rfl⟩)
  have hζt := hζS t ht
  have hζne : Readings.zeta P (xS t) i ≠ 0 := norm_pos_iff.1 (hζloS.trans_le hζt.1)
  have hζ0 := hζG t0 ⟨le_rfl, h0a⟩
  have hζ0pos : 0 < ‖Readings.zeta P (xG t0) i‖ := hζloG.trans_le hζ0.1
  have hK0nn : 0 ≤ K0 := (norm_nonneg _).trans hK0
  have hcG := cellCoef_nonneg i ζloG hBG0
  have hcB := cellCoef_nonneg i ζloB hBB0
  have hcS := cellCoef_nonneg i ζloS hBS0
  have hmass : 0 ≤ cellCoef i ζloG BG * (ta - t0) + cellCoef i ζloB BB * (t1 - ta) +
      cellCoef i ζloS BS * (t - t1) := by
    have := ht.1
    positivity
  refine (FrameAlongRun.frame_norm_le_of_cell P (xS t) i (hdetS t ht) hζne
    (A := K0 / ζloG + 2 * (K0 * ζhiG) *
      (cellCoef i ζloG BG * (ta - t0) + cellCoef i ζloB BB * (t1 - ta) +
        cellCoef i ζloS BS * (t - t1)))
    (B := K0 * ζhiG) (fun η₀ hη ↦ ?_) (fun η₀ hη ↦ ?_)).trans ?_
  · have hξ : ‖Mat2.cotrans ((xG t0).M i) η₀‖ ≤ K0 := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Mat2.opNorm_cotrans_of_det_one _ hdet0, hη, mul_one]
      exact hK0
    have hα0 : |FrameAlongRun.frameAlpha P (xG t0) i η₀| ≤ K0 / ζloG := by
      unfold FrameAlongRun.frameAlpha
      rw [abs_div, abs_of_nonneg (sq_nonneg ‖Readings.zeta P (xG t0) i‖)]
      have h1 := abs_real_inner_le_norm (Mat2.cotrans ((xG t0).M i) η₀) (Readings.zeta P (xG t0) i)
      calc |inner ℝ (Mat2.cotrans ((xG t0).M i) η₀) (Readings.zeta P (xG t0) i)| /
            ‖Readings.zeta P (xG t0) i‖ ^ 2
          ≤ ‖Mat2.cotrans ((xG t0).M i) η₀‖ * ‖Readings.zeta P (xG t0) i‖ /
              ‖Readings.zeta P (xG t0) i‖ ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ = ‖Mat2.cotrans ((xG t0).M i) η₀‖ / ‖Readings.zeta P (xG t0) i‖ := by grind
        _ ≤ K0 / ζloG := div_le_div₀ hK0nn hξ hζloG hζ0.1
    have hβ0 : |FrameAlongRun.frameBeta P (xG t0) i η₀| ≤ K0 * ζhiG := by
      unfold FrameAlongRun.frameBeta
      refine (Tower.abs_det2_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul hξ hζ0.2 (norm_nonneg _) hK0nn
    obtain ⟨hbG, haG⟩ := cell_segment heta01 hxG i hdetG hDG hζloG hζG BG hBG η₀ (t := ta)
      ⟨h0a, le_rfl⟩
    obtain ⟨hbB, haB⟩ := cell_segment heta01 hxB i hdetB hDB hζloB hζB BB hBB η₀ (t := t1)
      ⟨ha1, le_rfl⟩
    obtain ⟨hbS, haS⟩ := cell_segment heta01 hxS i hdetS hDS hζloS hζS BS hBS η₀ ht
    rw [hjoinB] at hbB haB
    rw [hjoinS] at hbS haS
    rw [hbG] at hbB haB
    rw [hbB] at hbS haS
    unfold cellCoef
    have e1 := abs_sub_abs_le_abs_sub (FrameAlongRun.frameAlpha P (xG ta) i η₀)
      (FrameAlongRun.frameAlpha P (xG t0) i η₀)
    have e2 := abs_sub_abs_le_abs_sub (FrameAlongRun.frameAlpha P (xB t1) i η₀)
      (FrameAlongRun.frameAlpha P (xG ta) i η₀)
    have e3 := abs_sub_abs_le_abs_sub (FrameAlongRun.frameAlpha P (xS t) i η₀)
      (FrameAlongRun.frameAlpha P (xB t1) i η₀)
    have hcG' := hcG; have hcB' := hcB; have hcS' := hcS
    unfold cellCoef at hcG' hcB' hcS'
    nlinarith [haG, haB, haS, e1, e2, e3, hα0, hβ0,
      abs_nonneg (FrameAlongRun.frameBeta P (xG t0) i η₀),
      mul_nonneg hcG' (sub_nonneg.2 h0a), mul_nonneg hcB' (sub_nonneg.2 ha1),
      mul_nonneg hcS' (sub_nonneg.2 ht.1)]
  · have hξ : ‖Mat2.cotrans ((xG t0).M i) η₀‖ ≤ K0 := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Mat2.opNorm_cotrans_of_det_one _ hdet0, hη, mul_one]
      exact hK0
    obtain ⟨hbG, -⟩ := cell_segment heta01 hxG i hdetG hDG hζloG hζG BG hBG η₀ (t := ta)
      ⟨h0a, le_rfl⟩
    obtain ⟨hbB, -⟩ := cell_segment heta01 hxB i hdetB hDB hζloB hζB BB hBB η₀ (t := t1)
      ⟨ha1, le_rfl⟩
    obtain ⟨hbS, -⟩ := cell_segment heta01 hxS i hdetS hDS hζloS hζS BS hBS η₀ ht
    rw [hbS, hjoinS, hbB, hjoinB, hbG]
    unfold FrameAlongRun.frameBeta
    refine (Tower.abs_det2_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul hξ hζ0.2 (norm_nonneg _) hK0nn
  · have hA : 0 ≤ K0 / ζloG + 2 * (K0 * ζhiG) *
        (cellCoef i ζloG BG * (ta - t0) + cellCoef i ζloB BB * (t1 - ta) +
          cellCoef i ζloS BS * (t - t1)) := by
      have : 0 ≤ ζhiG := (norm_nonneg _).trans hζ0.2
      positivity
    have hB : 0 ≤ K0 * ζhiG := mul_nonneg hK0nn ((norm_nonneg _).trans hζ0.2)
    exact add_le_add (mul_le_mul_of_nonneg_left hζt.2 hA)
      (div_le_div_of_nonneg_left hB hζloS hζt.1)

/-- The cell bound for the flow map of the new layer on the steer up to `c`. -/
@[expose] def topCellBound (d : LeafData) (S c : ℝ) : ℝ :=
  (1 / zloG d (Fin.last d.j) + 2 * (1 * zhiG d (Fin.last d.j)) *
      (cellCoef (Fin.last d.j) (zloG d (Fin.last d.j)) (BG d) *
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin) +
        cellCoef (Fin.last d.j) (zloB d (Fin.last d.j)) (BB d) *
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) +
        cellCoef (Fin.last d.j) (zloS d (Fin.last d.j)) (BS d S) *
          (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) * zhiS d (Fin.last d.j) +
    1 * zhiG d (Fin.last d.j) / zloS d (Fin.last d.j)

/-- For leaf data in standing and a steer run with new slope at most `S`, the flow map of the new
layer is at most `capTop` on `[t1, c]` once `topCellBound ≤ capTop`. -/
private theorem frames_top_cell_of (d : LeafData) (hst : GenStanding d) (capTop : ℝ)
    (B : SteerCompactBudget d) (hP : GenPreSteerPath d)
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    (hslope : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x s) (Fin.last d.j)| ≤ B.S)
    (hcapTop : topCellBound d B.S c ≤ capTop) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      ‖(x t).M (Fin.last d.j)‖ ≤ capTop := by
  have ⟨hx, h0x, hass⟩ := hR
  have ⟨hG, hgsol, hpre, hpsol, hB⟩ := hP
  intro t ht
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hzb := RecoverGBudgetsOfStanding.zetaBudget_of_standing d hst
  have hBass := blendAssumed_along_preSteer_of_standing d hst hB
  have hprof := profileFacts_of_standing d hst
  have heta01 : ∀ y : ℝ, 0 ≤ d.pd.pr.eta y ∧ d.pd.pr.eta y ≤ 1 :=
    fun y ↦ RecoverGParentCore.eta_mem_unit hst.hP y
  obtain ⟨hΓ, -, -, -, -, ht1eq, -⟩ := clocks_of_standing d hst
  have hta := ta_mem_of_standing d hst
  have h0a : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th :=
    hta.1
  have ha1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rw [← ht1eq]; exact le_add_of_nonneg_right (by positivity)
  have hxG : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P))
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th) := hgsol.mono le_rfl hta.2
  have hxB : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.control d.pd.pr (Readout.stageSetup d.pd d.j).P
        (Readout.stageSetup d.pd d.j).clock
        ((Readout.stageSetup d.pd d.j).frozenWith d.pd.pr d.pd.th 0 0 0)))
      ((Readout.stageSetup d.pd d.j).U d.pd.th) ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th) := hpsol.mono h0a le_rfl
  have hxS : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.control d.pd.pr (Readout.stageSetup d.pd d.j).P
        (Readout.stageSetup d.pd d.j).clock
        ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th l)))
      ((Readout.stageSetup d.pd d.j).U d.pd.th) ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      c x := hx
  have hjoinB := hpre ⟨h0a, le_rfl⟩
  have hx0 : (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0 := ODE.flow_self
  have hstart := start_values d hst (Fin.last d.j)
  rw [← hx0] at hstart
  have hK0 : ‖((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin).M (Fin.last d.j)‖ ≤ 1 := by grind
  have hη := hprof.eta_smooth
  have hη2 := hprof.eta2_smooth
  have hDG := FramesAlongStageControl.continuousOn_Dbelow_growth hth hη subset_rfl hxG
    ((Fin.last d.j).val + 1)
  have hDB := FramesAlongStageControl.continuousOn_Dbelow_field (Readout.stageSetup d.pd d.j).clock
    ((Readout.stageSetup d.pd d.j).frozenWith d.pd.pr d.pd.th 0 0 0) hth hη hη2 subset_rfl hxB
    ((Fin.last d.j).val + 1)
  have hDS := FramesAlongStageControl.continuousOn_Dbelow_field (Readout.stageSetup d.pd d.j).clock
    ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th l) hth hη hη2 subset_rfl hxS
    ((Fin.last d.j).val + 1)
  have hassS : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      (steerBoxes d.cS d.pd d.j).InAssumed (x t) := fun t ht ↦ by
    have h := hass t ht
    rw [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
    exact h
  have hζS : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      zloS d (Fin.last d.j) ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)‖ ≤
          zhiS d (Fin.last d.j) := by
    intro s hs
    unfold zloS zhiS
    rw [ite_eq_right (by rw [Fin.val_last]; omega), ite_eq_right (by rw [Fin.val_last]; omega),
      ite_eq_right (by rw [Fin.val_last]; omega), ite_eq_right (by rw [Fin.val_last]; omega)]
    exact RecoverSCompactItems.zetaTop_norm_mem (hassS s hs)
  have hΩS := omega_bounds_steer d hst B hassS hslope
  have hBS0 : ∀ k : Fin (d.j + 1), 0 ≤ BS d B.S k := by
    intro k
    unfold BS
    split_ifs with h1 h2
    · exact mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _)
    · exact mul_nonneg (le_max_of_le_left (abs_nonneg _))
          (TrackLettersOfStanding.sigAt_prev_pos d hst).le
    · have hp : 0 ≤ d.cS.pTopHiA := by
        rw [hst.hcSeq]
        change 0 ≤ Real.exp (d.W.GallHi + steerPTopExp d.W) + 1
        positivity
      exact mul_nonneg B.S_nonneg (mul_nonneg hp B.target_pos.le)
  have hcell := cell_three_segments heta01 h0a ha1 hxG hxB hxS hjoinB h0x (Fin.last d.j) hstart.1
    hK0 hDG hDB hDS (zloG_pos d hst _)
    (show 0 < zloB d (Fin.last d.j) from mul_pos (zloG_pos d hst _) (Real.exp_pos _))
    (by unfold zloS; rw [ite_eq_right (by rw [Fin.val_last]; omega),
      ite_eq_right (by rw [Fin.val_last]; omega)]
        rw [hst.hcSeq]; change (0 : ℝ) < 1 / 2; norm_num)
    (zeta_feed_growth d hst hzb hG hgsol (Fin.last d.j))
    (zeta_feed_blend d hst hzb (zloG_pos d hst) hG hgsol hpre hpsol hBass (Fin.last d.j)) hζS
    (BG d) (BB d) (BS d B.S) (BG_nonneg d hst) (BB_nonneg d hst) hBS0
    (omega_feed_growth d hst hG (Fin.last d.j)) (omega_feed_blend d hst hB (Fin.last d.j))
    (fun s hs k _ ↦ hΩS s hs k) ht
  refine hcell.trans (le_trans ?_ hcapTop)
  unfold topCellBound
  have hcS := cellCoef_nonneg (Fin.last d.j) (zloS d (Fin.last d.j)) hBS0
  have hzG : 0 ≤ zhiG d (Fin.last d.j) :=
    (norm_nonneg _).trans (zeta_feed_growth d hst hzb hG hgsol (Fin.last d.j) _ ⟨le_rfl, h0a⟩).2
  have hzS : 0 ≤ zhiS d (Fin.last d.j) := (norm_nonneg _).trans (hζS t ht).2
  have htc : t - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤
      c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by linarith [ht.2]
  have h1 := mul_le_mul_of_nonneg_left htc hcS
  set P := cellCoef (Fin.last d.j) (zloG d (Fin.last d.j)) (BG d) *
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin)
  set Q := cellCoef (Fin.last d.j) (zloB d (Fin.last d.j)) (BB d) *
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
  set cS := cellCoef (Fin.last d.j) (zloS d (Fin.last d.j)) (BS d B.S)
  have h2 : 2 * (1 * zhiG d (Fin.last d.j)) *
      (P + Q + cS * (t - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) ≤
      2 * (1 * zhiG d (Fin.last d.j)) *
      (P + Q + cS * (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) :=
    mul_le_mul_of_nonneg_left (by linarith [h1]) (by positivity)
  have h3 : (1 / zloG d (Fin.last d.j) + 2 * (1 * zhiG d (Fin.last d.j)) *
      (P + Q + cS * (t - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) *
        zhiS d (Fin.last d.j) ≤
      (1 / zloG d (Fin.last d.j) + 2 * (1 * zhiG d (Fin.last d.j)) *
      (P + Q + cS * (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) *
        zhiS d (Fin.last d.j) :=
    mul_le_mul_of_nonneg_right (by linarith [h2]) hzS
  linarith [h3]

/-- The segment-factor bound for the flow map of an old layer, the planted bound times the three
factors. -/
@[expose] def prodBound (d : LeafData) (S c : ℝ) (i : Fin (d.j + 1)) : ℝ :=
  (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
      d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) *
    segFactor i (zloG d i) (zhiG d i) (BG d)
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin) *
    segFactor i (zloB d i) (zhiB d i) (BB d)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) *
    segFactor i (zloS d i) (zhiS d i) (BS d S)
      (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)

/-- For leaf data in standing, caps that dominate `prodBound` for the old layers and `topCellBound`
for the new one bound every flow map on `[t1, c]`, with `det M_i = 1`. -/
theorem frames_residual_split_of (d : LeafData) (hst : GenStanding d) (cap : Fin (d.j + 1) → ℝ)
    (OB : OldLenBudget d) (B : SteerCompactBudget d) (hP : GenPreSteerPath d)
    {l c : ℝ} (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    (hslope : ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      |Readings.slope (x s) (Fin.last d.j)| ≤ B.S)
    (hcapBelow : ∀ i : Fin (d.j + 1), i.val < d.j → prodBound d B.S c i ≤ cap i)
    (hcapTop : topCellBound d B.S c ≤ cap (Fin.last d.j)) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
      ‖(x t).M i‖ ≤ cap i ∧ Mat2.det ((x t).M i) = 1 := by
  intro t ht i
  have hall := frames_residual_of d hst
    (fun i ↦ if i.val < d.j then cap i else prodBound d B.S c i)
    OB B hP hc hR hslope (fun i ↦ by
      change prodBound d B.S c i ≤ _
      split_ifs with hi
      · exact hcapBelow i hi
      · exact le_rfl) t ht i
  refine ⟨?_, hall.2⟩
  rcases Nat.lt_or_ge i.val d.j with hi | hi
  · have h := hall.1
    rw [ite_eq_left hi] at h
    exact h
  · have hlast : i = Fin.last d.j := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    subst hlast
    exact frames_top_cell_of d hst (cap (Fin.last d.j)) B hP hR hslope hcapTop t ht

end AffineCore.Skeleton.StageAux.FramesResidual
