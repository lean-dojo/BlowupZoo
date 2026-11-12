/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Framework.StageAux.FramesAlongStageControl
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactTopFrameAux

/-!
# Flow map bounds across the three phases of a stage

Chains the flow map bound of `FrameAlongRun` over the growth, blend and steer phases of a stage. On
one segment of length `τ` the norm of `M_i` grows at most by the factor `segFactor`, built from the
covector window `[ζlo, ζhi]` and the vorticity bounds `B` of the layers below (`frame_segment`).
Three segments multiply (`frame_three_segments`), and if the product of the starting bound and the
three factors is below a cap, the flow maps stay below the cap on the steer
(`frame_three_segments_le_cap`, `frames_along_stage` for leaf data in standing).
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FramesAlongStage

open Protocol Protocol.StageSetup RecoverSCompactItems

/-- The growth factor of `‖M_i‖` over a segment of length `τ`:
`(ζhi/ζlo) (1 + 2 (ζhi/ζlo)² (1/2) Σ B τ) + ζhi/ζlo`. -/
@[expose] def segFactor {m : ℕ} (i : Fin m) (ζlo ζhi : ℝ) (B : Fin m → ℝ) (τ : ℝ) : ℝ :=
  (ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
    (((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < i.val + 1 then B k else 0) * τ)) + ζhi / ζlo

/-- `segFactor` is nonnegative for positive `ζlo`, nonnegative `ζhi`, `B` and `τ`. -/
private theorem segFactor_nonneg {m : ℕ} (i : Fin m) {ζlo ζhi : ℝ} (hζlo : 0 < ζlo) (hζhi : 0 ≤ ζhi)
    {B : Fin m → ℝ} (hB : ∀ k, 0 ≤ B k) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ segFactor i ζlo ζhi B τ := by
  unfold segFactor
  have hsum : 0 ≤ ∑ k : Fin m, (if k.val + 1 < i.val + 1 then B k else 0) :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [hB k]
  positivity

/-- `segFactor` is monotone in the length `τ`. -/
private theorem segFactor_mono {m : ℕ} (i : Fin m) {ζlo ζhi : ℝ} (hζlo : 0 < ζlo) (hζhi : 0 ≤ ζhi)
    {B : Fin m → ℝ} (hB : ∀ k, 0 ≤ B k) {τ τ' : ℝ} (hτ : τ ≤ τ') :
    segFactor i ζlo ζhi B τ ≤ segFactor i ζlo ζhi B τ' := by
  unfold segFactor
  have hsum : 0 ≤ ∑ k : Fin m, (if k.val + 1 < i.val + 1 then B k else 0) :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [hB k]
  have hc : 0 ≤ ζhi / ζlo * (2 * (ζhi / ζlo) ^ 2) *
      ((2 : ℝ)⁻¹ * ∑ k : Fin m, (if k.val + 1 < i.val + 1 then B k else 0)) := by positivity
  have := mul_le_mul_of_nonneg_left hτ hc
  linarith

/-- On one segment of a run with `det M_i = 1`, the covector window `[ζlo, ζhi]` and old vorticities
bounded by `B`, `‖M_i(t)‖ ≤ ‖M_i(a)‖ segFactor (t - a)`. -/
private theorem frame_segment {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta P (x s) i‖ ∧ ‖Readings.zeta P (x s) i‖ ≤ ζhi)
    (B : Fin m → ℝ) (hB : ∀ s ∈ Icc a b, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ B k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(x t).M i‖ ≤ ‖(x a).M i‖ * segFactor i ζlo ζhi B (t - a) :=
  frame_factor_segment heta heta01 hx i hdet hD hζlo hζ B hB ht

/-- Along the growth, blend and steer runs that join continuously, on the steer
`‖M_i(t)‖ ≤ ‖M_i(t0)‖` times the three segment factors, and `det M_i = 1` there. -/
private theorem frame_three_segments {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m}
    {uG uB uS : ℝ → StageState m → ℝ} {U : Set (StageState m)} {t0 ta t1 c : ℝ}
    (h0a : t0 ≤ ta) (ha1 : ta ≤ t1) (h1c : t1 ≤ c)
    {xG xB xS : ℝ → StageState m}
    (hxG : ODE.SolvesOn (StageField.fieldWith eta P uG) U t0 ta xG)
    (hxB : ODE.SolvesOn (StageField.fieldWith eta P uB) U ta t1 xB)
    (hxS : ODE.SolvesOn (StageField.fieldWith eta P uS) U t1 c xS)
    (hjoinB : xB ta = xG ta) (hjoinS : xS t1 = xB t1) (i : Fin m)
    (hdet0 : Mat2.det ((xG t0).M i) = 1)
    (hDG : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xG s) (uG s (xG s)) (i.val + 1)) (Icc t0 ta))
    (hDB : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xB s) (uB s (xB s)) (i.val + 1)) (Icc ta t1))
    (hDS : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xS s) (uS s (xS s)) (i.val + 1)) (Icc t1 c))
    {ζloG ζhiG ζloB ζhiB ζloS ζhiS : ℝ} (hζloG : 0 < ζloG) (hζloB : 0 < ζloB) (hζloS : 0 < ζloS)
    (hζG : ∀ s ∈ Icc t0 ta, ζloG ≤ ‖Readings.zeta P (xG s) i‖ ∧ ‖Readings.zeta P (xG s) i‖ ≤ ζhiG)
    (hζB : ∀ s ∈ Icc ta t1, ζloB ≤ ‖Readings.zeta P (xB s) i‖ ∧ ‖Readings.zeta P (xB s) i‖ ≤ ζhiB)
    (hζS : ∀ s ∈ Icc t1 c, ζloS ≤ ‖Readings.zeta P (xS s) i‖ ∧ ‖Readings.zeta P (xS s) i‖ ≤ ζhiS)
    (BG BB BS : Fin m → ℝ) (hBB0 : ∀ k, 0 ≤ BB k) (hBS0 : ∀ k, 0 ≤ BS k)
    (hBG : ∀ s ∈ Icc t0 ta, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xG s).Omega k| ≤ BG k)
    (hBB : ∀ s ∈ Icc ta t1, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xB s).Omega k| ≤ BB k)
    (hBS : ∀ s ∈ Icc t1 c, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xS s).Omega k| ≤ BS k)
    {t : ℝ} (ht : t ∈ Icc t1 c) :
    ‖(xS t).M i‖ ≤ ‖(xG t0).M i‖ * segFactor i ζloG ζhiG BG (ta - t0) *
      segFactor i ζloB ζhiB BB (t1 - ta) * segFactor i ζloS ζhiS BS (t - t1) ∧
    Mat2.det ((xS t).M i) = 1 := by
  have hdetG := det_eq_one_along hxG i hdet0
  have hdetB : ∀ s ∈ Icc ta t1, Mat2.det ((xB s).M i) = 1 :=
    det_eq_one_along hxB i (by rw [hjoinB]; exact hdetG ta ⟨h0a, le_rfl⟩)
  have hdetS : ∀ s ∈ Icc t1 c, Mat2.det ((xS s).M i) = 1 :=
    det_eq_one_along hxS i (by rw [hjoinS]; exact hdetB t1 ⟨ha1, le_rfl⟩)
  have hG := frame_segment heta heta01 hxG i hdetG hDG hζloG hζG BG hBG (t := ta) ⟨h0a, le_rfl⟩
  have hB := frame_segment heta heta01 hxB i hdetB hDB hζloB hζB BB hBB (t := t1) ⟨ha1, le_rfl⟩
  have hS := frame_segment heta heta01 hxS i hdetS hDS hζloS hζS BS hBS ht
  rw [hjoinB] at hB
  rw [hjoinS] at hS
  have hζhiB : 0 ≤ ζhiB := le_trans (le_trans hζloB.le (hζB ta ⟨le_rfl, ha1⟩).1)
      (hζB ta ⟨le_rfl, ha1⟩).2
  have hζhiS : 0 ≤ ζhiS := le_trans (le_trans hζloS.le (hζS t1 ⟨le_rfl, h1c⟩).1)
      (hζS t1 ⟨le_rfl, h1c⟩).2
  have hFB : 0 ≤ segFactor i ζloB ζhiB BB (t1 - ta) :=
    segFactor_nonneg i hζloB hζhiB hBB0 (by linarith)
  have hFS : 0 ≤ segFactor i ζloS ζhiS BS (t - t1) :=
    segFactor_nonneg i hζloS hζhiS hBS0 (by linarith [ht.1])
  refine ⟨?_, hdetS t ht⟩
  calc ‖(xS t).M i‖ ≤ ‖(xB t1).M i‖ * segFactor i ζloS ζhiS BS (t - t1) := hS
    _ ≤ (‖(xG ta).M i‖ * segFactor i ζloB ζhiB BB (t1 - ta)) * segFactor i ζloS ζhiS BS (t - t1) :=
        mul_le_mul_of_nonneg_right hB hFS
    _ ≤ ((‖(xG t0).M i‖ * segFactor i ζloG ζhiG BG (ta - t0)) *
        segFactor i ζloB ζhiB BB (t1 - ta)) *
          segFactor i ζloS ζhiS BS (t - t1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hFB) hFS
    _ = _ := by ring

/-- If the starting bound times the three segment factors over the full steer is at most `cap`, then
`‖M_i‖ ≤ cap` and `det M_i = 1` on the steer. -/
private theorem frame_three_segments_le_cap {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m}
    {uG uB uS : ℝ → StageState m → ℝ} {U : Set (StageState m)} {t0 ta t1 c : ℝ}
    (h0a : t0 ≤ ta) (ha1 : ta ≤ t1) (h1c : t1 ≤ c)
    {xG xB xS : ℝ → StageState m}
    (hxG : ODE.SolvesOn (StageField.fieldWith eta P uG) U t0 ta xG)
    (hxB : ODE.SolvesOn (StageField.fieldWith eta P uB) U ta t1 xB)
    (hxS : ODE.SolvesOn (StageField.fieldWith eta P uS) U t1 c xS)
    (hjoinB : xB ta = xG ta) (hjoinS : xS t1 = xB t1) (i : Fin m)
    (hdet0 : Mat2.det ((xG t0).M i) = 1) {K0 : ℝ} (hK0 : ‖(xG t0).M i‖ ≤ K0)
    (hDG : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xG s) (uG s (xG s)) (i.val + 1)) (Icc t0 ta))
    (hDB : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xB s) (uB s (xB s)) (i.val + 1)) (Icc ta t1))
    (hDS : ContinuousOn (fun s ↦
      Readings.Dbelow eta P s (xS s) (uS s (xS s)) (i.val + 1)) (Icc t1 c))
    {ζloG ζhiG ζloB ζhiB ζloS ζhiS : ℝ} (hζloG : 0 < ζloG) (hζloB : 0 < ζloB) (hζloS : 0 < ζloS)
    (hζG : ∀ s ∈ Icc t0 ta, ζloG ≤ ‖Readings.zeta P (xG s) i‖ ∧ ‖Readings.zeta P (xG s) i‖ ≤ ζhiG)
    (hζB : ∀ s ∈ Icc ta t1, ζloB ≤ ‖Readings.zeta P (xB s) i‖ ∧ ‖Readings.zeta P (xB s) i‖ ≤ ζhiB)
    (hζS : ∀ s ∈ Icc t1 c, ζloS ≤ ‖Readings.zeta P (xS s) i‖ ∧ ‖Readings.zeta P (xS s) i‖ ≤ ζhiS)
    (BG BB BS : Fin m → ℝ) (hBG0 : ∀ k, 0 ≤ BG k) (hBB0 : ∀ k, 0 ≤ BB k) (hBS0 : ∀ k, 0 ≤ BS k)
    (hBG : ∀ s ∈ Icc t0 ta, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xG s).Omega k| ≤ BG k)
    (hBB : ∀ s ∈ Icc ta t1, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xB s).Omega k| ≤ BB k)
    (hBS : ∀ s ∈ Icc t1 c, ∀ k : Fin m, k.val + 1 < i.val + 1 → |(xS s).Omega k| ≤ BS k)
    {cap : ℝ}
    (hcap : K0 * segFactor i ζloG ζhiG BG (ta - t0) * segFactor i ζloB ζhiB BB (t1 - ta) *
      segFactor i ζloS ζhiS BS (c - t1) ≤ cap)
    {t : ℝ} (ht : t ∈ Icc t1 c) :
    ‖(xS t).M i‖ ≤ cap ∧ Mat2.det ((xS t).M i) = 1 := by
  obtain ⟨h, hdet⟩ := frame_three_segments heta heta01 h0a ha1 h1c hxG hxB hxS hjoinB hjoinS i hdet0
    hDG hDB hDS hζloG hζloB hζloS hζG hζB hζS BG BB BS hBB0 hBS0 hBG hBB hBS ht
  refine ⟨h.trans (le_trans ?_ hcap), hdet⟩
  have hζhiG : 0 ≤ ζhiG := le_trans (le_trans hζloG.le (hζG t0 ⟨le_rfl, h0a⟩).1)
      (hζG t0 ⟨le_rfl, h0a⟩).2
  have hζhiB : 0 ≤ ζhiB := le_trans (le_trans hζloB.le (hζB ta ⟨le_rfl, ha1⟩).1)
      (hζB ta ⟨le_rfl, ha1⟩).2
  have hζhiS : 0 ≤ ζhiS := le_trans (le_trans hζloS.le (hζS t1 ⟨le_rfl, h1c⟩).1)
      (hζS t1 ⟨le_rfl, h1c⟩).2
  have hFG := segFactor_nonneg i hζloG hζhiG hBG0 (sub_nonneg.2 h0a)
  have hFB := segFactor_nonneg i hζloB hζhiB hBB0 (sub_nonneg.2 ha1)
  have hFS := segFactor_mono i hζloS hζhiS hBS0 (sub_le_sub_right ht.2 t1)
  have hK0' : 0 ≤ K0 := (norm_nonneg _).trans hK0
  calc ‖(xG t0).M i‖ * segFactor i ζloG ζhiG BG (ta - t0) * segFactor i ζloB ζhiB BB (t1 - ta) *
        segFactor i ζloS ζhiS BS (t - t1)
      ≤ K0 * segFactor i ζloG ζhiG BG (ta - t0) * segFactor i ζloB ζhiB BB (t1 - ta) *
        segFactor i ζloS ζhiS BS (c - t1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK0 hFG) hFB) hFS
            (segFactor_nonneg i hζloS hζhiS hBS0 (sub_nonneg.2 ht.1)) (by positivity)

/-- For leaf data in standing, every planted flow map has determinant one and norm at most one for
the first and the new layer and `CK / s_{i+1}` for the others. -/
theorem start_values (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (i : Fin (d.j + 1)) :
    Mat2.det ((Readout.stageSetup d.pd d.j).x0.M i) = 1 ∧
      ‖(Readout.stageSetup d.pd d.j).x0.M i‖ ≤
        (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
          d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) := by
  have hPF := RecoverBCompactTopFrameAux.rbc_a_plantingFacts d hst
  have hj1 : 1 ≤ d.j := hst.one_le
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    dsimp only at hj1 hPF ⊢
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hPF
    simp only [Leaves.LeafData.pd] at *
    rcases Nat.lt_or_ge i.val (n + 1) with hi | hi
    · have h1 := hPF.det_one i (by omega)
      have h2 := (hPF.norm_frame i (by omega)).1
      refine ⟨h1, ?_⟩
      rw [ite_eq_left hi]
      exact h2
    · have hi2 : i.val < n + 1 + 1 := i.isLt
      have hlast : i = Fin.last (n + 1) := Fin.ext (by simp [Fin.val_last]; omega)
      subst hlast
      have hM : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).x0.M (Fin.last (n + 1)) =
          ContinuousLinearMap.id ℝ R2 := by
        change (Protocol.plantState _ _ _ _ _).M (Fin.last (n + 1)) = _
        unfold Protocol.plantState
        rw [StageState.M_plant_last]
        rfl
      rw [hM, Mat2.det_id, ContinuousLinearMap.norm_id]
      refine ⟨rfl, ?_⟩
      have hn1 : ¬ ((Fin.last (n + 1)).val + 1 ≤ 1) := by simp [Fin.val_last]
      have hn2 : ¬ ((Fin.last (n + 1)).val < n + 1) := by simp [Fin.val_last]
      rw [ite_eq_right hn1, ite_eq_right hn2]

/-- For leaf data in standing and runs of the three phases up to `c ≤ tb`, if the start bound times
the segment factors is below `cap i`, every flow map satisfies `‖M_i‖ ≤ cap i` and `det M_i = 1` on
`[t1, c]`. -/
theorem frames_along_stage (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (cap : Fin (d.j + 1) → ℝ)
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (hgsol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      (Readout.stageSetup d.pd d.j).thor
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th))
    (hpre : EqOn ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hpsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).preField d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th))
    (hx : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th l)
      ((Readout.stageSetup d.pd d.j).U d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c x)
    (h0x : x ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    {ζloG ζhiG ζloB ζhiB ζloS ζhiS : Fin (d.j + 1) → ℝ}
    (hζloG : ∀ i, 0 < ζloG i) (hζloB : ∀ i, 0 < ζloB i) (hζloS : ∀ i, 0 < ζloS i)
    (hζG : ∀ i : Fin (d.j + 1),
      ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta
        d.pd.pr d.pd.th),
      ζloG i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s) i‖ ≤ ζhiG i)
    (hζB : ∀ i : Fin (d.j + 1),
      ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ((Readout.stageSetup d.pd d.j).t1
        d.pd.pr d.pd.th),
      ζloB i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s) i‖ ≤ ζhiB i)
    (hζS : ∀ i : Fin (d.j + 1), ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      ζloS i ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) i‖ ≤ ζhiS i)
    (BG BB BS : Fin (d.j + 1) → Fin (d.j + 1) → ℝ)
    (hBG0 : ∀ i k, 0 ≤ BG i k) (hBB0 : ∀ i k, 0 ≤ BB i k) (hBS0 : ∀ i k, 0 ≤ BS i k)
    (hBG : ∀ i : Fin (d.j + 1),
      ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta
        d.pd.pr d.pd.th),
      ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
        |((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th s).Omega k| ≤ BG i k)
    (hBB : ∀ i : Fin (d.j + 1),
            ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
            ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
        |((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th s).Omega k| ≤ BB i k)
    (hBS : ∀ i : Fin (d.j + 1), ∀ s ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ BS i k)
    (hcap : ∀ i : Fin (d.j + 1),
      (if i.val + 1 ≤
            1 then
            1 else
             if i.val <
              d.j then
              d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) *
        segFactor i (ζloG i) (ζhiG i) (BG i) ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).tin) *
        segFactor i (ζloB i) (ζhiB i) (BB i) ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) *
        segFactor i (ζloS i) (ζhiS i) (BS i)
            (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ≤ cap i) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ i : Fin (d.j + 1),
      ‖(x t).M i‖ ≤ cap i ∧ Mat2.det ((x t).M i) = 1 := by
  intro t ht i
  have hprof := RecoverSChiWGlue.profileFacts_of_standing d hst
  obtain ⟨hΓ, -, -, -, -, ht1eq, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  have hta := RecoverSChiWGlue.ta_mem_of_standing d hst
  have heta : Continuous d.pd.pr.eta := hprof.eta_smooth.continuous
  have heta01 : ∀ y : ℝ, 0 ≤ d.pd.pr.eta y ∧ d.pd.pr.eta y ≤ 1 :=
    fun y ↦ RecoverGParentCore.eta_mem_unit hst.hP y
  have h0a : (Readout.stageSetup d.pd d.j).tin ≤
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := hta.1
  have ha1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rw [← ht1eq]
    exact le_add_of_nonneg_right (by positivity)
  have hxG : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P))
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th) :=
    hgsol.mono le_rfl hta.2
  have hxB : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.control d.pd.pr (Readout.stageSetup d.pd d.j).P
        (Readout.stageSetup d.pd d.j).clock
        ((Readout.stageSetup d.pd d.j).frozenWith d.pd.pr d.pd.th 0 0 0)))
      ((Readout.stageSetup d.pd d.j).U d.pd.th) ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th) :=
    hpsol.mono h0a le_rfl
  have hxS : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (StageField.control d.pd.pr (Readout.stageSetup d.pd d.j).P
        (Readout.stageSetup d.pd d.j).clock
        ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th l)))
      ((Readout.stageSetup d.pd d.j).U d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c x := hx
  have hjoinB : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) :=
    hpre ⟨h0a, le_rfl⟩
  have hx0 : (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin =
      (Readout.stageSetup d.pd d.j).x0 := ODE.flow_self
  have hdet0 : Mat2.det (((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin).M i) = 1 ∧
      ‖((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
        (Readout.stageSetup d.pd d.j).tin).M i‖ ≤
        (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
          d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) := by
    rw [hx0]
    exact start_values d hst i
  have hth : d.pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hη := hprof.eta_smooth
  have hη2 := hprof.eta2_smooth
  have hDG := FramesAlongStageControl.continuousOn_Dbelow_growth hth hη subset_rfl hxG (i.val + 1)
  have hDB := FramesAlongStageControl.continuousOn_Dbelow_field (Readout.stageSetup d.pd d.j).clock
    ((Readout.stageSetup d.pd d.j).frozenWith d.pd.pr d.pd.th 0 0 0) hth hη hη2 subset_rfl
      hxB (i.val + 1)
  have hDS := FramesAlongStageControl.continuousOn_Dbelow_field (Readout.stageSetup d.pd d.j).clock
    ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th l) hth hη hη2 subset_rfl hxS (i.val + 1)
  exact frame_three_segments_le_cap heta heta01 h0a ha1 hc.1 hxG hxB hxS hjoinB h0x i
      hdet0.1 hdet0.2
    hDG hDB hDS (hζloG i) (hζloB i) (hζloS i) (hζG i) (hζB i) (hζS i) (BG i) (BB i) (BS i)
    (hBG0 i) (hBB0 i) (hBS0 i) (hBG i) (hBB i) (hBS i) (hcap i) ht

end FramesAlongStage
end StageAux
end Skeleton
end AffineCore
