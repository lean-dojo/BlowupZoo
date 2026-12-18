/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverPsi

public import AffineCore.Skeleton.Framework.StageAux.FramesResidual
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactOldLenOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.SteerRateBounds
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import CAS.CEGA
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The flow map caps of the steer from the letters

We prove the flow map part of `SteerCompactResidual` in standing: along growth, blend and steer the
norm of each flow map grows at most by the product of three segment factors `segFactor`, one per
phase, and this product times the planted norm stays below `frameK / tiltScale` (`prodBound_le_cap`
for the older layers, `topCellBound_le_cap` for the newest). The factors are bounded through the
covector length ratios of each phase (`ratios_le`), the summed shears below each layer
(`half_sums_below_le`) and the phase durations (`durations_le`), all small multiples of `εs` by the
letters, and the cap `frameKOf W` dominates the result.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverSCompactFrameCapOfLetters

open AffineCore.Skeleton.StageAux.FramesAlongStage

/-- The segment factor written out: `2 r + 2 r^3 (Σ B / 2) τ` with `r = ζhi / ζlo`. -/
private theorem segFactor_eq {n : ℕ} (i : Fin n) (ζlo ζhi : ℝ) (B : Fin n → ℝ) (τ : ℝ) :
    segFactor i ζlo ζhi B τ =
      2 * (ζhi / ζlo) + 2 * (ζhi / ζlo) ^ 3 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin n, if k.val + 1 < i.val + 1 then B k else 0) * τ) := by
  unfold segFactor; ring

/-- With `ζhi / ζlo ≤ R` and the shear mass at most `M`, the segment factor is at most
`2R + 2R^3 M`. -/
private theorem segFactor_le {n : ℕ} (i : Fin n) {ζlo ζhi : ℝ} {B : Fin n → ℝ} {τ R M : ℝ}
    (hr0 : 0 ≤ ζhi / ζlo) (hr : ζhi / ζlo ≤ R)
    (hm0 : 0 ≤ ((2 : ℝ)⁻¹ * ∑ k : Fin n, if k.val + 1 < i.val + 1 then B k else 0) * τ)
    (hm : ((2 : ℝ)⁻¹ * ∑ k : Fin n, if k.val + 1 < i.val + 1 then B k else 0) * τ ≤ M) :
    segFactor i ζlo ζhi B τ ≤ 2 * R + 2 * R ^ 3 * M := by
  rw [segFactor_eq]
  have hR0 : 0 ≤ R := hr0.trans hr
  have h3 : (ζhi / ζlo) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr0 hr 3
  have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR0 3
  have := mul_le_mul h3 hm hm0 hR3
  nlinarith

/-- With nonnegative ratio and shear mass, the segment factor is nonnegative. -/
private theorem segFactor_nonneg' {n : ℕ} (i : Fin n) {ζlo ζhi : ℝ} {B : Fin n → ℝ} {τ : ℝ}
    (hr0 : 0 ≤ ζhi / ζlo)
    (hm0 : 0 ≤ ((2 : ℝ)⁻¹ * ∑ k : Fin n, if k.val + 1 < i.val + 1 then B k else 0) * τ) :
    0 ≤ segFactor i ζlo ζhi B τ := by
  rw [segFactor_eq]
  have : 0 ≤ (ζhi / ζlo) ^ 3 := pow_nonneg hr0 3
  positivity

/-- Products of three nonnegative numbers are monotone in each factor. -/
theorem prod3_le {a b c A B C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha : a ≤ A)
    (hb : b ≤ B) (hc : c ≤ C) : a * b * c ≤ A * B * C := by
  have hA : 0 ≤ A := ha0.trans ha
  have hB : 0 ≤ B := hb0.trans hb
  exact mul_le_mul (mul_le_mul ha hb hb0 hA) hc hc0 (mul_nonneg hA hB)

/-- If `K₀ ≤ K / s` and the three factors are below `FG`, `FB`, `FS` with `K FG FB FS ≤ K'`, then
`K₀ fG fB fS ≤ K' / s`. -/
private theorem prod_cap_of_factors {K₀ fG fB fS K FG FB FS K' s : ℝ} (hs : 0 < s)
    (hK₀0 : 0 ≤ K₀) (hK₀ : K₀ ≤ K / s) (hG0 : 0 ≤ fG) (hB0 : 0 ≤ fB) (hS0 : 0 ≤ fS)
    (hG : fG ≤ FG) (hB : fB ≤ FB) (hS : fS ≤ FS) (hcap : K * (FG * FB * FS) ≤ K') :
    K₀ * fG * fB * fS ≤ K' / s := by
  have hprod := prod3_le hG0 hB0 hS0 hG hB hS
  have hP0 : 0 ≤ fG * fB * fS := mul_nonneg (mul_nonneg hG0 hB0) hS0
  have hF0 : 0 ≤ FG * FB * FS := hP0.trans hprod
  have hK : 0 ≤ K / s := hK₀0.trans hK₀
  rw [le_div_iff₀ hs]
  calc K₀ * fG * fB * fS * s = (K₀ * s) * (fG * fB * fS) := by ring
    _ ≤ K * (FG * FB * FS) := by
        have h1 : K₀ * s ≤ K := by rwa [le_div_iff₀ hs] at hK₀
        have hKs0 : 0 ≤ K₀ * s := mul_nonneg hK₀0 hs.le
        exact mul_le_mul h1 hprod hP0 (hKs0.trans h1)
    _ ≤ K' := hcap

open AffineCore.Leaves AffineCore.Protocol AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.RecoverSCompactOldLenOfLetters

/-- In standing, `(1 - εs)^2` times the sum of `c sigma k` over the layers below `i` is at most
`c sigma (j - 1)`. -/
private theorem sum_below_le (d : LeafData) (hst : GenStanding d) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin (d.j + 1)) (hi : i.val < d.j) :
    (1 - d.epsS) ^ 2 * (∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then c * Readout.sigma d.pd k.val else 0) ≤
      c * d.S.sigma (d.j - 1) := by
  have hεs := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have h1ε : 0 ≤ 1 - d.epsS := by linarith
  have e : (∑ k : Fin (d.j + 1), if k.val + 1 <
      i.val + 1 then c * Readout.sigma d.pd k.val else 0) =
      ∑ m ∈ Finset.range i.val, c * d.S.sigma (m + 1) := by
    rw [← Skeleton.ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1) (by omega)
      (fun m ↦ c * d.S.sigma (m + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_lt_add_iff_right, GrowthFactsBRatesOfLetters.sigma_eq]
  rw [e, ← Finset.mul_sum]
  have hsub : ∑ m ∈ Finset.range i.val, d.S.sigma (m + 1) ≤ ∑ p ∈ Finset.range (i.val + 1),
      d.S.sigma p := by
    have e2 : ∑ m ∈ Finset.range i.val, d.S.sigma (m + 1) =
        ∑ p ∈ (Finset.range i.val).image (· + 1), d.S.sigma p := by norm_num
    rw [e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦ ?_)
    · intro p hp
      simp only [Finset.mem_image, Finset.mem_range] at hp ⊢
      obtain ⟨a, ha, rfl⟩ := hp; omega
    · exact zero_le_one.trans (one_le_sigma d hst (by have := Finset.mem_range.1 hp; omega))
  have hS1 := sum_sigma_le d hst (q := i.val) (by omega)
  have hS2 := sum_sigma_le d hst (q := d.j - 1) (by omega)
  have hmem : d.S.sigma i.val ≤ ∑ p ∈ Finset.range (d.j - 1 + 1), d.S.sigma p :=
    Finset.single_le_sum (f := fun p ↦ d.S.sigma p) (fun p hp ↦ zero_le_one.trans
      (one_le_sigma d hst (q := p) (by have := Finset.mem_range.1 hp; omega)))
      (Finset.mem_range.2 (by omega))
  have hσi : (1 - d.epsS) * d.S.sigma i.val ≤ d.S.sigma (d.j - 1) :=
    (mul_le_mul_of_nonneg_left hmem h1ε).trans hS2
  calc (1 - d.epsS) ^ 2 * (c * ∑ m ∈ Finset.range i.val, d.S.sigma (m + 1))
      = c * ((1 - d.epsS) * ((1 - d.epsS) * ∑ m ∈ Finset.range i.val, d.S.sigma (m + 1))) := by ring
    _ ≤ c * ((1 - d.epsS) * ((1 - d.epsS) * ∑ p ∈ Finset.range (i.val + 1), d.S.sigma p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub h1ε) h1ε) hc
    _ ≤ c * ((1 - d.epsS) * d.S.sigma i.val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1 h1ε) hc
    _ ≤ c * d.S.sigma (d.j - 1) := mul_le_mul_of_nonneg_left hσi hc

/-- In standing, half the summed shear bounds below layer `i` in each phase are at most a multiple
of `CW sigma (j - 1)`. -/
private theorem half_sums_below_le (d : LeafData) (hst : GenStanding d) (S : ℝ) (i : Fin (d.j + 1))
    (hi : i.val < d.j) :
    (1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0) ≤ d.W.CW * d.S.sigma (d.j - 1) ∧
    (1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0) ≤
      d.W.CW / 2 * d.S.sigma (d.j - 1) ∧
    (1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0) ≤
      d.W.CW * d.S.sigma (d.j - 1) := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hcW := hW.cW_pos
  have hcWlt := hW.cW_lt
  have hG : ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
      FramesFeedsGB.BG d k = (2 * d.W.CW) * Readout.sigma d.pd k.val := by
    intro k hk
    unfold FramesFeedsGB.BG
    rw [ite_eq_left (by omega)]
    change GrowthRates.omOldAbs d.cG * _ = _
    rw [Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq d hst]
  have hB : ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
      FramesFeedsGB.BB d k = d.W.CW * Readout.sigma d.pd k.val := by
    intro k hk
    unfold FramesFeedsGB.BB
    rw [ite_eq_left (by omega), hst.hcBeq]
    change max |d.W.cW| |d.W.CW| * _ = _
    rw [abs_of_pos hcW, abs_of_pos hCW, max_eq_right (by linarith [hW.CW_gt, hW.vbar_gt])]
  have hSk : ∀ k : Fin (d.j + 1), k.val + 1 < i.val + 1 →
      FramesResidual.BS d S k = (2 * d.W.CW) * Readout.sigma d.pd k.val := by
    intro k hk
    unfold FramesResidual.BS
    rw [ite_eq_left (by omega), omOldMaxS_eq d hst,
      abs_of_nonneg (sigAt_nonneg d hst k (by omega))]
    rfl
  have eG : (∑ k : Fin (d.j + 1), if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0) =
      ∑ k : Fin (d.j + 1), if k.val + 1 <
        i.val + 1 then (2 * d.W.CW) * Readout.sigma d.pd k.val else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by grind
  have eB : (∑ k : Fin (d.j + 1), if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0) =
      ∑ k : Fin (d.j + 1), if k.val + 1 < i.val + 1 then d.W.CW * Readout.sigma d.pd k.val else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by grind
  have eS : (∑ k : Fin (d.j + 1), if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0) =
      ∑ k : Fin (d.j + 1), if k.val + 1 <
        i.val + 1 then (2 * d.W.CW) * Readout.sigma d.pd k.val else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by grind
  have h2 := sum_below_le d hst (c := 2 * d.W.CW) (by positivity) i hi
  have h1 := sum_below_le d hst (c := d.W.CW) hCW.le i hi
  rw [eG, eB, eS]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [h2]
  · nlinarith [h1]
  · nlinarith [h2]

/-- In standing, the blend lasts at most `2 εs / sigma (j - 1)` and the steer up to `c` at most
`4 εs / sigma (j - 1)`, with the growth duration bounded by the horizon. -/
private theorem durations_le (d : LeafData) (hst : GenStanding d) {c : ℝ}
    (hc : c ≤ (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) :
    0 ≤ (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin ∧
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin ≤
      d.W.CS / d.S.sigma (d.j - 1) ∧
    0 ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      2 * d.epsS / d.S.sigma (d.j - 1) ∧
    c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤ 4 * d.epsS / d.S.sigma (d.j - 1) := by
  have hεs := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  obtain ⟨hta0, hta1⟩ := RecoverSChiWGlue.ta_mem_of_standing d hst
  obtain ⟨hΓ0, hΓ, hsl0, hsl2, hhor⟩ := windows_le d hst
  have hσ : 1 ≤ d.S.sigma (d.j - 1) := one_le_sigma d hst (by omega)
  have hσpos : 0 < d.S.sigma (d.j - 1) := by linarith
  have hthor : (Readout.stageSetup d.pd d.j).thor =
      (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
  have ht1 : (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th =
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th +
        (Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam := rfl
  have htb : (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th =
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th +
        (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam := rfl
  have hbl : (Readout.stageSetup d.pd d.j).inp.blendLen = 1 := by rfl
  have hinvΓ : 1 / (Readout.stageSetup d.pd d.j).inp.Gam ≤ 2 * d.epsS / d.S.sigma (d.j - 1) := by
    rw [div_le_div_iff₀ hΓ0 hσpos]
    have : 0 ≤ d.epsS * (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    nlinarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hthor, hhor] at hta1; linarith
  · rw [ht1, hbl]; have : 0 ≤ 1 / (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    linarith
  · rw [ht1, hbl]; linarith
  · rw [htb] at hc
    have hslΓ : (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam ≤
        4 * d.epsS / d.S.sigma (d.j - 1) :=
      calc (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam
          ≤ 2 / (Readout.stageSetup d.pd d.j).inp.Gam := div_le_div_of_nonneg_right hsl2 hΓ0.le
        _ = 2 * (1 / (Readout.stageSetup d.pd d.j).inp.Gam) := by ring
        _ ≤ 2 * (2 * d.epsS / d.S.sigma (d.j - 1)) := by linarith
        _ = 4 * d.epsS / d.S.sigma (d.j - 1) := by ring
    linarith

/-- In standing, the shear mass below layer `i` over each phase, the summed shears times the
duration, is at most a multiple of `CW εs`. -/
private theorem masses_below_le (d : LeafData) (hst : GenStanding d) (S : ℝ) (i : Fin (d.j + 1))
    (hi : i.val < d.j) {c : ℝ} (hc1 : (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤ c)
    (hc : c ≤ (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th) :
    (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0) *
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin)) ≤
      d.W.CW * d.W.CS ∧
    (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0) *
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
          (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)) ≤ d.W.CW * d.epsS ∧
    (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
        if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0) *
        (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) ≤ 4 * d.W.CW * d.epsS := by
  have hεs := hst.hεs
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS : 0 < d.W.CS := by linarith [hW.CS_gt]
  obtain ⟨hG, hB, hS⟩ := half_sums_below_le d hst S i hi
  obtain ⟨hτG0, hτG, hτB0, hτB, hτS⟩ := durations_le d hst hc
  have hσ : 1 ≤ d.S.sigma (d.j - 1) := one_le_sigma d hst (by omega)
  have hσpos : 0 < d.S.sigma (d.j - 1) := by linarith
  have hτS0 : 0 ≤ c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by linarith
  set σ := d.S.sigma (d.j - 1)
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0) *
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin))
        = ((1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0)) *
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).tin) := by ring
      _ ≤ (d.W.CW * σ) * (d.W.CS / σ) := mul_le_mul hG hτG hτG0 (by positivity)
      _ = d.W.CW * d.W.CS := by field_simp
  · calc (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0) *
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th))
        = ((1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0)) *
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
            (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) := by ring
      _ ≤ (d.W.CW / 2 * σ) * (2 * d.epsS / σ) := mul_le_mul hB hτB hτB0 (by positivity)
      _ = d.W.CW * d.epsS := by field_simp
  · calc (1 - d.epsS) ^ 2 * (((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0) *
          (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
        = ((1 - d.epsS) ^ 2 * ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
          if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0)) *
          (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) := by ring
      _ ≤ (d.W.CW * σ) * (4 * d.epsS / σ) := mul_le_mul hS hτS hτS0 (by positivity)
      _ = 4 * d.W.CW * d.epsS := by field_simp

/-- In standing, `36 CW Cvth CS εs ≤ 1`, `36 CW εs ≤ 1` and `36 CW Cvth εs ≤ 1`. -/
private theorem CW_eps_small (d : LeafData) (hst : GenStanding d) :
    36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS ≤ 1 ∧ 36 * (d.W.CW * d.epsS) ≤ 1 ∧
      36 * (d.W.CW * d.W.Cvth * d.epsS) ≤ 1 := by
  have hεs := hst.hεs
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hCS : 1 < d.W.CS := hW.CS_gt
  have hk : 0 ≤ d.L.kZetaLen * d.epsS := (mul_pos hst.hL.kZetaLen_pos hεs).le
  have h := hst.hsmall.rbc_len_old_lo
  set a := 36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS with ha
  have hexp : 1 / 2 ≤ Real.exp (-a) := by
    have h1 : (1 - d.L.kZetaLen * d.epsS) * Real.exp (-a) ≤ 1 * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith
  have ha1 : a ≤ 1 := by
    by_contra hcon
    have : Real.exp (-a) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
    have he : Real.exp (-1) ≤ 1 / 2 := by cega
    linarith
  have hce : 0 ≤ d.W.CW * d.epsS := by positivity
  have hcve : 0 ≤ d.W.CW * d.W.Cvth * d.epsS := by positivity
  refine ⟨by rwa [ha] at ha1, ?_, ?_⟩
  · have hcc : 1 ≤ d.W.Cvth * d.W.CS := by nlinarith
    have : 36 * (d.W.CW * d.epsS) ≤ a :=
      calc 36 * (d.W.CW * d.epsS) = 36 * (d.W.CW * d.epsS) * 1 := by ring
        _ ≤ 36 * (d.W.CW * d.epsS) * (d.W.Cvth * d.W.CS) :=
          mul_le_mul_of_nonneg_left hcc (by positivity)
        _ = a := by rw [ha]; ring
    linarith
  · have : 36 * (d.W.CW * d.W.Cvth * d.epsS) ≤ a :=
      calc 36 * (d.W.CW * d.W.Cvth * d.epsS) = 36 * (d.W.CW * d.W.Cvth * d.epsS) * 1 := by ring
        _ ≤ 36 * (d.W.CW * d.W.Cvth * d.epsS) * d.W.CS :=
          mul_le_mul_of_nonneg_left hCS.le (by positivity)
        _ = a := by rw [ha]; ring
    linarith

/-- In standing, the blend drift allowance of `rho` of an older layer lies in
`[0, 64 CW Cvth εs^2]`. -/
theorem rbc_Delta_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1)) (hi : i.val < d.j) :
    0 ≤ RecoverBCompactAux.rbcDelta d.cB d.pd d.j i ∧
      RecoverBCompactAux.rbcDelta d.cB d.pd d.j i ≤
        64 * (d.W.CW * d.W.Cvth * d.epsS) * d.epsS := by
  have hεs := hst.hεs
  have h28 := hst.hsmall.eps_28th
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hW.Cvth_gt
  obtain ⟨hΓ0, hΓ, -, -, -⟩ := windows_le d hst
  have hσ : 1 ≤ d.S.sigma (d.j - 1) := one_le_sigma d hst (by omega)
  have hσpos : 0 < d.S.sigma (d.j - 1) := by linarith
  have hohi : BlendRates.omOldAbsB d.cB = 2 * d.W.CW := by
    unfold BlendRates.omOldAbsB
    rw [hst.hcBeq]
    change max |d.W.cW / 2| |2 * d.W.CW| = 2 * d.W.CW
    have h1 := hW.cW_pos; have h2 := hW.cW_lt; have h3 := hW.CW_gt; have h4 := hW.vbar_gt
    rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  have hvhi : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  have hbl : (Readout.stageSetup d.pd d.j).inp.blendLen = 1 := by rfl
  have hΘ : ∀ k : Fin (d.j + 1), k < i → CarriedDrift.c3TiltSum (2 * d.W.Cvth) d.pd d.j k i ≤
      (2 * d.W.Cvth) * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
    intro k hk
    have h := tiltBetweenS_le d hst k i hk
    rw [SteerRateBounds.vthOldHiA_ofLetters d hst] at h
    have e : CarriedDrift.c3TiltSum (2 * d.W.Cvth) d.pd d.j k i =
        RecoverSCompactGlue.tiltBetweenS d.cS d.pd d.j k i := by
      unfold CarriedDrift.c3TiltSum RecoverSCompactGlue.tiltBetweenS
      rw [SteerRateBounds.vthOldHiA_ofLetters d hst]
    rw [e]; exact h
  have hrate := rate_le_sum d hst (B := 2 * d.W.CW) (v := 2 * d.W.Cvth) (by positivity)
    (fun k i ↦ CarriedDrift.c3TiltSum (2 * d.W.Cvth) d.pd d.j k i) i hΘ
  have hrate' : RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i ≤
      2 * d.W.CW * (2 * d.W.Cvth) * (1 + d.epsS) *
        ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) := by
    unfold RecoverBCompactDriftAux.rbcDDriftBound RecoverBCompactDriftAux.rbcDRate
    rw [hohi, hvhi]
    refine le_trans (le_of_eq ?_) hrate
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [abs_of_nonneg (sigAt_nonneg d hst k (by have := Fin.lt_def.1 hk; omega))]
    · rfl
  have hSg := RecoverSCompactOldLenOfLetters.sum_le_sigma d hst i hi
  have hrate0 : 0 ≤ RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i := by
    unfold RecoverBCompactDriftAux.rbcDDriftBound
    exact RecoverBCompactDriftAux.rbc_d_rate_nonneg (BlendRates.omOldAbsB_nonneg _)
      (by rw [hvhi]; positivity) (fun l hl ↦
        sigAt_nonneg d hst ⟨l, by omega⟩ (by change l + 1 ≤ d.j; omega))
      (fun l hl ↦ (hst.boxFacts.scales.tilt l hl.le).le) i hi
  unfold RecoverBCompactAux.rbcDelta
  rw [ite_eq_left hi]
  change 0 ≤ RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i *
      ((Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam) ∧
    RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i *
      ((Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam) ≤ _
  rw [hbl]
  refine ⟨mul_nonneg hrate0 (by positivity), ?_⟩
  set σ := d.S.sigma (d.j - 1)
  set Sg := ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1)
  have hSg1 : Sg ≤ 2 * d.epsS * σ := by
    have hc : (1 + d.epsS) ≤ 2 * (1 - d.epsS) ^ 2 := by nlinarith
    have hεσ : 0 ≤ d.epsS * σ := by positivity
    have h2 : (1 - d.epsS) ^ 2 * Sg ≤ (1 - d.epsS) ^ 2 * (2 * d.epsS * σ) :=
      hSg.trans (by nlinarith)
    exact le_of_mul_le_mul_left h2 (by nlinarith)
  have hinvΓ : 1 / (Readout.stageSetup d.pd d.j).inp.Gam ≤ 2 * d.epsS / σ := by
    rw [div_le_div_iff₀ hΓ0 hσpos]
    have : 0 ≤ d.epsS * (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    nlinarith
  have hK0 : 0 ≤ 2 * d.W.CW * (2 * d.W.Cvth) * (1 + d.epsS) := by positivity
  have hR : RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i ≤
      2 * d.W.CW * (2 * d.W.Cvth) * (1 + d.epsS) * (2 * d.epsS * σ) :=
    hrate'.trans (mul_le_mul_of_nonneg_left hSg1 hK0)
  calc RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i *
        (1 / (Readout.stageSetup d.pd d.j).inp.Gam)
      ≤ (2 * d.W.CW * (2 * d.W.Cvth) * (1 + d.epsS) * (2 * d.epsS * σ)) * (2 * d.epsS / σ) :=
        mul_le_mul hR hinvΓ (by positivity) (by positivity)
    _ = 16 * (1 + d.epsS) * (d.W.CW * d.W.Cvth * d.epsS) * d.epsS := by grind
    _ ≤ 64 * (d.W.CW * d.W.Cvth * d.epsS) * d.epsS := by
        have : 0 ≤ (d.W.CW * d.W.Cvth * d.epsS) * d.epsS := by positivity
        nlinarith

/-- In standing, the covector length ratios of the older layers are `4` in growth,
`4 e^{2 rbc_Delta}` in the blend and at most `4` in the steer. -/
private theorem ratios_le (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val < d.j) :
    0 < FramesFeedsGB.zloG d i ∧ FramesFeedsGB.zhiG d i / FramesFeedsGB.zloG d i = 4 ∧
    0 < FramesFeedsGB.zloB d i ∧
    FramesFeedsGB.zhiB d i / FramesFeedsGB.zloB d i =
      4 * Real.exp (2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ∧
    0 < FramesResidual.zloS d i ∧ 0 ≤ FramesResidual.zhiS d i ∧
    FramesResidual.zhiS d i / FramesResidual.zloS d i ≤ 4 := by
  have hεs := hst.hεs
  have hloG : FramesFeedsGB.zloG d i = 1 / 2 := by
    unfold FramesFeedsGB.zloG; rw [ite_eq_left hi, hst.hcGeq]; rfl
  have hhiG : FramesFeedsGB.zhiG d i = 2 := by
    unfold FramesFeedsGB.zhiG; rw [ite_eq_left hi, hst.hcGeq]; rfl
  refine ⟨by rw [hloG]; norm_num, by rw [hloG, hhiG]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FramesFeedsGB.zloB; rw [hloG]; positivity
  · unfold FramesFeedsGB.zhiB FramesFeedsGB.zloB
    rw [hloG, hhiG, show (2 : ℝ) * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i =
      RecoverBCompactAux.rbcDelta d.cB d.pd d.j i +
        RecoverBCompactAux.rbcDelta d.cB d.pd d.j i by ring,
      Real.exp_add, Real.exp_neg]
    have hE : Real.exp (RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  · unfold FramesResidual.zloS
    split_ifs with h1 h2
    · rw [hst.hcSeq]; change (0 : ℝ) < confLenLo d.W; unfold confLenLo; norm_num
    · have hlo := hst.hsmall.lenPrev_lo
      have hC : d.C.lenLo = 1 - d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
      have hρ : d.cS.carried.rhoDriftPrevA =
          2 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) * d.epsS := by
        rw [hst.hcSeq]; change 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) = _; ring
      rw [hC, hρ]; linarith
    · rw [hst.hcSeq]; change (0 : ℝ) < 1 / 2; norm_num
  · unfold FramesResidual.zhiS
    split_ifs with h1 h2
    · rw [hst.hcSeq]; change (0 : ℝ) ≤ confLenHi d.W; unfold confLenHi; norm_num
    · have hC : d.C.lenHi = 3 / 2 + d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
      rw [hC]
      have : 0 ≤ d.L.kZetaLen * d.epsS := (mul_pos hst.hL.kZetaLen_pos hεs).le
      positivity
    · rw [hst.hcSeq]; change (0 : ℝ) ≤ 2; norm_num
  · unfold FramesResidual.zhiS FramesResidual.zloS
    split_ifs with h1 h2
    · rw [hst.hcSeq]; change confLenHi d.W / confLenLo d.W ≤ 4; unfold confLenHi confLenLo; norm_num
    · have hlo := hst.hsmall.lenPrev_lo
      have hhi := hst.hsmall.lenPrev_hi
      have hClo : d.C.lenLo = 1 - d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
      have hChi : d.C.lenHi = 3 / 2 + d.L.kZetaLen * d.epsS := by rw [hst.hCdef]; rfl
      have hρ : d.cS.carried.rhoDriftPrevA =
          2 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) * d.epsS := by
        rw [hst.hcSeq]; change 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) = _; ring
      rw [hClo, hChi, hρ]
      rw [div_le_iff₀ (by linarith)]
      linarith
    · rw [hst.hcSeq]; change (2 : ℝ) / (1 / 2) ≤ 4; norm_num

/-- For valid windows, `CK ≥ 3`. -/
private theorem three_le_CK {W : StageWindows} (hW : W.Valid) : 3 ≤ W.CK := by
  have hlo : 0 < W.zetaLo := hW.zeta2Lo_pos.trans hW.zeta2Lo_lt_zetaLo
  have hlo1 := hW.zetaLo_lt_one
  have hhi := hW.zetaHi_gt
  unfold StageWindows.CK
  rw [le_div_iff₀ (by positivity)]
  have h1 : W.zetaLo ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- For valid windows and a compatible admissible design, `frameKOf W` dominates the product bound
of the older layers. -/
private theorem frameKOf_ge_second {W : StageWindows} {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible) (hPW : P.Compatible W) :
    W.CK * (8 + 512 / 3 * max W.CW W.CWall * W.CS) * (8 + 256 * max W.CW W.CWall) ^ 2 ≤
      frameKOf W := by
  have hlo : 0 < W.zetaLo := hW.zeta2Lo_pos.trans hW.zeta2Lo_lt_zetaLo
  have hhi : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
  have hCK : 0 ≤ W.CK := by unfold StageWindows.CK; positivity
  have hCW : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS : 0 < W.CS := by linarith [hW.CS_gt]
  have hMom : 0 ≤ max (5 / 2 + W.cv) (2 * W.CWall) :=
    le_trans (by linarith [hPW.CWall_gt, hP.cLam_pos]) (le_max_right _ _)
  have hq : confLenHi W / confLenLo W = 4 := by unfold confLenHi confLenLo; norm_num
  unfold frameKOf
  simp only [hq]
  have h1 : 0 ≤ (W.CK * Real.exp (normCapG W) + 3 + 8 * W.CW * W.CS) * frameFactor W ^ 2 := by
    positivity
  have h3 :
      0 ≤ 17 / 16 * (2 * 4 + 2 * 4 ^ 3 * (4 / 3 * max W.CW W.CWall * W.CS + 4 * max W.CW W.CWall) +
      2 * 4 ^ 3 * (1 / 16 + max (5 / 2 + W.cv) (2 * W.CWall) * (5 / 8))) := by positivity
  nlinarith

/-- In standing, for a time in the steer, the product bound on the flow map norm of each older layer
is at most `frameK / tiltScale`. -/
theorem prodBound_le_cap (d : LeafData) (hst : GenStanding d) (S : ℝ) {c : ℝ}
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    (i : Fin (d.j + 1)) (hi : i.val < d.j) :
    FramesResidual.prodBound d S c i ≤ d.cS.conf.frameK / tiltScaleAt d.pd i := by
  have hεs := hst.hεs
  have h28 := hst.hsmall.eps_28th
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCW2 : 2 ≤ d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS : 1 < d.W.CS := hW.CS_gt
  have hCbar : d.W.CW ≤ max d.W.CW d.W.CWall := le_max_left _ _
  obtain ⟨_, hCe, hCve⟩ := CW_eps_small d hst
  obtain ⟨hmG, hmB, hmS⟩ := masses_below_le d hst S i hi hc.1 hc.2
  obtain ⟨_, hrG, _, hrB, hloS, hhiS0, hrS⟩ := ratios_le d hst i hi
  obtain ⟨hΔ0, hΔ⟩ := rbc_Delta_le d hst i hi
  have hframeK : d.cS.conf.frameK = frameKOf d.W := by rw [hst.hcSeq]; rfl
  have hs0 : 0 < tiltScaleAt d.pd i := hst.boxFacts.scales.tilt i.val hi.le
  have h1ε : 3 / 4 ≤ (1 - d.epsS) ^ 2 := by nlinarith
  set mG := ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
      if k.val + 1 < i.val + 1 then FramesFeedsGB.BG d k else 0) *
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin)
  set mB := ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
      if k.val + 1 < i.val + 1 then FramesFeedsGB.BB d k else 0) *
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
  set mS := ((2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1),
      if k.val + 1 < i.val + 1 then FramesResidual.BS d S k else 0) *
      (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
  obtain ⟨hτG0, -, hτB0, -, -⟩ := durations_le d hst hc.2
  have hsum0 : ∀ (B : Fin (d.j + 1) → ℝ), (∀ k, 0 ≤ B k) →
      0 ≤ (2 : ℝ)⁻¹ * ∑ k : Fin (d.j + 1), if k.val + 1 < i.val + 1 then B k else 0 := fun B hB0 ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [hB0 k, le_rfl])
  have hmG0 : 0 ≤ mG := mul_nonneg (hsum0 _ (FramesFeedsGB.BG_nonneg d hst)) hτG0
  have hmB0 : 0 ≤ mB := mul_nonneg (hsum0 _ (FramesFeedsGB.BB_nonneg d hst)) hτB0
  have hmS0 : 0 ≤ mS := by
    refine mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_))
        (by linarith [hc.1])
    split_ifs with h
    · unfold FramesResidual.BS; rw [ite_eq_left (by omega)]
      exact mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _)
    · exact le_rfl
  have hMG : mG ≤ 4 / 3 * (d.W.CW * d.W.CS) := by
    have := mul_le_mul_of_nonneg_left h1ε hmG0; linarith
  have hMB : mB ≤ 4 / 3 * (d.W.CW * d.epsS) := by
    have := mul_le_mul_of_nonneg_left h1ε hmB0; linarith
  have hMS : mS ≤ 16 / 3 * (d.W.CW * d.epsS) := by
    have := mul_le_mul_of_nonneg_left h1ε hmS0; linarith
  have h2Δ : 2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i ≤ 1 / 5 := by
    have hp : (d.W.CW * d.W.Cvth * d.epsS) * d.epsS ≤ (1 / 36) * (1 / 28) :=
      mul_le_mul (by linarith) (by linarith) hεs.le (by norm_num)
    linarith
  have hexpΔ : Real.exp (2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ≤ 5 / 4 := by
    have hx0 : 0 ≤ 2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i := by linarith
    have habs : |2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i| ≤ 1 := by grind
    have h := Real.abs_exp_sub_one_sub_id_le habs
    rw [abs_le] at h
    have hx2 : (2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ^ 2 ≤
        (2 * RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) * (1 / 5) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left h2Δ hx0
    linarith [h.2]
  have hRB : FramesFeedsGB.zhiB d i / FramesFeedsGB.zloB d i ≤ 5 := by rw [hrB]; linarith
  have hFG := segFactor_le i (ζlo := FramesFeedsGB.zloG d i) (ζhi := FramesFeedsGB.zhiG d i)
    (B := FramesFeedsGB.BG d) (by rw [hrG]; norm_num) hrG.le hmG0 hMG
  have hFB := segFactor_le i (ζlo := FramesFeedsGB.zloB d i) (ζhi := FramesFeedsGB.zhiB d i)
    (B := FramesFeedsGB.BB d) (by rw [hrB]; positivity) hRB hmB0 hMB
  have hFS := segFactor_le i (ζlo := FramesResidual.zloS d i) (ζhi := FramesResidual.zhiS d i)
    (B := FramesResidual.BS d S) (div_nonneg hhiS0 hloS.le) hrS hmS0 hMS
  have hrG0 : 0 ≤ FramesFeedsGB.zhiG d i / FramesFeedsGB.zloG d i := by rw [hrG]; norm_num
  have hrB0 : 0 ≤ FramesFeedsGB.zhiB d i / FramesFeedsGB.zloB d i := by rw [hrB]; positivity
  have hrS0 : 0 ≤ FramesResidual.zhiS d i / FramesResidual.zloS d i := div_nonneg hhiS0 hloS.le
  have hFG0 := segFactor_nonneg' i (B := FramesFeedsGB.BG d) hrG0 hmG0
  have hFB0 := segFactor_nonneg' i (B := FramesFeedsGB.BB d) hrB0 hmB0
  have hFS0 := segFactor_nonneg' i (B := FramesResidual.BS d S) hrS0 hmS0
  have hCK : d.C.CK = d.W.CK := by rw [hst.hCdef]; rfl
  have hCK3 : 3 ≤ d.W.CK := three_le_CK hW
  have hsTilt : (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) =
      tiltScaleAt d.pd i :=
    Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d i.val
  have hK₀ : (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
        d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) ≤
      d.W.CK / tiltScaleAt d.pd i := by
    split_ifs with h0
    · have hi0 : i.val = 0 := by omega
      have hs : tiltScaleAt d.pd i = d.P.sStar := by
        rw [show tiltScaleAt d.pd i = sStarAt d.pd from by
          unfold sStarAt; rw [tiltS_eq_tiltScaleAt, hi0]]
        exact RecoverPsi.sStarAt_eq d.W d.P d.N1 d.k
      rw [hs, le_div_iff₀ hst.hP.sStar_pos]
      linarith [hst.hPW.sStar_le]
    · rw [hCK, hsTilt]
  have hK₀0 : 0 ≤ (if i.val + 1 ≤ 1 then 1 else if i.val < d.j then
      d.C.CK / (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (i.val + 1) else 1) := by
    split_ifs
    · norm_num
    · rw [hCK, hsTilt]; positivity
  have hcap : d.W.CK * ((2 * 4 + 2 * 4 ^ 3 * (4 / 3 * (d.W.CW * d.W.CS))) *
      (2 * 5 + 2 * 5 ^ 3 * (4 / 3 * (d.W.CW * d.epsS))) *
      (2 * 4 + 2 * 4 ^ 3 * (16 / 3 * (d.W.CW * d.epsS)))) ≤ frameKOf d.W := by
    refine le_trans ?_ (frameKOf_ge_second hW hst.hP hst.hPW)
    have hcc : d.W.CW * d.W.CS ≤ max d.W.CW d.W.CWall * d.W.CS :=
      mul_le_mul_of_nonneg_right hCbar (by linarith)
    have hA : 2 * 4 + 2 * 4 ^ 3 * (4 / 3 * (d.W.CW * d.W.CS)) ≤
        8 + 512 / 3 * max d.W.CW d.W.CWall * d.W.CS := by linarith
    have hB : 2 * 5 + 2 * 5 ^ 3 * (4 / 3 * (d.W.CW * d.epsS)) ≤ 20 := by linarith
    have hC : 2 * 4 + 2 * 4 ^ 3 * (16 / 3 * (d.W.CW * d.epsS)) ≤ 27 := by linarith
    have h520 : (520 : ℝ) ≤ 8 + 256 * max d.W.CW d.W.CWall := by linarith
    have hD : (20 : ℝ) * 27 ≤ (8 + 256 * max d.W.CW d.W.CWall) ^ 2 := by
      have := mul_le_mul h520 h520 (by norm_num) (by linarith)
      rw [sq]; linarith
    have hA0 : 0 ≤ 2 * 4 + 2 * 4 ^ 3 * (4 / 3 * (d.W.CW * d.W.CS)) := by positivity
    have hB0 : 0 ≤ 2 * 5 + 2 * 5 ^ 3 * (4 / 3 * (d.W.CW * d.epsS)) := by positivity
    have hC0 : 0 ≤ 2 * 4 + 2 * 4 ^ 3 * (16 / 3 * (d.W.CW * d.epsS)) := by positivity
    have hP : (2 * 4 + 2 * 4 ^ 3 * (4 / 3 * (d.W.CW * d.W.CS))) *
        (2 * 5 + 2 * 5 ^ 3 * (4 / 3 * (d.W.CW * d.epsS))) *
        (2 * 4 + 2 * 4 ^ 3 * (16 / 3 * (d.W.CW * d.epsS))) ≤
        (8 + 512 / 3 * max d.W.CW d.W.CWall * d.W.CS) * (8 + 256 * max d.W.CW d.W.CWall) ^ 2 :=
      calc _ ≤ (8 + 512 / 3 * max d.W.CW d.W.CWall * d.W.CS) * 20 *
            27 := prod3_le hA0 hB0 hC0 hA hB hC
        _ = (8 + 512 / 3 * max d.W.CW d.W.CWall * d.W.CS) * (20 * 27) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (hA0.trans hA)
    have hCK0 : 0 ≤ d.W.CK := by linarith
    calc _ ≤ d.W.CK * ((8 + 512 / 3 * max d.W.CW d.W.CWall * d.W.CS) *
          (8 + 256 * max d.W.CW d.W.CWall) ^ 2) := mul_le_mul_of_nonneg_left hP hCK0
      _ = _ := by ring
  rw [hframeK]
  unfold FramesResidual.prodBound
  exact prod_cap_of_factors hs0 hK₀0 hK₀ hFG0 hFB0 hFS0 hFG hFB hFS hcap

/-- A sum over the layers below the newest splits into the older layers and the layer below the
newest. -/
private theorem sum_top_split (d : LeafData) (hst : GenStanding d) {c P : ℝ} (X : Fin (d.j + 1) → ℝ)
    (hX : ∀ k : Fin (d.j + 1), X k = if k.val + 1 < d.j then c * Readout.sigma d.pd k.val else P) :
    (∑ k : Fin (d.j + 1), if k.val + 1 < (Fin.last d.j).val + 1 then X k else 0) =
      (∑ k : Fin (d.j + 1), if k.val + 1 <
        (d.j - 1) + 1 then c * Readout.sigma d.pd k.val else 0) + P := by
  have hj := hst.one_le
  let p : Fin (d.j + 1) := ⟨d.j - 1, by omega⟩
  have e : ∀ k : Fin (d.j + 1), (if k.val + 1 < (Fin.last d.j).val + 1 then X k else 0) =
      (if k.val + 1 < (d.j - 1) + 1 then c * Readout.sigma d.pd k.val else 0) +
        (if p = k then P else 0) := by grind
  rw [Finset.sum_congr rfl (fun k _ ↦ e k), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- In standing, `Gam = sigma (j - 1) sin tiltScale`. -/
private theorem Gam_eq_sig_sin (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.Gam =
      sigAt d.pd (d.j - 1) * Real.sin (tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have hinp : (Readout.stageSetup d.pd d.j).inp =
      scheduleOf d.W.CS d.P d.N1 d.k (d.j + 1) (d.S.sigma (d.j - 1)) (d.S.sigma d.j) := by
    change Readout.inputs d.pd d.j = _
    unfold LeafData.pd LeafData.S
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
  have hσ : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    change Readout.sigma d.pd (d.j - 1) = _
    rw [GrowthFactsBRatesOfLetters.sigma_eq, show d.j - 1 + 1 = d.j by omega]
  have hs : tiltScaleAt d.pd d.j = (Readout.stageSetup d.pd d.j).inp.sAngle := rfl
  rw [hσ, hs, hinp]; rfl

/-- For valid windows and a compatible admissible design, `frameKOf W` dominates the bound of the
newest layer. -/
private theorem frameKOf_ge_topK {W : StageWindows} {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) : 2 * (40 + 18 * (W.CW * W.CS) + 48 * W.CWall) ≤ frameKOf W := by
  have hF := frameKOf_ge_second hW hP hPW
  have hCK3 : 3 ≤ W.CK := three_le_CK hW
  have hCW2 : 2 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 1 < W.CWall := by linarith [hPW.CWall_gt, hP.cLam_pos]
  have hCS : 1 < W.CS := hW.CS_gt
  have hCbar : W.CW ≤ max W.CW W.CWall := le_max_left _ _
  have hCbar' : W.CWall ≤ max W.CW W.CWall := le_max_right _ _
  refine le_trans ?_ hF
  have hM0 : 0 ≤ max W.CW W.CWall * W.CS := by nlinarith
  have h0 : 0 ≤ 8 + 512 / 3 * max W.CW W.CWall * W.CS := by linarith
  have hbig : (1 : ℝ) ≤ (8 + 256 * max W.CW W.CWall) ^ 2 := by nlinarith
  have h1 : W.CW * W.CS ≤ max W.CW W.CWall * W.CS := mul_le_mul_of_nonneg_right hCbar (by linarith)
  have h2 : W.CWall ≤ max W.CW W.CWall * W.CS := by nlinarith
  have hin : 2 * (40 + 18 * (W.CW * W.CS) + 48 * W.CWall) ≤
      3 * (8 + 512 / 3 * max W.CW W.CWall * W.CS) := by linarith
  calc _ ≤ 3 * (8 + 512 / 3 * max W.CW W.CWall * W.CS) := hin
    _ ≤ W.CK * (8 + 512 / 3 * max W.CW W.CWall * W.CS) := mul_le_mul_of_nonneg_right hCK3 h0
    _ = W.CK * (8 + 512 / 3 * max W.CW W.CWall * W.CS) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig (mul_nonneg (by linarith) h0)

/-- In standing, the covector length windows of the newest layer in the three phases. -/
theorem top_feed_values (d : LeafData) (hst : GenStanding d) :
    3 / 4 ≤ FramesFeedsGB.zloG d (Fin.last d.j) ∧ 0 ≤ FramesFeedsGB.zhiG d (Fin.last d.j) ∧
    FramesFeedsGB.zhiG d (Fin.last d.j) ≤ 3 / 2 ∧
    FramesResidual.zloS d (Fin.last d.j) = 1 / 2 ∧ FramesResidual.zhiS d (Fin.last d.j) = 2 ∧
    9 / 16 ≤ FramesFeedsGB.zloB d (Fin.last d.j) := by
  have hεs := hst.hεs
  have hW := hst.hW
  have ht : ¬ ((Fin.last d.j).val < d.j) := by simp
  have hg : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hbI : 0 ≤ d.L.blendInnerDrift d.W * d.epsS :=
    mul_nonneg (StageAnalysis.StageLetters.blendInnerDrift_nonneg hW hst.hL) hεs.le
  have hkF : 0 ≤ d.L.kF * d.epsS := (mul_pos hst.hL.kF_pos hεs).le
  have htf := hst.hsmall.tiltfloor_small
  have hzloG : FramesFeedsGB.zloG d (Fin.last d.j) = 1 - d.L.kGrowthDrift * d.epsS := by
    unfold FramesFeedsGB.zloG; rw [ite_eq_right ht, hst.hcGeq]; rfl
  have hzhiG : FramesFeedsGB.zhiG d (Fin.last d.j) = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    unfold FramesFeedsGB.zhiG; rw [ite_eq_right ht, hst.hcGeq]; rfl
  have hΔeq : RecoverBCompactAux.rbcDelta d.cB d.pd d.j (Fin.last d.j) =
      2 * (d.L.blendInnerDrift d.W * d.epsS) := by
    unfold RecoverBCompactAux.rbcDelta; rw [ite_eq_right ht, hst.hcBeq]; rfl
  have hexpΔ : 3 / 4 ≤ Real.exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))) := by
    have := Real.add_one_le_exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))); linarith
  refine ⟨by rw [hzloG]; linarith, by rw [hzhiG]; positivity, by rw [hzhiG]; linarith, ?_, ?_, ?_⟩
  · unfold FramesResidual.zloS; rw [ite_eq_right (by simp), ite_eq_right (by simp), hst.hcSeq]; rfl
  · unfold FramesResidual.zhiS; rw [ite_eq_right (by simp), ite_eq_right (by simp), hst.hcSeq]; rfl
  · unfold FramesFeedsGB.zloB
    rw [hzloG, hΔeq]
    have := mul_le_mul (by linarith : (3 : ℝ)/4 ≤ 1 - d.L.kGrowthDrift * d.epsS) hexpΔ (by norm_num)
      (by linarith)
    linarith

/-- In standing, the summed shears below the newest layer split into the older part and the layer
below the newest, `kBlendPrev εs sigma (j - 1)` in the blend and `2 CWall sigma (j - 1)` in the
steer. -/
private theorem top_feed_sums (d : LeafData) (hst : GenStanding d) (S : ℝ) :
    ∃ oldW old2W : ℝ, 0 ≤ oldW ∧ 0 ≤ old2W ∧
      oldW ≤ 4 / 3 * (d.W.CW * d.S.sigma (d.j - 1)) ∧
      old2W ≤ 8 / 3 * (d.W.CW * d.S.sigma (d.j - 1)) ∧
      (∑ k : Fin (d.j + 1), if k.val + 1 < (Fin.last d.j).val + 1 then FramesFeedsGB.BG d k else 0)
        = old2W ∧
      (∑ k : Fin (d.j + 1), if k.val + 1 < (Fin.last d.j).val + 1 then FramesFeedsGB.BB d k else 0)
        = oldW + d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) ∧
      (∑ k : Fin (d.j + 1), if k.val + 1 < (Fin.last d.j).val +
        1 then FramesResidual.BS d S k else 0)
        = old2W + 2 * d.W.CWall * sigAt d.pd (d.j - 1) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have h28 := hst.hsmall.eps_28th
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 1 < d.W.CWall := by linarith [hst.hPW.CWall_gt, hst.hP.cLam_pos]
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε0 := hst.hε
  have hBG : ∀ k : Fin (d.j + 1), FramesFeedsGB.BG d k =
      if k.val + 1 < d.j then (2 * d.W.CW) * Readout.sigma d.pd k.val else 0 := by
    intro k
    unfold FramesFeedsGB.BG
    split_ifs with h
    · change GrowthRates.omOldAbs d.cG * _ =
          _; rw [Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq d hst]
    · rw [hst.hcGeq]
      change max |(0 : ℝ)| |(0 : ℝ)| * _ = 0
      simp
  have hBB : ∀ k : Fin (d.j + 1), FramesFeedsGB.BB d k =
      if k.val + 1 < d.j then d.W.CW * Readout.sigma d.pd k.val
      else d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) := by
    intro k
    unfold FramesFeedsGB.BB
    split_ifs with h
    · rw [hst.hcBeq]
      change max |d.W.cW| |d.W.CW| * _ = _
      rw [abs_of_pos hW.cW_pos, abs_of_pos hCW,
        max_eq_right (by linarith [hW.cW_lt, hW.CW_gt, hW.vbar_gt])]
    · rw [hst.hcBeq]; rfl
  have hBS : ∀ k : Fin (d.j + 1),
      (if k.val + 1 < (Fin.last d.j).val + 1 then FramesResidual.BS d S k else 0) =
      (if k.val + 1 < (Fin.last d.j).val + 1 then
        (if k.val + 1 < d.j then (2 * d.W.CW) * Readout.sigma d.pd k.val
          else 2 * d.W.CWall * sigAt d.pd (d.j - 1)) else 0) := by
    intro k
    by_cases h0 : k.val + 1 < (Fin.last d.j).val + 1
    · rw [ite_eq_left h0, ite_eq_left h0]
      have hk : k.val < d.j := by rw [Fin.val_last] at h0; omega
      by_cases h1 : k.val + 1 < d.j
      · rw [ite_eq_left h1]
        unfold FramesResidual.BS
        rw [ite_eq_left h1, omOldMaxS_eq d hst,
            abs_of_nonneg (sigAt_nonneg d hst k (by omega))]; rfl
      · rw [ite_eq_right h1]
        have hk' : k.val + 1 = d.j := by omega
        unfold FramesResidual.BS
        rw [ite_eq_right h1, ite_eq_left hk', hst.hcSeq]
        change max |-(2 * d.eps)| |2 * d.W.CWall| * sigAt d.pd (d.j - 1) =
            2 * d.W.CWall * sigAt d.pd (d.j - 1)
        rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
            max_eq_right (by linarith)]
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hold1 := sum_below_le d hst hCW.le ⟨d.j - 1, by omega⟩ (by change d.j - 1 < d.j; omega)
  have hold2 := sum_below_le d hst (c := 2 * d.W.CW) (by positivity) ⟨d.j - 1, by omega⟩
    (by change d.j - 1 < d.j; omega)
  have h1ε : 3 / 4 ≤ (1 - d.epsS) ^ 2 := by nlinarith
  refine ⟨∑ k : Fin (d.j + 1), if k.val + 1 <
      (d.j - 1) + 1 then d.W.CW * Readout.sigma d.pd k.val else 0,
    ∑ k : Fin (d.j + 1), if k.val + 1 <
      (d.j - 1) + 1 then (2 * d.W.CW) * Readout.sigma d.pd k.val else 0,
    ?_, ?_, ?_, ?_, sum_top_split d hst _ hBG |>.trans (by rw [add_zero]),
      sum_top_split d hst _ hBB, ?_⟩
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with h
    · exact mul_nonneg hCW.le (sigAt_nonneg d hst k (by show k.val + 1 ≤ d.j; omega))
    · exact le_rfl
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with h
    · exact mul_nonneg (by positivity) (sigAt_nonneg d hst k (by show k.val + 1 ≤ d.j; omega))
    · exact le_rfl
  · have h0 : 0 ≤ ∑ k : Fin (d.j + 1),
        if k.val + 1 < (d.j - 1) + 1 then d.W.CW * Readout.sigma d.pd k.val else 0 :=
      Finset.sum_nonneg fun k _ ↦ by
        split_ifs with h
        · exact mul_nonneg hCW.le (sigAt_nonneg d hst k (by show k.val + 1 ≤ d.j; omega))
        · exact le_rfl
    have := mul_le_mul_of_nonneg_left h1ε h0
    change (1 - d.epsS) ^ 2 * _ ≤ d.W.CW * _ at hold1
    linarith
  · have h0 : 0 ≤ ∑ k : Fin (d.j + 1),
        if k.val + 1 < (d.j - 1) + 1 then (2 * d.W.CW) * Readout.sigma d.pd k.val else 0 :=
      Finset.sum_nonneg fun k _ ↦ by
        split_ifs with h
        · exact mul_nonneg (by positivity) (sigAt_nonneg d hst k (by show k.val + 1 ≤ d.j; omega))
        · exact le_rfl
    have := mul_le_mul_of_nonneg_left h1ε h0
    change (1 - d.epsS) ^ 2 * _ ≤ 2 * d.W.CW * _ at hold2
    linarith
  · rw [Finset.sum_congr rfl (fun k _ ↦ hBS k)]
    exact sum_top_split d hst _ (fun k ↦ rfl)

/-- In standing, for a tilt `0 < s ≤ π/2`, the top cell constant over `sin s` is at most
`frameKOf / s`. -/
private theorem topK_div_sin_le (d : LeafData) (hst : GenStanding d) {s : ℝ} (hs0 : 0 < s)
    (hsπ : s ≤ Real.pi / 2) :
    (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) / Real.sin s ≤ frameKOf d.W / s := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 1 < d.W.CWall := by linarith [hst.hPW.CWall_gt, hst.hP.cLam_pos]
  have hCS : 1 < d.W.CS := hW.CS_gt
  have hsin' : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])
  have hsinlo : 2 / Real.pi * s ≤ Real.sin s := Real.mul_le_sin hs0.le hsπ
  rw [div_le_div_iff₀ hsin' hs0]
  have hKF : 2 * (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) ≤ frameKOf d.W :=
    frameKOf_ge_topK hW hst.hP hst.hPW
  have hF0 : 0 ≤ frameKOf d.W := le_trans (by positivity) hKF
  have h2π : (1 : ℝ) ≤ 2 * (2 / Real.pi) := by cega
  have hK0 : 0 ≤ (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) * s := by positivity
  calc (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) * s
      = ((40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) * s) * 1 := by ring
    _ ≤ ((40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) * s) * (2 * (2 / Real.pi)) :=
        mul_le_mul_of_nonneg_left h2π hK0
    _ = 2 * (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) * (2 / Real.pi * s) := by ring
    _ ≤ frameKOf d.W * (2 / Real.pi * s) := mul_le_mul_of_nonneg_right hKF (by positivity)
    _ ≤ frameKOf d.W * Real.sin s := mul_le_mul_of_nonneg_left hsinlo hF0

/-- In standing, for a time in the steer, the bound on the flow map norm of the newest layer is at
most `frameK / tiltScale`. -/
theorem topCellBound_le_cap (d : LeafData) (hst : GenStanding d) (S : ℝ) {c : ℝ}
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) :
    FramesResidual.topCellBound d S c ≤ d.cS.conf.frameK / tiltScaleAt d.pd (Fin.last d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 1 < d.W.CWall := by linarith [hst.hPW.CWall_gt, hst.hP.cLam_pos]
  have hCS : 1 < d.W.CS := hW.CS_gt
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  obtain ⟨-, hCe, -⟩ := CW_eps_small d hst
  set s := tiltScaleAt d.pd d.j
  have hsLast : tiltScaleAt d.pd (Fin.last d.j) = s := by rw [Fin.val_last]
  set σj := sigAt d.pd (d.j - 1)
  set σ' := d.S.sigma (d.j - 1)
  have hs0 : 0 < s := hst.boxFacts.scales.tilt d.j le_rfl
  have hσj : 0 < σj := hst.boxFacts.scales.sig (d.j - 1) (by omega)
  have hσ' : 1 ≤ σ' := one_le_sigma d hst (by omega)
  obtain ⟨_, -, -, hsl2, -⟩ := windows_le d hst
  obtain ⟨-, -, -, hsin, -, -, -⟩ := RecoverSChiWGlue.clocks_of_standing d hst
  have hsin' : 0 < Real.sin s := hsin
  have hGam := Gam_eq_sig_sin d hst
  obtain ⟨hss, -, -⟩ := RecoverSCompactBudgetOfLetters.tilt_scales_small d hst
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hss0 := hst.hP.sStar_pos
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hπ := Real.pi_gt_three
  have hsπ : s ≤ Real.pi / 2 := by nlinarith
  have hinv1 : (1 : ℝ) ≤ 1 / Real.sin s := by rw [le_div_iff₀ hsin']; linarith [Real.sin_le_one s]
  obtain ⟨hτG0, hτG, hτB0, hτB, hτS⟩ := durations_le d hst hc.2
  have hτS0 : 0 ≤ c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by linarith [hc.1]
  have hbl : (Readout.stageSetup d.pd d.j).inp.blendLen = 1 := by rfl
  have hτBeq : (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th = 1 / (σj * Real.sin s) := by
    change (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th +
        (Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam -
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th = _
    rw [hbl, hGam]; ring
  have hτS' : c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤ 2 / (σj * Real.sin s) := by
    have h1 : c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤
        (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam := by
      have := hc.2
      change c ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th +
        (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam at this
      linarith
    refine h1.trans ?_
    rw [hGam]
    exact div_le_div_of_nonneg_right hsl2 (mul_pos hσj hsin').le
  obtain ⟨hzl34, hzh0, hzh32, hzloS, hzhiS, hzB916⟩ := top_feed_values d hst
  obtain ⟨oldW, old2W, hold0, hold20, holdW, hold2W, hSG, hSB, hSS⟩ := top_feed_sums d hst S
  have hkBP : d.L.kBlendPrev * d.epsS ≤ 1 / 32 := by
    have h := hst.hsmall.blend_strict2
    have hbs : StageAnalysis.blendScale d.W ≤ 1 / 16 := by
      unfold StageAnalysis.blendScale
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hkBP0 : 0 ≤ d.L.kBlendPrev * d.epsS := (mul_pos hst.hL.kBlendPrev_pos hεs).le
  set zl := FramesFeedsGB.zloG d (Fin.last d.j)
  set zh := FramesFeedsGB.zhiG d (Fin.last d.j)
  set zB := FramesFeedsGB.zloB d (Fin.last d.j)
  have hTG : FramesResidual.cellCoef (Fin.last d.j) zl (FramesFeedsGB.BG d) *
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin) ≤
      3 * (d.W.CW * d.W.CS) := by
    unfold FramesResidual.cellCoef
    rw [hSG]
    have hz : (9 / 16 : ℝ) ≤ zl ^ 2 := by
      rw [sq]; exact le_trans (by norm_num) (mul_le_mul hzl34 hzl34 (by norm_num) (by linarith))
    have hnum : (2 : ℝ)⁻¹ * old2W * ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).tin) ≤ 4 / 3 * (d.W.CW * d.W.CS) :=
      calc (2 : ℝ)⁻¹ * old2W * _ ≤ (2⁻¹ * (8 / 3 * (d.W.CW * σ'))) * (d.W.CS / σ') :=
            mul_le_mul (by linarith) hτG hτG0 (by positivity)
        _ = 4 / 3 * (d.W.CW * d.W.CS) := by field_simp; ring
    rw [div_mul_eq_mul_div]
    have hn0 : 0 ≤ (2 : ℝ)⁻¹ * old2W * ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).tin) := by positivity
    have h := div_le_div_of_nonneg_left hn0 (by norm_num : (0 : ℝ) < 9 / 16) hz
    have h' : (2 : ℝ)⁻¹ * old2W * ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).tin) / (9 / 16) ≤ 4 / 3 * (d.W.CW * d.W.CS) / (9 / 16) :=
      div_le_div_of_nonneg_right hnum (by norm_num)
    have : 4 / 3 * (d.W.CW * d.W.CS) / (9 / 16) ≤ 3 * (d.W.CW * d.W.CS) := by linarith
    linarith
  have hTB : FramesResidual.cellCoef (Fin.last d.j) zB (FramesFeedsGB.BB d) *
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ≤
      1 / 4 + (1 / 16) / Real.sin s := by
    unfold FramesResidual.cellCoef
    rw [hSB]
    have hz : (81 / 256 : ℝ) ≤ zB ^ 2 := by
      rw [sq]; exact le_trans (by norm_num) (mul_le_mul hzB916 hzB916 (by norm_num) (by linarith))
    have hA : (2 : ℝ)⁻¹ * oldW * ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ≤ 2 / 27 :=
      calc (2 : ℝ)⁻¹ * oldW * _ ≤ (2⁻¹ * (4 / 3 * (d.W.CW * σ'))) * (2 * d.epsS / σ') :=
            mul_le_mul (by linarith) hτB hτB0 (by positivity)
        _ = 4 / 3 * (d.W.CW * d.epsS) := by field_simp
        _ ≤ 2 / 27 := by linarith
    have hP : (2 : ℝ)⁻¹ * (d.L.kBlendPrev * d.epsS * σj) *
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ≤ (1 / 64) / Real.sin s := by
      rw [hτBeq, show (2 : ℝ)⁻¹ * (d.L.kBlendPrev * d.epsS * σj) * (1 / (σj * Real.sin s)) =
        (2⁻¹ * (d.L.kBlendPrev * d.epsS)) / Real.sin s by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hsin'.le
    have hsum : (2 : ℝ)⁻¹ * (oldW + d.L.kBlendPrev * d.epsS * σj) *
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
          (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) ≤
        2 / 27 + (1 / 64) / Real.sin s := by linarith
    rw [div_mul_eq_mul_div]
    have hn0 : 0 ≤ (2 : ℝ)⁻¹ * (oldW + d.L.kBlendPrev * d.epsS * σj) *
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
          (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) := by
      positivity
    have h := div_le_div_of_nonneg_left hn0 (by norm_num : (0 : ℝ) < 81 / 256) hz
    have h' := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 81 / 256)
    have e : (2 / 27 + (1 / 64) / Real.sin s) / (81 / 256) =
        512 / 2187 + (4 / 81) * (1 / Real.sin s) := by ring
    have e2 : (1 / 16) / Real.sin s = (1 / 16) * (1 / Real.sin s) := by ring
    rw [e] at h'
    rw [e2]
    have : 0 ≤ 1 / Real.sin s := by positivity
    linarith
  have hTS : FramesResidual.cellCoef (Fin.last d.j) (FramesResidual.zloS d (Fin.last d.j))
      (FramesResidual.BS d S) *
      (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ≤ 1 + 8 * d.W.CWall / Real.sin s := by
    unfold FramesResidual.cellCoef
    rw [hSS, hzloS]
    have hA : (2 : ℝ)⁻¹ * old2W * (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ≤ 4 / 27 :=
      calc (2 : ℝ)⁻¹ * old2W * _ ≤ (2⁻¹ * (8 / 3 * (d.W.CW * σ'))) * (4 * d.epsS / σ') :=
            mul_le_mul (by linarith) hτS hτS0 (by positivity)
        _ = 16 / 3 * (d.W.CW * d.epsS) := by field_simp; ring
        _ ≤ 4 / 27 := by linarith
    have hP : (2 : ℝ)⁻¹ * (2 * d.W.CWall * σj) *
        (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ≤
        2 * d.W.CWall / Real.sin s :=
      calc (2 : ℝ)⁻¹ * (2 * d.W.CWall * σj) * _ ≤
            (2⁻¹ * (2 * d.W.CWall * σj)) * (2 / (σj * Real.sin s)) :=
            mul_le_mul_of_nonneg_left hτS' (by positivity)
        _ = 2 * d.W.CWall / Real.sin s := by field_simp
    rw [show (2 : ℝ)⁻¹ * (old2W + 2 * d.W.CWall * σj) / (1 / 2) ^ 2 *
        (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      4 * ((2 : ℝ)⁻¹ * old2W * (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) +
        (2 : ℝ)⁻¹ * (2 * d.W.CWall * σj) *
          (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) by ring]
    have : 4 * (2 * d.W.CWall / Real.sin s) = 8 * d.W.CWall / Real.sin s := by ring
    linarith
  have hTG0 : 0 ≤ FramesResidual.cellCoef (Fin.last d.j) zl (FramesFeedsGB.BG d) *
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin) :=
    mul_nonneg (FramesResidual.cellCoef_nonneg _ _ (FramesFeedsGB.BG_nonneg d hst)) hτG0
  have hTB0 : 0 ≤ FramesResidual.cellCoef (Fin.last d.j) zB (FramesFeedsGB.BB d) *
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) :=
    mul_nonneg (FramesResidual.cellCoef_nonneg _ _ (FramesFeedsGB.BB_nonneg d hst)) hτB0
  have hK : FramesResidual.topCellBound d S c ≤ (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) /
      Real.sin s := by
    unfold FramesResidual.topCellBound
    rw [hzhiS, hzloS]
    set TG := FramesResidual.cellCoef (Fin.last d.j) zl (FramesFeedsGB.BG d) *
      ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th - (Readout.stageSetup d.pd d.j).tin)
    set TB := FramesResidual.cellCoef (Fin.last d.j) zB (FramesFeedsGB.BB d) *
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th -
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
    set TS := FramesResidual.cellCoef (Fin.last d.j) (1 / 2) (FramesResidual.BS d S) *
      (c - (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) with hTSd
    have hzl : 1 / zl ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hsum0 : 0 ≤ TG + TB + TS := by
      have : 0 ≤ TS := by
        rw [hTSd]
        unfold FramesResidual.cellCoef
        rw [hSS]
        have : 0 ≤ old2W + 2 * d.W.CWall * σj := by positivity
        positivity
      linarith
    have h1 : (1 / zl + 2 * (1 * zh) * (TG + TB + TS)) * 2 + 1 * zh / (1 / 2) ≤
        (4 / 3 + 3 * (TG + TB + TS)) * 2 + 3 := by
      have : 2 * (1 * zh) * (TG + TB + TS) ≤ 3 * (TG + TB + TS) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum0
      have : 1 * zh / (1 / 2) ≤ 3 := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    have h2 : (4 / 3 + 3 * (TG + TB + TS)) * 2 + 3 ≤
        36 + 18 * (d.W.CW * d.W.CS) + (3 / 8 + 48 * d.W.CWall) / Real.sin s := by grind
    have hA0 : 0 ≤ 36 + 18 * (d.W.CW * d.W.CS) := by positivity
    have h3 : 36 + 18 * (d.W.CW * d.W.CS) ≤ (36 + 18 * (d.W.CW * d.W.CS)) / Real.sin s := by
      have := mul_le_mul_of_nonneg_left hinv1 hA0
      rwa [mul_one, mul_one_div] at this
    have h4 : (36 + 18 * (d.W.CW * d.W.CS)) / Real.sin s + (3 / 8 + 48 * d.W.CWall) / Real.sin s ≤
        (40 + 18 * (d.W.CW * d.W.CS) + 48 * d.W.CWall) / Real.sin s := by grind
    linarith
  have hframeK : d.cS.conf.frameK = frameKOf d.W := by rw [hst.hcSeq]; rfl
  rw [hframeK, hsLast]
  exact hK.trans (topK_div_sin_le d hst hs0 hsπ)

end AffineCore.Skeleton.StageAux.RecoverSCompactFrameCapOfLetters
