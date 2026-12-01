/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

import AffineCore.Skeleton.Leaves.TrackLetters
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.BlendEigenBand
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
public import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import AffineCore.Skeleton.Framework.StageAux.BlendGammaOfStanding
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-!
# The eigen windows of the track letters

Two of the track letters say that the slope ratios `usLo / ustar` and `usHi / ustar` of the blend
fit inside the recovered window `[rLoR, rHiR]` of the blend boxes with the margin `kLogCoef εs`.
`usHi_le` and `rLoR_le` prove them in standing. The planted slope `ustar` is pinned between
`N / σ_{j-1}` divided by `sqrt(1 + 4 εs)` and by `sqrt(1 - (kClock + 4 kRhoIncr) εs - 4 εs)`
(`ustar0_window`), and the real-variable lines `hi_line_real` and `lo_line_real` absorb the products
of the tolerances into the factor `(1 ± kEigen εs)^2`.

The other lemmas collect the smallness of the letters (`letters_small`), the values of the box
constants (`fields_eq`), the sizes of the tilt scale (`tilt_facts`) and the old part of the gradient
(`restB_le`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.TrackLettersEigen

open Leaves Protocol BoxesGeneric BoxesGrowth StageAnalysis GrowthAdequate

/-- `y ≤ (24/23) sin y` for `0 ≤ y ≤ 1/2`. -/
private theorem le_mul_sin {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) : y ≤ 24 / 23 * Real.sin y := by
  rcases hy0.eq_or_lt with h | h
  · rw [← h, Real.sin_zero]; norm_num
  · have hs := Real.sin_gt_sub_cube h
    have hy2 : y * y ≤ 1 / 4 := by nlinarith
    have : y ^ 3 ≤ 1 / 4 * y := by nlinarith
    linarith

/-- `1 + u ≤ e^u`. -/
private theorem one_add_le_exp (u : ℝ) : 1 + u ≤ Real.exp u := by
  have := Real.add_one_le_exp u; linarith

/-- For `u, c ≥ 0`, `e^u + c ≤ e^{u + c}`. -/
private theorem exp_add_const_le {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    Real.exp u + c ≤ Real.exp (u + c) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h2 : 1 + c ≤ Real.exp c := one_add_le_exp c
  nlinarith [Real.exp_pos c]

/-- For `t < 1`, `e^{-t/(1 - t)} ≤ 1 - t`. -/
private theorem exp_le_one_sub {t : ℝ} (ht1 : t < 1) :
    Real.exp (-(t / (1 - t))) ≤ 1 - t := by
  have h1t : 0 < 1 - t := by linarith
  have hu := Real.add_one_le_exp (t / (1 - t))
  have heq : t / (1 - t) + 1 = (1 - t)⁻¹ := by field_simp; ring
  rw [heq] at hu
  rw [Real.exp_neg]
  calc (Real.exp (t / (1 - t)))⁻¹ ≤ ((1 - t)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 h1t) hu
    _ = 1 - t := inv_inv _

/-- For `e ≥ 0`, `e^{e/(1 + e)} ≤ 1 + e`. -/
private theorem exp_le_one_add {e : ℝ} (he : 0 ≤ e) : Real.exp (e / (1 + e)) ≤ 1 + e := by
  have h1 : 0 < 1 + e := by linarith
  have hlt : e / (1 + e) < 1 := by rw [div_lt_one h1]; linarith
  have h := Real.exp_bound_div_one_sub_of_interval (div_nonneg he h1.le) hlt
  have heq : 1 / (1 - e / (1 + e)) = 1 + e := by field_simp; ring
  rwa [heq] at h

/-- The arithmetic of the upper window: with small nonnegative tolerances and the linear condition
`hlin`, `(1 + ρ₁)(1 + 2g)^2 e^{4b}(1 + 2b + f) ≤ (1 + e)^2 ((1 - a)(1 - g - 2b) - ρ₂)`. -/
private theorem hi_line_real {ρ₁ ρ₂ g b f a e : ℝ} (hρ₂ : 0 ≤ ρ₂) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (ha : 0 ≤ a) (he0 : 0 ≤ e) (he : e ≤ 1 / 4) (hy : a + g + 2 * b + ρ₂ ≤ 1 / 4)
    (hlin : ρ₁ + 4 * g + 6 * b + f + 4 / 3 * (a + g + 2 * b + ρ₂) ≤ 8 / 5 * e) :
    (1 + ρ₁) * (1 + 2 * g) ^ 2 * Real.exp (4 * b) * (1 + 2 * b + f) ≤
      (1 + e) ^ 2 * ((1 - a) * (1 - g - 2 * b) - ρ₂) := by
  set y := a + g + 2 * b + ρ₂ with hydef
  have hL : (1 + ρ₁) * (1 + 2 * g) ^ 2 * Real.exp (4 * b) * (1 + 2 * b + f) ≤
      Real.exp (ρ₁ + 4 * g + 6 * b + f) := by
    have h1 := one_add_le_exp ρ₁
    have h2 : (1 + 2 * g) ^ 2 ≤ Real.exp (4 * g) := by
      calc (1 + 2 * g) ^ 2 ≤ Real.exp (2 * g) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (one_add_le_exp _) 2
        _ = Real.exp (4 * g) := by rw [sq, ← Real.exp_add]; ring_nf
    have h4 : 1 + 2 * b + f ≤ Real.exp (2 * b + f) := by
      have := one_add_le_exp (2 * b + f); linarith
    calc (1 + ρ₁) * (1 + 2 * g) ^ 2 * Real.exp (4 * b) * (1 + 2 * b + f)
        ≤ Real.exp ρ₁ * Real.exp (4 * g) * Real.exp (4 * b) * Real.exp (2 * b + f) := by gcongr
      _ = Real.exp (ρ₁ + 4 * g + 6 * b + f) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hy1 : y < 1 := by linarith
  have hR : Real.exp (2 * (e / (1 + e)) + -(y / (1 - y))) ≤
      (1 + e) ^ 2 * ((1 - a) * (1 - g - 2 * b) - ρ₂) := by
    rw [Real.exp_add]
    have h1 : Real.exp (2 * (e / (1 + e))) ≤ (1 + e) ^ 2 := by
      rw [show 2 * (e / (1 + e)) = e / (1 + e) + e / (1 + e) by ring, Real.exp_add, sq]
      exact mul_le_mul (exp_le_one_add he0) (exp_le_one_add he0) (Real.exp_pos _).le (by linarith)
    have h2 : Real.exp (-(y / (1 - y))) ≤ (1 - a) * (1 - g - 2 * b) - ρ₂ := by
      refine le_trans (exp_le_one_sub hy1) ?_
      rw [hydef]; nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  refine hL.trans ((Real.exp_le_exp.2 ?_).trans hR)
  have h1 : 8 / 5 * e ≤ 2 * (e / (1 + e)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  have h2 : y / (1 - y) ≤ 4 / 3 * y := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The arithmetic of the lower window: with small nonnegative tolerances and the linear condition
`hlin`, `(1 - e)^2 ((1 + a)(1 + 2b) + ρ₂) ≤ (1 - p - ρ₁)(1 - g)^2 e^{-4b}(1 - g - 2b - f)`. -/
private theorem lo_line_real {ρ₁ ρ₂ g b f a p e : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hg : 0 ≤ g)
    (hb : 0 ≤ b)
    (hf : 0 ≤ f) (ha : 0 ≤ a) (hp : 0 ≤ p) (he : e ≤ 1 / 4) (hz : p + ρ₁ ≤ 1 / 8) (hg1 : g ≤ 1 / 16)
    (hw : g + 2 * b + f ≤ 1 / 4)
    (hlin : a + 2 * b + ρ₂ + 8 / 7 * (p + ρ₁) + 32 / 15 * g + 4 * b +
      4 / 3 * (g + 2 * b + f) ≤ 2 * e) :
    (1 - e) ^ 2 * ((1 + a) * (1 + 2 * b) + ρ₂) ≤
      (1 - p - ρ₁) * (1 - g) ^ 2 * Real.exp (-(4 * b)) * (1 - g - 2 * b - f) := by
  set z := p + ρ₁ with hzdef
  set w := g + 2 * b + f with hwdef
  have hL : (1 - e) ^ 2 * ((1 + a) * (1 + 2 * b) + ρ₂) ≤
      Real.exp (-(2 * e) + (a + 2 * b + ρ₂)) := by
    rw [Real.exp_add]
    have h1 : (1 - e) ^ 2 ≤ Real.exp (-(2 * e)) := by
      calc (1 - e) ^ 2 ≤ Real.exp (-e) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by have := one_add_le_exp (-e); linarith) 2
        _ = Real.exp (-(2 * e)) := by rw [sq, ← Real.exp_add]; ring_nf
    have h2 : (1 + a) * (1 + 2 * b) + ρ₂ ≤ Real.exp (a + 2 * b + ρ₂) := by
      calc (1 + a) * (1 + 2 * b) + ρ₂ ≤ Real.exp a * Real.exp (2 * b) + ρ₂ := by
            gcongr <;> exact one_add_le_exp _
        _ = Real.exp (a + 2 * b) + ρ₂ := by rw [Real.exp_add]
        _ ≤ Real.exp (a + 2 * b + ρ₂) := exp_add_const_le (by positivity) hρ₂
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  have hz1 : z < 1 := by linarith
  have hg1' : g < 1 := by linarith
  have hw1 : w < 1 := by linarith
  have hR : Real.exp (-(z / (1 - z)) + 2 * -(g / (1 - g)) + -(4 * b) + -(w / (1 - w))) ≤
      (1 - p - ρ₁) * (1 - g) ^ 2 * Real.exp (-(4 * b)) * (1 - g - 2 * b - f) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have h1 : Real.exp (-(z / (1 - z))) ≤ 1 - p - ρ₁ := by
      have := exp_le_one_sub hz1; rw [hzdef] at this; linarith
    have h2 : Real.exp (2 * -(g / (1 - g))) ≤ (1 - g) ^ 2 := by
      rw [show 2 * -(g / (1 - g)) = -(g / (1 - g)) + -(g / (1 - g)) by ring, Real.exp_add, sq]
      exact mul_le_mul (exp_le_one_sub hg1') (exp_le_one_sub hg1') (Real.exp_pos _).le
        (by linarith)
    have h4 : Real.exp (-(w / (1 - w))) ≤ 1 - g - 2 * b - f := by
      have := exp_le_one_sub hw1; rw [hwdef] at this; linarith
    have h12 := mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
    have h123 : Real.exp (-(z / (1 - z))) * Real.exp (2 * -(g / (1 - g))) * Real.exp (-(4 * b)) ≤
        (1 - p - ρ₁) * (1 - g) ^ 2 * Real.exp (-(4 * b)) :=
      mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    exact mul_le_mul h123 h4 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le)
  refine hL.trans ((Real.exp_le_exp.2 ?_).trans hR)
  have h1 : z / (1 - z) ≤ 8 / 7 * z := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : g / (1 - g) ≤ 16 / 15 * g := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : w / (1 - w) ≤ 4 / 3 * w := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The smallness of the letters in standing: `0 < εs ≤ 1/28`, `kEigen εs ≤ 1/4`,
`kLogCoef εs ≤ 1/8`, `e kF εs ≤ 3 kF εs`, the clock tolerances inside `kEpsA εs`, the blend
tolerances inside `kEigen εs`, and `kAmpHold εs ≤ 1/4`. -/
private theorem letters_small (d : LeafData) (hst : GenStanding d) :
    0 < d.epsS ∧ d.epsS ≤ 1 / 28 ∧
    (0 ≤ d.L.kEigen * d.epsS ∧ d.L.kEigen * d.epsS ≤ 1 / 4) ∧
    (0 ≤ d.L.kLogCoef * d.epsS ∧ d.L.kLogCoef * d.epsS ≤ 1 / 8) ∧
    (0 ≤ d.L.kF * d.epsS ∧ Real.exp 1 * d.L.kF * d.epsS ≤ 3 * (d.L.kF * d.epsS)) ∧
    (0 ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS ∧ 0 ≤ d.L.kARate * d.W.CT * d.epsS ∧
      (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + 4 * (d.L.kARate * d.W.CT * d.epsS) ≤
        d.L.kEpsA * d.epsS) ∧
    2 * (d.L.kEpsA * d.epsS) + 4 * (d.L.kGrowthDrift * d.epsS) +
        8 * (d.L.blendInnerDrift d.W * d.epsS) + 3 * (d.L.kF * d.epsS) + 8 * d.epsS ≤
      d.L.kEigen * d.epsS ∧
    (0 ≤ d.L.kAmpHold * d.epsS ∧ d.L.kAmpHold * d.epsS ≤ 1 / 4) := by
  have hεs := hst.hεs
  have hL := hst.hL
  have hsm := hst.hsmall
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  have hCS := hst.hW.CS_gt
  have hkA := hL.kARate_pos
  refine ⟨hεs, by linarith [hsm.eps_28th], ⟨(mul_pos hL.kEigen_pos hεs).le, ?_⟩,
    ⟨(mul_pos hL.kLogCoef_pos hεs).le, ?_⟩, ⟨(mul_pos hL.kF_pos hεs).le, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨(mul_pos hL.kAmpHold_pos hεs).le, hsm.ampHold_quarter⟩⟩
  · linarith [hsm.eigen_eps]
  · linarith [hsm.logCoef_eps]
  · have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h0 : 0 ≤ d.L.kF * d.epsS := (mul_pos hL.kF_pos hεs).le
    nlinarith
  · have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  · rw [hCT]; positivity
  · have h := mul_le_mul_of_nonneg_right hst.hDom.kEpsA_dom2 hεs.le
    linarith
  · have h := mul_le_mul_of_nonneg_right hst.hDom.kEigen_domB hεs.le
    linarith

/-- The values of the box constants in standing: `rLoR = (1 - kLogCoef εs)(1 - kEigen εs)`,
`rHiR = (1 + kLogCoef εs)(1 + kEigen εs)`, the carried and blend drift tolerances, and the growth
windows on the tilt gap, the length, and the previous and old amplitudes. -/
private theorem fields_eq (d : LeafData) (hst : GenStanding d) :
    d.cB.rLoR = (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) ∧
    d.cB.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) ∧
    d.cB.carried.aPrevTolA =
      2 * ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS) ∧
    d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS ∧ d.cG.box.vthTopHiR = 1 ∧
    d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS ∧
    d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) ∧
    d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS ∧
    d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by
  have hB := TrackLettersOfStanding.cB_eq d hst
  have hG := RecoverGParent.box_eq_ofLetters d hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hG]; rfl
  · rw [hG]; rfl
  · rw [hG]; rfl
  · rw [hG]; rfl
  · rw [hG]; rfl
  · rw [hG]; rfl

/-- The frequency of the newest layer of the planting is the input frequency. -/
private theorem nlay_last_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) = (setupAt d.pd d.j).inp.Nlay := by
  rw [TrackLettersOfStanding.Nlay_eq]
  have h := ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j (Fin.last d.j)
  rw [Fin.val_last] at h
  exact h

/-- In standing the tilt scale `s_j` is positive, at most `εs` and `1/28`, `sin s_j > 0`,
`s_j ≤ (24/23) sin s_j` and `2 s_j ≤ π`. -/
private theorem tilt_facts (d : LeafData) (hst : GenStanding d) :
    0 < tiltScaleAt d.pd d.j ∧ tiltScaleAt d.pd d.j ≤ d.epsS ∧ tiltScaleAt d.pd d.j ≤ 1 / 28 ∧
      0 < Real.sin (tiltScaleAt d.pd d.j) ∧
      tiltScaleAt d.pd d.j ≤ 24 / 23 * Real.sin (tiltScaleAt d.pd d.j) ∧
      2 * tiltScaleAt d.pd d.j ≤ Real.pi := by
  obtain ⟨hs0, hsε, h28⟩ := TrackLettersOfStanding.scale_window d hst
  have hs28 : tiltScaleAt d.pd d.j ≤ 1 / 28 := by linarith
  have hπ := Real.pi_gt_three
  refine ⟨hs0, hsε, hs28, Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith),
    le_mul_sin hs0.le (by linarith), by linarith⟩

/-- In standing the base amplitude plus the old mass of the blend is at most
`(5/2) εs σ_{j-1}^2 sin s_j`. -/
private theorem restB_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ∧
    |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      5 / 2 * d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) := by
  obtain ⟨-, hA0⟩ := TrackLettersOfStanding.A0_le d hst
  have hOM := TrackLettersOfStanding.oldMassB_le d hst
  have hOM0 := TrackLettersOfStanding.oldMassB_nonneg d hst
  obtain ⟨_, -, -, _, hssin, -⟩ := tilt_facts d hst
  have hεs := hst.hεs
  refine ⟨add_nonneg (abs_nonneg _) hOM0, ?_⟩
  have hσ2 : 0 ≤ sigAt d.pd (d.j - 1) ^ 2 := sq_nonneg _
  have h1 : d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * (24 / 23 * Real.sin (tiltScaleAt d.pd d.j))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hssin hσ2) hεs.le
  nlinarith

/-- In standing the scheduled tilts of the layers `2 ≤ m ≤ j + 1` lie in `(0, εs]`. -/
theorem sTilt_le (d : LeafData) (hst : GenStanding d) {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ d.j + 1) :
    0 < d.S.sTilt d.P d.N1 d.k m ∧ d.S.sTilt d.P d.N1 d.k m ≤ d.epsS :=
  GrowthPlanting.sTilt_pos_le_of_pre (GrowthPlanting.PreStanding.of hst) h2 hm

/-- The planted slope in standing: `ustar` lies between `N / σ_{j-1}` divided by `sqrt(1 + 4 εs)`
and by `sqrt(1 - (kClock + 4 kRhoIncr) εs - 4 εs)`, the second radicand being positive. -/
private theorem ustar0_window (d : LeafData) (hst : GenStanding d) :
    0 < 1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS ∧
    (Real.sqrt (1 + 4 * d.epsS))⁻¹ * ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)) ≤
      ustarAt d.pd d.j ∧
    ustarAt d.pd d.j ≤ (Real.sqrt (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS))⁻¹ *
      ((setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  have hj := hst.one_le
  obtain ⟨hεs, _, ⟨_, he4⟩, -, -, ⟨hp0, hr0, hdom2⟩, hdomB, ⟨hh0, hh4⟩⟩ := letters_small d hst
  obtain ⟨hg0, hβ0, -, -⟩ := TrackLettersOfStanding.drift_small d hst
  have hφ0 : 0 ≤ d.L.kF * d.epsS := (mul_pos hst.hL.kF_pos hεs).le
  obtain ⟨-, -, -, -, -, -, -, -, -, haP, haO⟩ := fields_eq d hst
  have hσeq := TrackLettersOfStanding.sigAt_prev_eq d hst
  have hσ : 0 < d.S.sigma d.j := by rw [← hσeq]; exact TrackLettersOfStanding.sigAt_prev_pos d hst
  have hs_eq : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    TrackLettersOfStanding.tiltScaleAt_eq d
  obtain ⟨hs0, _, hs28, hsin0, hssin, hs2π⟩ := tilt_facts d hst
  change 0 < (Readout.stageSetup d.pd d.j).inp.sAngle at hs0
  change (Readout.stageSetup d.pd d.j).inp.sAngle ≤ 1 / 28 at hs28
  change 0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle at hsin0
  change (Readout.stageSetup d.pd d.j).inp.sAngle ≤
    24 / 23 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle at hssin
  change 2 * (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi at hs2π
  have hsπ : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by linarith
  have hNN := nlay_last_eq d
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
    rw [hNN]; exact TrackLettersOfStanding.Nlay_pos d hst
  have hX : 0 < d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    mul_pos (pow_pos hσ 2) hsin0
  have hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j :=
    (hst.idx d.j (Nat.lt_succ_self _)).2
  have hTol : d.C.aTolLand ≤ d.cG.box.aPrevR := by
    rw [hst.hCdef, haP]
    change d.L.kClock * d.epsS ≤ (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS
    have := mul_pos hst.hL.kRhoIncr_pos hεs
    linarith
  have hz2 : 0 < d.C.zeta2Floor := by rw [hst.hCdef]; exact hst.hW.zeta2Lo_pos
  have hOld : GrowthPlanting.OldAmpsAtPlanting d :=
    GrowthPlanting.oldAmpsAtPlanting_of_pre hpre
      (GrowthPlanting.oldAmps_lines_of_pre hpre hst.hL hst.hDom haO) hst.hL.kARate_pos.le
  have haOld : 0 ≤ 1 + d.cG.box.aOldR := by rw [haO]; linarith
  have hR := GrowthPlanting.massA_le hpre haOld
  rw [← hs_eq, haO] at hR
  have hR4 : |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      4 * d.epsS * (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    refine hR.trans ?_
    have h1 : d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)) ≤ 7 / 2 * d.epsS := by
      have := mul_le_mul_of_nonneg_left hh4 hεs.le; linarith
    have hσ2 : 0 ≤ d.S.sigma d.j ^ 2 := sq_nonneg _
    have h2 : d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle ≤
        d.S.sigma d.j ^ 2 * (24 / 23 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
      mul_le_mul_of_nonneg_left hssin hσ2
    have h3 : 0 ≤ d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle := by positivity
    calc d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)) *
          (d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle)
        ≤ 7 / 2 * d.epsS * (d.S.sigma d.j ^ 2 *
            (24 / 23 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ ≤ 4 * d.epsS * (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
          have :
              0 ≤
              d.epsS * (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
            mul_nonneg hεs.le hX.le
          linarith
  have hR0 : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    refine add_nonneg (abs_nonneg _) ?_
    unfold HitsFromBoxes.oldMass
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hfloorN : ((1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (1 * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
        (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≤
      Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) := by
    have hH := hst.hH
    have hidx' := hidx
    unfold HitsFromBoxes.oldMass
    simp_rw [GrowthPlanting.frozen_sig_eq]
    rw [hn] at hH hidx' ⊢
    have hang0 : 0 ≤ (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn]; exact hs0.le
    have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle ≤ Real.pi / 2 := by
      rw [← hn]; exact hsπ
    have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
        (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
          (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
      intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
    have ha := GrowthPlanting.acoef_top_x0_ge d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hH hidx'
      hTol hz2.le zero_le_one le_rfl hang0 hang1 hOld'
    unfold LeafData.pd at ha ⊢
    have e1 : (∑ x : Fin (n + 1 + 1), (if x.val + 2 ≤ n + 1 then
        (1 + d.cG.box.aOldR) * d.S.sigma (x.val + 1) ^ 2 else 0)) =
        ∑ i : Fin (n + 2), (if i.val + 2 ≤ n + 1 then
          (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma (i.val + 1) ^
              2 else 0) := rfl
    have e2 : d.S.sigma (n + 1) = (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 1) := rfl
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) ha
    congr 1
    ring
  rw [one_mul] at hfloorN
  have hD : 0 < 1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS := by linarith
  have haLo : 0 < (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS) *
      (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) /
      (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := div_pos (mul_pos hD hX) hNpos
  have hfl : (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS) *
      (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) /
      (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≤
      Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hNpos.le) hfloorN
    rw [haP]
    linarith
  have hup := GrowthPlanting.ustar0_le_of_pre hpre hidx haLo hfl
  have hlow := GrowthPlanting.ustar0_ge_of_pre hpre hidx hz2 hOld haLo hfl
  have hust : ustarAt d.pd d.j = (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := rfl
  refine ⟨hD, ?_, ?_⟩
  · rw [hust, ← hNN, hσeq]
    refine le_trans ?_ hlow
    apply Real.le_sqrt_of_sq_le
    have h14 : 0 < 1 + 4 * d.epsS := by linarith
    calc ((Real.sqrt (1 + 4 * d.epsS))⁻¹ *
          ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) / d.S.sigma d.j)) ^ 2
        = (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
            Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
          ((1 + 4 * d.epsS) * (d.S.sigma d.j ^ 2 *
            Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) /
            (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j)) := by grind
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (mul_pos hNpos hsin0).le
            (div_pos (by linarith) hNpos)
          apply div_le_div_of_nonneg_right _ hNpos.le
          linarith
  · rw [hust, ← hNN, hσeq]
    refine hup.trans (le_of_eq ?_)
    have hsq : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
          ((1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS) *
            (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) /
            (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j)) =
        ((Real.sqrt (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS))⁻¹ *
          ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) / d.S.sigma d.j)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hD.le]
      field_simp
    rw [hsq, Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (div_nonneg hNpos.le hσ.le))]

/-- In standing `(1 + kLogCoef εs) usHiBlend / ustar ≤ rHiR`. -/
theorem usHi_le (d : LeafData) (hst : GenStanding d) :
    (1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j / ustarAt d.pd d.j ≤
      d.cB.rHiR := by
  obtain ⟨hεs, _, ⟨he0, he4⟩, ⟨hμ0, _⟩, ⟨hφ0, hf3⟩, ⟨hp0, hr0, hdom2⟩, hdomB, -⟩ :=
    letters_small d hst
  obtain ⟨hg0, hβ0, hf0, _⟩ := TrackLettersOfStanding.drift_small d hst
  obtain ⟨-, hrHi, haP', hvD, hrD, hvLo, -, -, hχHi, -, -⟩ := fields_eq d hst
  obtain ⟨ha0, _⟩ := TrackLettersOfStanding.aPrevTolA_window d hst
  obtain ⟨hs0, _, _, hsin, _, hs2π⟩ := tilt_facts d hst
  have hσ := TrackLettersOfStanding.sigAt_prev_pos d hst
  have hN := TrackLettersOfStanding.Nlay_pos d hst
  have hX : 0 < sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) :=
    mul_pos (pow_pos hσ 2) hsin
  obtain ⟨-, hlow, -⟩ := ustar0_window d hst
  have h14 : 0 < 1 + 4 * d.epsS := by linarith
  have hc : 0 < (Real.sqrt (1 + 4 * d.epsS))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h14)
  have hu0 : 0 < ustarAt d.pd d.j := lt_of_lt_of_le (mul_pos hc (div_pos hN hσ)) hlow
  obtain ⟨_, hRB⟩ := restB_le d hst
  have hφeq := TrackLettersOfStanding.phiTopHiBlend_eq d hst
  have hcoef1 : 1 ≤ 1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS := by
    linarith
  have hangπ : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) *
      tiltScaleAt d.pd d.j ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_right
      (show 1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF *
        d.epsS ≤ 2 by linarith) hs0.le
    linarith
  have hφle : Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ≤
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) *
        Real.sin (tiltScaleAt d.pd d.j) := by
    rw [hφeq]
    exact BlendGammaOfStanding.sin_mul_le_mul_sin hcoef1 hs0.le hangπ
  have hφpos : 0 ≤ Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) := by
    rw [hφeq]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hs0.le) hangπ
  have hch : (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        Real.sin (tiltScaleAt d.pd d.j) ≤
      Real.sin ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        tiltScaleAt d.pd d.j) :=
    BlendGammaOfStanding.mul_sin_le_sin_mul (by linarith) (by linarith) hs0.le (by linarith)
  have hnumLo : ((1 - d.cB.carried.aPrevTolA) *
        (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) - 5 / 2 * d.epsS) *
        (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) ≤
      BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j := by
    unfold BlendEigenBand.numLoBlend
    rw [hvLo, hvD]
    have h1 := mul_le_mul_of_nonneg_left hch
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - d.cB.carried.aPrevTolA)
        (sq_nonneg (sigAt d.pd (d.j - 1))))
    have e : setupAt d.pd d.j = Readout.stageSetup d.pd d.j := rfl
    linarith
  have hline := hi_line_real (ρ₁ := 4 * d.epsS) (ρ₂ := 5 / 2 * d.epsS)
    (g := d.L.kGrowthDrift * d.epsS) (b := d.L.blendInnerDrift d.W * d.epsS)
    (f := Real.exp 1 * d.L.kF * d.epsS) (a := d.cB.carried.aPrevTolA) (e := d.L.kEigen * d.epsS)
    (by linarith) hg0 hβ0 hf0 ha0 he0 he4 (by rw [haP']; linarith) (by rw [haP']; linarith)
  have hD7 : 0 < (1 - d.cB.carried.aPrevTolA) *
      (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) -
        5 / 2 * d.epsS := by
    by_contra hneg
    have h1 : 0 < (1 + 4 * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
        Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) *
        (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) :=
      mul_pos (mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 2)) (Real.exp_pos _))
        (by linarith)
    have h2 : (1 + d.L.kEigen * d.epsS) ^ 2 * ((1 - d.cB.carried.aPrevTolA) *
        (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) -
          5 / 2 * d.epsS) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hneg)
    linarith
  refine BlendEigenBand.window_hi_of d.cG d.cB d.pd d.j hN ?_ hφpos
      (lt_of_lt_of_le (mul_pos hD7 hX) hnumLo)
    hu0 hc hσ ?_ (by linarith) hlow ?_
  · rw [hχHi]; exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [hrHi]; exact mul_nonneg (by linarith) (by linarith)
  · rw [hχHi, hrD, hrHi]
    have hexp : Real.exp (2 * (d.L.blendInnerDrift d.W * d.epsS)) ^ 2 =
        Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) := by rw [sq, ← Real.exp_add]; ring_nf
    have hK : 0 ≤ (1 + d.L.kLogCoef * d.epsS) ^ 2 *
        (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) :=
      mul_nonneg (sq_nonneg _) hX.le
    have hL2 : (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
        Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) *
        (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) ≤
        (1 + d.L.kEigen * d.epsS) ^ 2 * ((1 - d.cB.carried.aPrevTolA) *
          (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) -
            5 / 2 * d.epsS) /
          (1 + 4 * d.epsS) := by
      rw [le_div_iff₀ h14]
      calc _ = (1 + 4 * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
          Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) *
          (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) := by ring
        _ ≤ _ := hline
    calc ((1 + d.L.kLogCoef * d.epsS) * ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
            Real.exp (2 * (d.L.blendInnerDrift d.W * d.epsS))) * sigAt d.pd (d.j - 1)) ^ 2 *
          Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)
        ≤ ((1 + d.L.kLogCoef * d.epsS) * ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
            Real.exp (2 * (d.L.blendInnerDrift d.W * d.epsS))) * sigAt d.pd (d.j - 1)) ^ 2 *
          ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS) *
            Real.sin (tiltScaleAt d.pd d.j)) := mul_le_mul_of_nonneg_left hφle (sq_nonneg _)
      _ = ((1 + d.L.kLogCoef * d.epsS) ^ 2 *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) *
          ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
            Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) *
            (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * d.L.kF * d.epsS)) := by
          rw [← hexp]; ring
      _ ≤ ((1 + d.L.kLogCoef * d.epsS) ^ 2 *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) *
          ((1 + d.L.kEigen * d.epsS) ^ 2 * ((1 - d.cB.carried.aPrevTolA) *
            (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) -
              5 / 2 * d.epsS) /
            (1 + 4 * d.epsS)) := mul_le_mul_of_nonneg_left hL2 hK
      _ = ((1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) *
          (Real.sqrt (1 + 4 * d.epsS))⁻¹) ^ 2 *
          (((1 - d.cB.carried.aPrevTolA) *
            (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) -
              5 / 2 * d.epsS) *
            (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) := by
          rw [mul_pow, mul_pow ((1 + d.L.kLogCoef * d.epsS)), inv_pow, Real.sq_sqrt h14.le]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hnumLo (sq_nonneg _)

/-- In standing `rLoR ≤ (1 - kLogCoef εs) usLoBlend / ustar`. -/
theorem rLoR_le (d : LeafData) (hst : GenStanding d) :
    d.cB.rLoR ≤ (1 - d.L.kLogCoef * d.epsS) *
      BlendReadings.usLoBlend d.cG d.cB d.pd d.j
        (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j) /
        ustarAt d.pd d.j := by
  obtain ⟨hεs, _, ⟨_, he4⟩, ⟨_, hμ8⟩, ⟨hφ0, hf3⟩, ⟨hp0, hr0, hdom2⟩, hdomB, -⟩ :=
    letters_small d hst
  obtain ⟨hg0, hβ0, hf0, hw⟩ := TrackLettersOfStanding.drift_small d hst
  obtain ⟨hrLo, -, haP', hvD, hrD, -, hvHi, hχLo, -, -, -⟩ := fields_eq d hst
  obtain ⟨ha0, _⟩ := TrackLettersOfStanding.aPrevTolA_window d hst
  obtain ⟨hs0, hsε, _, hsin, _, hs2π⟩ := tilt_facts d hst
  have hσ := TrackLettersOfStanding.sigAt_prev_pos d hst
  have hN := TrackLettersOfStanding.Nlay_pos d hst
  have hX : 0 < sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) :=
    mul_pos (pow_pos hσ 2) hsin
  obtain ⟨hD, hlow, hup⟩ := ustar0_window d hst
  have h14 : 0 < 1 + 4 * d.epsS := by linarith
  have hc' : 0 < (Real.sqrt (1 + 4 * d.epsS))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h14)
  have hc : 0 < (Real.sqrt (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 hD)
  have hu0 : 0 < ustarAt d.pd d.j := lt_of_lt_of_le (mul_pos hc' (div_pos hN hσ)) hlow
  obtain ⟨hRB0, hRB⟩ := restB_le d hst
  have hφeq := TrackLettersOfStanding.phiTopLoBlend_eq d hst
  have hφge : (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) -
        Real.exp 1 * d.L.kF * d.epsS) * Real.sin (tiltScaleAt d.pd d.j) ≤
      Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
    rw [hφeq]
    exact BlendGammaOfStanding.mul_sin_le_sin_mul (by linarith) (by linarith) hs0.le (by linarith)
  have hφpos := (TrackLettersOfStanding.sin_phiTopLoBlend_pos d hst).le
  have hcoef1 : 1 ≤ 1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) := by linarith
  have hang2 : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j ≤
      2 * tiltScaleAt d.pd d.j :=
    mul_le_mul_of_nonneg_right
      (show 1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) ≤ 2 by linarith) hs0.le
  have hch : Real.sin ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j) ≤
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * Real.sin (tiltScaleAt d.pd d.j) :=
    BlendGammaOfStanding.sin_mul_le_mul_sin hcoef1 hs0.le (by linarith)
  have hchpos : 0 < Real.sin ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
      tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hs0) (by linarith [Real.pi_gt_three])
  have hnumHi : BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j ≤
      ((1 + d.cB.carried.aPrevTolA) *
        (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) + 5 / 2 * d.epsS) *
        (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) := by
    unfold BlendEigenBand.numHiBlend
    rw [hvHi, hvD]
    have h1 := mul_le_mul_of_nonneg_left hch
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + d.cB.carried.aPrevTolA)
        (sq_nonneg (sigAt d.pd (d.j - 1))))
    have e : setupAt d.pd d.j = Readout.stageSetup d.pd d.j := rfl
    linarith
  have hnumHipos : 0 < BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j := by
    unfold BlendEigenBand.numHiBlend
    rw [hvHi, hvD]
    have h1 : 0 < (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) * tiltScaleAt d.pd d.j) :=
      mul_pos (mul_pos (by linarith) (pow_pos hσ 2)) hchpos
    have e : setupAt d.pd d.j = Readout.stageSetup d.pd d.j := rfl
    linarith
  have hline := lo_line_real (ρ₁ := 4 * d.epsS) (ρ₂ := 5 / 2 * d.epsS)
    (g := d.L.kGrowthDrift * d.epsS) (b := d.L.blendInnerDrift d.W * d.epsS)
    (f := Real.exp 1 * d.L.kF * d.epsS) (a := d.cB.carried.aPrevTolA)
    (p := (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS) (e := d.L.kEigen * d.epsS)
    (by linarith) (by linarith) hg0 hβ0 hf0 ha0 hp0 he4 (by linarith) (by linarith) hw
    (by rw [haP']; linarith)
  refine BlendEigenBand.window_lo_of d.cG d.cB d.pd d.j hN ?_ hφpos hnumHipos hu0 hc hσ
      ?_ (by linarith)
    hup ?_
  · rw [hχLo]; exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [hrLo]; exact mul_nonneg (by linarith) (by linarith)
  · rw [hχLo, hrD, hrLo]
    have hexp : Real.exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS))) ^ 2 =
        Real.exp (-(4 * (d.L.blendInnerDrift d.W * d.epsS))) := by rw [sq, ← Real.exp_add]; ring_nf
    have hK : 0 ≤ (1 - d.L.kLogCoef * d.epsS) ^ 2 *
        (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) :=
      mul_nonneg (sq_nonneg _) hX.le
    have hL2 : (1 - d.L.kEigen * d.epsS) ^ 2 *
        ((1 + d.cB.carried.aPrevTolA) *
          (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) + 5 / 2 * d.epsS) /
          (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS) ≤
        (1 - d.L.kGrowthDrift * d.epsS) ^ 2 * Real.exp (-(4 * (d.L.blendInnerDrift d.W * d.epsS))) *
          (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) -
            Real.exp 1 * d.L.kF * d.epsS) := by
      rw [div_le_iff₀ hD]
      calc _ ≤ _ := hline
        _ = _ := by ring
    calc ((1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) *
            (Real.sqrt (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS))⁻¹) ^ 2 *
          BlendEigenBand.numHiBlend d.cG d.cB d.pd d.j
        ≤ ((1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) *
            (Real.sqrt (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS))⁻¹) ^ 2 *
          (((1 + d.cB.carried.aPrevTolA) *
            (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) + 5 / 2 * d.epsS) *
            (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) :=
          mul_le_mul_of_nonneg_left hnumHi (sq_nonneg _)
      _ = ((1 - d.L.kLogCoef * d.epsS) ^ 2 *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) *
          ((1 - d.L.kEigen * d.epsS) ^ 2 *
            ((1 + d.cB.carried.aPrevTolA) *
              (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS)) + 5 / 2 * d.epsS) /
            (1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS - 4 * d.epsS)) := by
          rw [mul_pow, mul_pow ((1 - d.L.kLogCoef * d.epsS)), inv_pow, Real.sq_sqrt hD.le]
          field_simp
      _ ≤ ((1 - d.L.kLogCoef * d.epsS) ^ 2 *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) *
          ((1 - d.L.kGrowthDrift * d.epsS) ^ 2 *
            Real.exp (-(4 * (d.L.blendInnerDrift d.W * d.epsS))) *
            (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) -
              Real.exp 1 * d.L.kF * d.epsS)) := mul_le_mul_of_nonneg_left hL2 hK
      _ = ((1 - d.L.kLogCoef * d.epsS) * ((1 - d.L.kGrowthDrift * d.epsS) *
            Real.exp (-(2 * (d.L.blendInnerDrift d.W * d.epsS)))) * sigAt d.pd (d.j - 1)) ^ 2 *
          ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) -
            Real.exp 1 * d.L.kF * d.epsS) * Real.sin (tiltScaleAt d.pd d.j)) := by
          rw [← hexp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hφge (sq_nonneg _)

end AffineCore.Skeleton.StageAux.TrackLettersEigen

end
