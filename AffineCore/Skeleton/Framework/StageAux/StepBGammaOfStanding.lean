/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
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
# The rate window of step B in standing

During the blend the growth rate `sqrt(a b)` of the newest layer must stay within `kGamma εs` of
`Γ`. `gam_lo_of_standing` and `gam_hi_of_standing` prove this over the whole blend boxes, from the
floor and ceiling of `a` and `b` in the boxes, the values of the box constants (`records`,
`aPrevTolA_le`), and the room `kGamma_room` left by the letters. The sine comparisons
`mul_sin_le_sin_mul` and `sin_mul_le_mul_sin` and the product estimate `prod_lo_abstract` do the
arithmetic.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.StepBGammaOfStanding

open Leaves Protocol BoxesGeneric TrackLettersOfStanding

/-- `c sin x ≤ sin(c x)` for `0 ≤ c ≤ 1` and `0 ≤ x ≤ π`, by concavity of the sine. -/
theorem mul_sin_le_sin_mul {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) :
    c * Real.sin x ≤ Real.sin (c * x) := by
  have h := (strictConcaveOn_sin_Icc.concaveOn).2 (show x ∈ Icc 0 Real.pi from ⟨hx0, hxπ⟩)
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) hc0 (show 0 ≤ 1 - c by linarith)
    (show c + (1 - c) = 1 by ring)
  simpa [smul_eq_mul] using h

/-- `sin(c x) ≤ c sin x` for `c ≥ 1`, `x ≥ 0` and `c x ≤ π`. -/
theorem sin_mul_le_mul_sin {c x : ℝ} (hc1 : 1 ≤ c) (hx0 : 0 ≤ x) (hcx : c * x ≤ Real.pi) :
    Real.sin (c * x) ≤ c * Real.sin x := by
  have hc0 : 0 < c := by linarith
  have h := mul_sin_le_sin_mul (c := 1 / c) (x := c * x) (by positivity)
    (by rw [div_le_one hc0]; exact hc1) (by positivity) hcx
  rw [show 1 / c * (c * x) = x by field_simp] at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0] at h
  linarith [mul_comm (Real.sin x) c]

/-- In standing `(19/20) s_j ≤ sin s_j` for the tilt scale. -/
theorem sin_scale_ge' (d : LeafData) (hst : GenStanding d) :
    19 / 20 * tiltScaleAt d.pd d.j ≤ Real.sin (tiltScaleAt d.pd d.j) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have h := Real.sin_gt_sub_cube hs0
  have hs1 : tiltScaleAt d.pd d.j ≤ 1 / 28 := by linarith
  have : tiltScaleAt d.pd d.j ^ 3 ≤ tiltScaleAt d.pd d.j * (1 / 28) ^ 2 := by
    have : tiltScaleAt d.pd d.j ^ 2 ≤ (1 / 28) ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
    nlinarith
  nlinarith

/-- The values of the box constants used here in standing: `aPrevTolA = 2 blendAPrevTol`, the blend
drifts `2 blendInnerDrift εs`, `phiPrevR = e kF εs`, and the growth windows
`vthTopLoR = 1 - kGrowthDrift εs`, `vthTopHiR = 1`, `chiLoR = 1 - kGrowthDrift εs`,
`chiHiR = 1 + 2 kGrowthDrift εs`. -/
private theorem records (d : LeafData) (hst : GenStanding d) :
    d.cB.carried.aPrevTolA = 2 * BoxesGeneric.blendAPrevTol d.W d.L d.epsS ∧
    d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS ∧
    d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS ∧
    d.cG.box.vthTopHiR = 1 ∧
    d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS ∧
    d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [hst.hcBeq]; rfl)
    | (rw [hst.hcGeq]; rfl)

/-- In standing `0 ≤ aPrevTolA ≤ 2 kEpsA εs` and `aPrevTolA ≤ 1/2` for the blend constants. -/
private theorem aPrevTolA_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.carried.aPrevTolA ∧ d.cB.carried.aPrevTolA ≤ 2 * d.L.kEpsA * d.epsS ∧
      d.cB.carried.aPrevTolA ≤ 1 / 2 := by
  obtain ⟨h0, h2⟩ := aPrevTolA_window d hst
  refine ⟨h0, ?_, h2⟩
  rw [(records d hst).1]
  unfold blendAPrevTol growthAPrevTol
  have hd := hst.hDom.kEpsA_dom2
  have hεs := hst.hεs.le
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
  have ha := hst.hL.kARate_pos.le
  nlinarith [mul_le_mul_of_nonneg_right hd hεs, mul_nonneg (mul_nonneg ha hCT) hεs]

/-- In standing the tolerances add up to at most `kGamma εs`:
`(2 kEpsA + 5 kGrowthDrift + 8 blendInnerDrift + e kF + 40/19) εs ≤ kGamma εs ≤ 1/2`. -/
private theorem kGamma_room (d : LeafData) (hst : GenStanding d) :
    (2 * d.L.kEpsA + 5 * d.L.kGrowthDrift + 8 * d.L.blendInnerDrift d.W +
      Real.exp 1 * d.L.kF + 40 / 19) * d.epsS ≤
        d.L.kGamma * d.epsS ∧
      0 ≤ d.L.kGamma * d.epsS ∧ d.L.kGamma * d.epsS ≤ 1 / 2 := by
  have hd := hst.hDom.kGamma_domB
  have hεs := hst.hεs.le
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hF := hst.hL.kF_pos.le
  refine ⟨?_, mul_nonneg hst.hL.kGamma_pos.le hεs, hst.hsmall.gamma_half⟩
  have : 2 * d.L.kEpsA + 5 * d.L.kGrowthDrift + 8 * d.L.blendInnerDrift d.W + Real.exp 1 * d.L.kF +
      40 / 19 ≤ d.L.kGamma := by
    nlinarith
  exact mul_le_mul_of_nonneg_right this hεs

/-- The product estimate behind the floor of `a b`: if the small quantities `A`, `G`, `B`, `F`, `E`
are nonnegative with `G + 2B + F ≤ 1/4`, `E ≤ 1/28` and `A + 5G + 8B + F + (40/19) E ≤ K ≤ 1/2`,
then `(1 - K)^2` is at most the product of the three lower factors. -/
private theorem prod_lo_abstract {A G B F E K : ℝ} (hA0 : 0 ≤ A) (hAh : A ≤ 1 / 2)
    (hG0 : 0 ≤ G) (hB0 : 0 ≤ B)
    (hF0 : 0 ≤ F) (hdrift : G + 2 * B + F ≤ 1 / 4) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 28) (hK0 : 0 ≤ K)
    (hKh : K ≤ 1 / 2) (hsum : A + 5 * G + 8 * B + F + 40 / 19 * E ≤ K) :
    (1 - K) ^ 2 ≤ ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) * ((1 - 3 * G) * (1 - 4 * B)) *
      (1 - G - 2 * B - F) := by
  have hf1 : 0 ≤ (1 - A) * (1 - G - 2 * B) - 40 / 19 * E := by nlinarith
  have c1 : 1 - (A + G + 2 * B + 40 / 19 * E) ≤ (1 - A) * (1 - G - 2 * B) - 40 / 19 * E := by
    nlinarith
  have c2 : 1 - (3 * G + 4 * B) ≤ (1 - 3 * G) * (1 - 4 * B) := by nlinarith
  have hx10 : 0 ≤ A + G + 2 * B + 40 / 19 * E := by linarith
  have hx20 : 0 ≤ 3 * G + 4 * B := by linarith
  have hx30 : 0 ≤ G + 2 * B + F := by linarith
  have c12 : 1 - (A + G + 2 * B + 40 / 19 * E) - (3 * G + 4 * B) ≤
      ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) * ((1 - 3 * G) * (1 - 4 * B)) := by
    have step1 := mul_le_mul c1 c2 (by linarith) hf1
    have h0 : 0 ≤ (A + G + 2 * B + 40 / 19 * E) * (3 * G + 4 * B) := mul_nonneg hx10 hx20
    nlinarith
  have c123 : 1 - (A + G + 2 * B + 40 / 19 * E) - (3 * G + 4 * B) - (G + 2 * B + F) ≤
      ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) * ((1 - 3 * G) * (1 - 4 * B)) *
        (1 - G - 2 * B - F) := by
    have h13 : 0 ≤ 1 - (G + 2 * B + F) := by linarith
    have step1 := mul_le_mul_of_nonneg_right c12 h13
    have h0 : 0 ≤ (A + G + 2 * B + 40 / 19 * E + (3 * G + 4 * B)) * (G + 2 * B + F) :=
      mul_nonneg (add_nonneg hx10 hx20) hx30
    have e3 : 1 - G - 2 * B - F = 1 - (G + 2 * B + F) := by ring
    rw [e3]; nlinarith
  have hK2 : K ^ 2 ≤ K * (1 / 2) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hKh hK0
  nlinarith

/-- In standing, the floor of `sqrt(a b)` over the blend boxes is at least `(1 - kGamma εs) Γ`. -/
theorem gam_lo_of_standing (d : LeafData) (hst : GenStanding d) :
    (1 - d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam ≤
      Real.sqrt (RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j *
        BlendReadings.bLoBlend d.cG d.cB d.pd d.j) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have hε0 := hst.hεs.le
  obtain ⟨hA0, hA2, hAh⟩ := aPrevTolA_le d hst
  obtain ⟨hKdom, hK0, hKh⟩ := kGamma_room d hst
  obtain ⟨hG0, hB0, hF0, hdrift⟩ := drift_small d hst
  obtain ⟨hra, hrv, hrr, hrp, hrlo, _, hrcl, hrch⟩ := records d hst
  have hN := Nlay_pos d hst
  have hGam := Gam_eq_sigma_mul_sin d hst
  have hsin := sin_scale_ge' d hst
  obtain ⟨_, hA0le⟩ := A0_le d hst
  have hold := oldMassB_le d hst
  set σ := sigAt d.pd (d.j - 1)
  set s := tiltScaleAt d.pd d.j
  set E := d.epsS with hEdef
  set A := d.cB.carried.aPrevTolA
  set G := d.L.kGrowthDrift * d.epsS with hGdef
  set B := d.L.blendInnerDrift d.W * d.epsS with hBdef
  set F := Real.exp 1 * d.L.kF * d.epsS with hFdef
  set K := d.L.kGamma * d.epsS with hKdef
  set N := (setupAt d.pd d.j).inp.Nlay with hNdef
  have hsins : 0 < Real.sin s := by nlinarith
  have hsπ : s ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hnum : σ ^ 2 * Real.sin s * ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) ≤
      (1 - A) * σ ^ 2 * Real.sin ((1 - G - 2 * B) * s) - |(setupAt d.pd d.j).P.A0| -
        RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
    have hv := mul_sin_le_sin_mul (c := 1 - G - 2 * B)
        (x := s) (by linarith) (by linarith) hs0.le hsπ
    have h1 : (1 - A) * σ ^ 2 * ((1 - G - 2 * B) * Real.sin s) ≤
        (1 - A) * σ ^ 2 * Real.sin ((1 - G - 2 * B) * s) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (by linarith) (sq_nonneg _))
    have h2 : |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
        40 / 19 * E * (σ ^ 2 * Real.sin s) := by
      have h3 : E * (σ ^ 2 * s) ≤ E * (σ ^ 2 * (20 / 19 * Real.sin s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hε0
      have e : 40 / 19 * E * (σ ^ 2 * Real.sin s) =
          2 * (E * (σ ^ 2 * (20 / 19 * Real.sin s))) := by ring
      rw [e]; linarith
    have e : σ ^ 2 * Real.sin s * ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) =
        (1 - A) * σ ^ 2 * ((1 - G - 2 * B) * Real.sin s) -
          40 / 19 * E * (σ ^ 2 * Real.sin s) := by ring
    rw [e]; linarith
  have hrat : (1 - 3 * G) * (1 - 4 * B) ≤
      (1 - G) * Real.exp (-(2 * B)) / ((1 + 2 * G) * Real.exp (2 * B)) := by
    rw [le_div_iff₀ (by positivity)]
    have he : 1 - 4 * B ≤ Real.exp (-(2 * B)) * Real.exp (-(2 * B)) := by
      rw [← Real.exp_add]; have := Real.add_one_le_exp (-(2 * B) + -(2 * B)); linarith
    have h14 : 0 ≤ 1 - 4 * B := by linarith
    have hg : (1 - 3 * G) * (1 + 2 * G) ≤ 1 - G := by
      have e : (1 - 3 * G) * (1 + 2 * G) = 1 - G - 6 * G ^ 2 := by ring
      rw [e]; linarith [sq_nonneg G]
    calc (1 - 3 * G) * (1 - 4 * B) * ((1 + 2 * G) * Real.exp (2 * B))
        = ((1 - 3 * G) * (1 + 2 * G)) * ((1 - 4 * B) * Real.exp (2 * B)) := by ring
      _ ≤ (1 - G) * ((Real.exp (-(2 * B)) * Real.exp (-(2 * B))) * Real.exp (2 * B)) := by
          refine mul_le_mul hg (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
            (mul_nonneg h14 (Real.exp_pos _).le) (by linarith)
      _ = (1 - G) * Real.exp (-(2 * B)) := by cas
  have hphi : (1 - G - 2 * B - F) * Real.sin s ≤ Real.sin ((1 - G - 2 * B - F) * s) :=
    mul_sin_le_sin_mul (by linarith) (by linarith) hs0.le hsπ
  have hE28' : E ≤ 1 / 28 := by rw [hEdef]; linarith
  have hf1 : 0 ≤ (1 - A) * (1 - G - 2 * B) - 40 / 19 * E := by
    have : 1 / 2 * (3 / 4) ≤ (1 - A) * (1 - G - 2 * B) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hf2 : 0 ≤ (1 - 3 * G) * (1 - 4 * B) := mul_nonneg (by linarith) (by linarith)
  have hf3 : 0 ≤ (1 - G - 2 * B - F) * Real.sin s := mul_nonneg (by linarith) hsins.le
  have hσs : 0 ≤ σ ^ 2 * Real.sin s := by positivity
  have hsum : A + 5 * G + 8 * B + F + 40 / 19 * E ≤ K := by linarith
  have hPK : (1 - K) ^ 2 ≤ ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) * ((1 - 3 * G) * (1 - 4 * B)) *
      (1 - G - 2 * B - F) :=
    prod_lo_abstract hA0 hAh hG0 hB0 hF0 hdrift hε0 hE28' hK0 hKh hsum
  have hprod0 : RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j * BlendReadings.bLoBlend d.cG
      d.cB d.pd d.j =
      ((1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
            Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) -
          |(setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
        (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) /
              (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA)) *
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
    have hN0 : (setupAt d.pd d.j).inp.Nlay ≠ 0 := hN.ne'
    unfold RecoverBPampBoxes.acoefLoBlend BlendReadings.bLoBlend
    field_simp
  have hprod : RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j * BlendReadings.bLoBlend d.cG
      d.cB d.pd d.j =
      ((1 - A) * σ ^ 2 * Real.sin ((1 - G - 2 * B) * s) - |(setupAt d.pd d.j).P.A0| -
          RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
        ((1 - G) * Real.exp (-(2 * B)) / ((1 + 2 * G) * Real.exp (2 * B))) *
        Real.sin ((1 - G - 2 * B - F) * s) := by
    rw [hprod0]
    unfold BlendReadings.phiTopLoBlend
    rw [hrv, hrr, hrp, hrlo, hrcl, hrch]
  have hP : σ ^ 2 * Real.sin s * ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) *
        ((1 - 3 * G) * (1 - 4 * B)) * ((1 - G - 2 * B - F) * Real.sin s) ≤
      RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j * BlendReadings.bLoBlend d.cG
        d.cB d.pd d.j := by
    rw [hprod]
    refine mul_le_mul (mul_le_mul hnum hrat hf2 (le_trans (mul_nonneg hσs hf1) hnum)) hphi hf3 ?_
    exact le_trans (mul_nonneg (mul_nonneg hσs hf1) hf2)
      (mul_le_mul hnum hrat hf2 (le_trans (mul_nonneg hσs hf1) hnum))
  have hΓ0 : 0 ≤ (1 - K) * (setupAt d.pd d.j).inp.Gam := by
    rw [hGam]; exact mul_nonneg (by linarith) (mul_nonneg hσ.le hsins.le)
  rw [← Real.sqrt_sq hΓ0]
  refine Real.sqrt_le_sqrt ?_
  rw [hGam]
  calc ((1 - K) * (σ * Real.sin s)) ^ 2 = (1 - K) ^ 2 * (σ ^ 2 * Real.sin s * Real.sin s) := by ring
    _ ≤ ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) * ((1 - 3 * G) * (1 - 4 * B)) *
        (1 - G - 2 * B - F) *
        (σ ^ 2 * Real.sin s * Real.sin s) :=
          mul_le_mul_of_nonneg_right hPK (mul_nonneg hσs hsins.le)
    _ = σ ^ 2 * Real.sin s * ((1 - A) * (1 - G - 2 * B) - 40 / 19 * E) *
        ((1 - 3 * G) * (1 - 4 * B)) * ((1 - G - 2 * B - F) * Real.sin s) := by ring
    _ ≤ _ := hP

/-- In standing, the ceiling of `sqrt(a b)` over the blend boxes is at most `(1 + kGamma εs) Γ`. -/
theorem gam_hi_of_standing (d : LeafData) (hst : GenStanding d) :
    Real.sqrt (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j *
      BlendReadings.bHiBlend d.cG d.cB d.pd d.j) ≤
      (1 + d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have hε0 := hst.hεs.le
  obtain ⟨hA0, hA2, hAh⟩ := aPrevTolA_le d hst
  obtain ⟨hKdom, hK0, hKh⟩ := kGamma_room d hst
  obtain ⟨hG0, hB0, hF0, hdrift⟩ := drift_small d hst
  obtain ⟨hra, hrv, hrr, hrp, hrlo, hrhi, hrcl, hrch⟩ := records d hst
  have hN := Nlay_pos d hst
  have hGam := Gam_eq_sigma_mul_sin d hst
  have hsin := sin_scale_ge' d hst
  obtain ⟨_, hA0le⟩ := A0_le d hst
  have hold := oldMassB_le d hst
  have holdnn := oldMassB_nonneg d hst
  set σ := sigAt d.pd (d.j - 1)
  set s := tiltScaleAt d.pd d.j
  set E := d.epsS with hEdef
  set A := d.cB.carried.aPrevTolA
  set G := d.L.kGrowthDrift * d.epsS with hGdef
  set B := d.L.blendInnerDrift d.W * d.epsS with hBdef
  set F := Real.exp 1 * d.L.kF * d.epsS with hFdef
  set K := d.L.kGamma * d.epsS with hKdef
  set N := (setupAt d.pd d.j).inp.Nlay with hNdef
  have hsins : 0 < Real.sin s := by nlinarith
  have hcs1 : (1 + 2 * B) * s ≤ Real.pi := by
    have : (1 + 2 * B) * s ≤ 2 * 1 := mul_le_mul (by linarith) (by linarith) hs0.le (by norm_num)
    linarith [Real.pi_gt_three]
  have hcs2 : (1 + 2 * B + F) * s ≤ Real.pi := by
    have : (1 + 2 * B + F) * s ≤ 2 * 1 :=
      mul_le_mul (by linarith) (by linarith) hs0.le (by norm_num)
    linarith [Real.pi_gt_three]
  have hnum : (1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) + |(setupAt d.pd d.j).P.A0| +
        RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      σ ^ 2 * Real.sin s * ((1 + A) * (1 + 2 * B) + 40 / 19 * E) := by
    have hv := sin_mul_le_mul_sin (c := 1 + 2 * B) (x := s) (by linarith) hs0.le hcs1
    have h1 : (1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) ≤
        (1 + A) * σ ^ 2 * ((1 + 2 * B) * Real.sin s) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have h2 : |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
        40 / 19 * E * (σ ^ 2 * Real.sin s) := by
      have h3 : E * (σ ^ 2 * s) ≤ E * (σ ^ 2 * (20 / 19 * Real.sin s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hε0
      have e : 40 / 19 * E * (σ ^ 2 * Real.sin s) =
          2 * (E * (σ ^ 2 * (20 / 19 * Real.sin s))) := by ring
      rw [e]; linarith
    have e : σ ^ 2 * Real.sin s * ((1 + A) * (1 + 2 * B) + 40 / 19 * E) =
        (1 + A) * σ ^ 2 * ((1 + 2 * B) * Real.sin s) + 40 / 19 * E * (σ ^ 2 * Real.sin s) := by ring
    rw [e]; linarith
  have hnum0 : 0 ≤ (1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) + |(setupAt d.pd d.j).P.A0| +
      RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
    have : 0 ≤ Real.sin ((1 + 2 * B) * s) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hcs1
    positivity
  have hrat : (1 + 2 * G) * Real.exp (2 * B) / ((1 - G) * Real.exp (-(2 * B))) ≤
      Real.exp (4 * G + 4 * B) := by
    have h1G : 0 < 1 - G := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hinv : 1 + 2 * G ≤ Real.exp (4 * G) * (1 - G) := by
      have e1 : 1 + 2 * G ≤ (1 + 4 * G) * (1 - G) := by
        have h0 : 0 ≤ G * (1 - 4 * G) := mul_nonneg hG0 (by linarith)
        have e : (1 + 4 * G) * (1 - G) = 1 + 2 * G + G * (1 - 4 * G) := by ring
        rw [e]; linarith
      have e2 : 1 + 4 * G ≤ Real.exp (4 * G) := by have := Real.add_one_le_exp (4 * G); linarith
      exact e1.trans (mul_le_mul_of_nonneg_right e2 h1G.le)
    calc (1 + 2 * G) * Real.exp (2 * B) ≤ Real.exp (4 * G) * (1 - G) * Real.exp (2 * B) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = Real.exp (4 * G + 4 * B) * ((1 - G) * Real.exp (-(2 * B))) := by
          have hx : Real.exp (4 * G + 4 * B) * Real.exp (-(2 * B)) =
              Real.exp (4 * G) * Real.exp (2 * B) := by
            cas
          calc Real.exp (4 * G) * (1 - G) * Real.exp (2 * B) =
                (1 - G) * (Real.exp (4 * G) * Real.exp (2 * B)) := by ring
            _ = (1 - G) * (Real.exp (4 * G + 4 * B) * Real.exp (-(2 * B))) := by rw [hx]
            _ = _ := by ring
  have hrat0 : 0 ≤ (1 + 2 * G) * Real.exp (2 * B) / ((1 - G) * Real.exp (-(2 * B))) := by
    have : 0 < 1 - G := by linarith
    positivity
  have hphi : Real.sin ((1 + 2 * B + F) * s) ≤ (1 + 2 * B + F) * Real.sin s :=
    sin_mul_le_mul_sin (by linarith) hs0.le hcs2
  have hphi0 : 0 ≤ Real.sin ((1 + 2 * B + F) * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hcs2
  have hS : (1 + A) * (1 + 2 * B) + 40 / 19 * E ≤ Real.exp (A + 2 * B + 40 / 19 * E) := by
    have e1 := Real.add_one_le_exp A
    have e2 := Real.add_one_le_exp (2 * B)
    have e3 := Real.add_one_le_exp (40 / 19 * E)
    have h12 : (1 + A) * (1 + 2 * B) ≤ Real.exp A * Real.exp (2 * B) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
    have h1 : 1 ≤ Real.exp A * Real.exp (2 * B) := by
      have : 1 ≤ (1 + A) * (1 + 2 * B) := by
        have e : (1 + A) * (1 + 2 * B) = 1 + (A + 2 * B + 2 * (A * B)) := by ring
        rw [e]; have : 0 ≤ A * B := mul_nonneg hA0 hB0; linarith
      exact this.trans h12
    rw [Real.exp_add, Real.exp_add]
    set P := Real.exp A * Real.exp (2 * B) with hPdef
    have hcE : 0 ≤ 40 / 19 * E := by positivity
    have h4 : 40 / 19 * E ≤ P * (40 / 19 * E) := le_mul_of_one_le_left hcE h1
    have h5 : P * (1 + 40 / 19 * E) ≤ P * Real.exp (40 / 19 * E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hPdef]; positivity)
    calc (1 + A) * (1 + 2 * B) + 40 / 19 * E ≤ P + P * (40 / 19 * E) := add_le_add h12 h4
      _ = P * (1 + 40 / 19 * E) := by ring
      _ ≤ P * Real.exp (40 / 19 * E) := h5
  have hT : (1 + 2 * B + F) ≤ Real.exp (2 * B + F) := by
    have := Real.add_one_le_exp (2 * B + F); linarith
  have hexp : Real.exp (A + 2 * B + 40 / 19 * E) * Real.exp (4 * G + 4 * B) * Real.exp (2 * B + F) ≤
      Real.exp K := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (2 * d.L.kEpsA + 5 * d.L.kGrowthDrift + 8 * d.L.blendInnerDrift d.W +
        Real.exp 1 * d.L.kF + 40 / 19) * d.epsS =
        2 * d.L.kEpsA * d.epsS + 5 * G + 8 * B + F + 40 / 19 * E := by
          rw [hGdef, hBdef, hFdef, hEdef]; ring
    rw [this] at hKdom
    linarith
  have heK : Real.exp K ≤ (1 + K) ^ 2 := by cega
  have hprod0 : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j * BlendReadings.bHiBlend d.cG
      d.cB d.pd d.j =
      ((1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
            Real.sin ((d.cG.box.vthTopHiR + d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) +
          |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
        (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA /
              (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA))) *
        Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) := by
    have hN0 : (setupAt d.pd d.j).inp.Nlay ≠ 0 := hN.ne'
    unfold RecoverBPampBoxes.acoefHiBlend BlendReadings.bHiBlend
    field_simp
  have hprod : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j * BlendReadings.bHiBlend d.cG
      d.cB d.pd d.j =
      ((1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) + |(setupAt d.pd d.j).P.A0| +
          RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
        ((1 + 2 * G) * Real.exp (2 * B) / ((1 - G) * Real.exp (-(2 * B)))) *
        Real.sin ((1 + 2 * B + F) * s) := by
    rw [hprod0]
    unfold BlendReadings.phiTopHiBlend
    rw [hrv, hrr, hrp, hrhi, hrcl, hrch]
  have hP : RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j * BlendReadings.bHiBlend d.cG
      d.cB d.pd d.j ≤
      ((1 + K) * (σ * Real.sin s)) ^ 2 := by
    rw [hprod]
    have hσs : 0 ≤ σ ^ 2 * Real.sin s := mul_nonneg (sq_nonneg _) hsins.le
    have step1 : ((1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) + |(setupAt d.pd d.j).P.A0| +
            RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
          ((1 + 2 * G) * Real.exp (2 * B) / ((1 - G) * Real.exp (-(2 * B)))) ≤
        (σ ^ 2 * Real.sin s * ((1 + A) * (1 + 2 * B) + 40 / 19 * E)) * Real.exp (4 * G + 4 * B) :=
      mul_le_mul hnum hrat hrat0 (le_trans hnum0 hnum)
    have step2 : ((1 + A) * σ ^ 2 * Real.sin ((1 + 2 * B) * s) + |(setupAt d.pd d.j).P.A0| +
            RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
          ((1 + 2 * G) * Real.exp (2 * B) / ((1 - G) * Real.exp (-(2 * B)))) *
          Real.sin ((1 + 2 * B + F) * s) ≤
        (σ ^ 2 * Real.sin s * ((1 + A) * (1 + 2 * B) + 40 / 19 * E)) * Real.exp (4 * G + 4 * B) *
          ((1 + 2 * B + F) * Real.sin s) :=
      mul_le_mul step1 hphi hphi0 (mul_nonneg (le_trans hnum0 hnum) (Real.exp_pos _).le)
    refine step2.trans ?_
    calc (σ ^ 2 * Real.sin s * ((1 + A) * (1 + 2 * B) + 40 / 19 * E)) * Real.exp (4 * G + 4 * B) *
          ((1 + 2 * B + F) * Real.sin s)
        = (σ ^ 2 * Real.sin s * Real.sin s) *
          (((1 + A) * (1 + 2 * B) + 40 / 19 * E) * Real.exp (4 * G + 4 * B) * (1 + 2 * B + F)) := by
            ring
      _ ≤ (σ ^ 2 * Real.sin s * Real.sin s) *
          (Real.exp (A + 2 * B + 40 / 19 * E) * Real.exp (4 * G + 4 * B) *
            Real.exp (2 * B + F)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hσs hsins.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le) hT (by linarith)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ (σ ^ 2 * Real.sin s * Real.sin s) * (1 + K) ^ 2 :=
          mul_le_mul_of_nonneg_left (hexp.trans heK) (mul_nonneg hσs hsins.le)
      _ = ((1 + K) * (σ * Real.sin s)) ^ 2 := by ring
  have hΓ0 : 0 ≤ (1 + K) * (setupAt d.pd d.j).inp.Gam := by
    rw [hGam]; exact mul_nonneg (by linarith) (mul_nonneg hσ.le hsins.le)
  rw [← Real.sqrt_sq hΓ0, hGam]
  exact Real.sqrt_le_sqrt hP

end AffineCore.Skeleton.StageAux.StepBGammaOfStanding

end
