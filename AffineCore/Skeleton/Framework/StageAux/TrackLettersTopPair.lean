/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GExpansionArith
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

public import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
public import AffineCore.Skeleton.Framework.StageAux.BlendEigenBand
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
# The top-pair letter of the tracking

`topPair_le` proves the top-pair letter of the tracking of step B in standing: the ceiling of the
slope over the blend boxes, widened by `kLogCoef εs`, is at most `(1 + kTopPair εs) N / σ_{j-1}`.
The proof bounds the numerator of the eigen slope from below (`numLo_ge_lin`) and the top tilt from
above (`sin_phiTopHi_le_lin`), and `core` absorbs the product of tolerances.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.TrackLettersTopPair

open Leaves Protocol BoxesGeneric StageAnalysis TrackLettersOfStanding

/-- `e^{-(3/2) y} ≤ 1 - y` for `0 ≤ y ≤ 1/2`. -/
private theorem exp_neg_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    Real.exp (-(3 / 2 * y)) ≤ 1 - y := by
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2 * y)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ (1 - y) * (1 + 3 / 2 * y + (3 / 2 * y) ^ 2 / 2) := by nlinarith
    _ ≤ (1 - y) * Real.exp (3 / 2 * y) := mul_le_mul_of_nonneg_left hq (by linarith)

/-- `e^{(4/5) T} ≤ 1 + T` for `0 ≤ T ≤ 1/4`. -/
private theorem exp_le_one_add {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4) :
    Real.exp (4 / 5 * T) ≤ 1 + T := by
  cega

/-- The arithmetic of the top-pair letter: with small nonnegative tolerances and the exponent
condition `hexp`,
`(1 + μ)^2 (1 + 2g)^2 e^{4b}(1 + 2b + e f) ≤ (1 + T)^2 ((1 - a)(1 - g - 2b)(1 - 6ε))`. -/
private theorem core {μ T g b f a ε e : ℝ} (hμ : 0 ≤ μ) (hT : T ≤ 1 / 4)
    (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (he : 0 ≤ e) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hgb : g + 2 * b ≤ 1 / 4) (hε0 : 0 ≤ ε)
    (hε : 6 * ε ≤ 1 / 2)
    (hexp : 2 * μ + 4 * g + 4 * b + (2 * b + e * f) ≤
      2 * (4 / 5 * T) + (-(3 / 2 * a)) + (-(3 / 2 * (g + 2 * b))) + (-(3 / 2 * (6 * ε)))) :
    (1 + μ) ^ 2 * (1 + 2 * g) ^ 2 * Real.exp (4 * b) * (1 + 2 * b + e * f) ≤
      (1 + T) ^ 2 * ((1 - a) * (1 - g - 2 * b) * (1 - 6 * ε)) := by
  have hT0 : 0 ≤ T := by nlinarith [mul_nonneg he hf]
  have hL1 : (1 + μ) ^ 2 ≤ Real.exp (2 * μ) := by
    have := Real.add_one_le_exp μ
    rw [show 2 * μ = μ + μ by ring, Real.exp_add]; nlinarith [Real.exp_pos μ]
  have hL2 : (1 + 2 * g) ^ 2 ≤ Real.exp (4 * g) := by
    have := Real.add_one_le_exp (2 * g)
    rw [show 4 * g = 2 * g + 2 * g by ring, Real.exp_add]; nlinarith [Real.exp_pos (2 * g)]
  have hL3 : 1 + 2 * b + e * f ≤ Real.exp (2 * b + e * f) := by
    have := Real.add_one_le_exp (2 * b + e * f); linarith
  have hR1 : Real.exp (4 / 5 * T) ≤ 1 + T := exp_le_one_add hT0 hT
  have hR2 : Real.exp (-(3 / 2 * a)) ≤ 1 - a := exp_neg_le_one_sub ha0 ha
  have hR3 : Real.exp (-(3 / 2 * (g + 2 * b))) ≤ 1 - (g + 2 * b) :=
    exp_neg_le_one_sub (by positivity) (by linarith)
  have hR4 : Real.exp (-(3 / 2 * (6 * ε))) ≤ 1 - 6 * ε := exp_neg_le_one_sub (by positivity) hε
  have hup : (1 + μ) ^ 2 * (1 + 2 * g) ^ 2 * Real.exp (4 * b) * (1 + 2 * b + e * f) ≤
      Real.exp (2 * μ + 4 * g + 4 * b + (2 * b + e * f)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have hef : 0 ≤ 1 + 2 * b + e * f := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hL1 hL2 (sq_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hL3 hef (by positivity)
  have hlow : Real.exp (2 * (4 / 5 * T) + (-(3 / 2 * a)) + (-(3 / 2 * (g + 2 * b))) +
      (-(3 / 2 * (6 * ε)))) ≤
      (1 + T) ^ 2 * ((1 - a) * (1 - g - 2 * b) * (1 - 6 * ε)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, show 2 * (4 / 5 * T) =
        4 / 5 * T + 4 / 5 * T by ring, Real.exp_add]
    have hsq : Real.exp (4 / 5 * T) * Real.exp (4 / 5 * T) ≤ (1 + T) ^ 2 := by
      rw [sq]; exact mul_le_mul hR1 hR1 (Real.exp_pos _).le (by linarith)
    have hprod : Real.exp (-(3 / 2 * a)) * Real.exp (-(3 / 2 * (g + 2 * b))) *
        Real.exp (-(3 / 2 * (6 * ε))) ≤
        (1 - a) * (1 - g - 2 * b) * (1 - 6 * ε) := by
      have h12 := mul_le_mul hR2 hR3 (Real.exp_pos _).le (by linarith)
      have := mul_le_mul h12 hR4 (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith))
      linarith [this]
    calc Real.exp (4 / 5 * T) * Real.exp (4 / 5 * T) * Real.exp (-(3 / 2 * a)) *
          Real.exp (-(3 / 2 * (g + 2 * b))) *
          Real.exp (-(3 / 2 * (6 * ε)))
        = (Real.exp (4 / 5 * T) * Real.exp (4 / 5 * T)) *
          (Real.exp (-(3 / 2 * a)) * Real.exp (-(3 / 2 * (g + 2 * b))) *
            Real.exp (-(3 / 2 * (6 * ε)))) := by ring
      _ ≤ (1 + T) ^ 2 * ((1 - a) * (1 - g - 2 * b) * (1 - 6 * ε)) :=
          mul_le_mul hsq hprod (by positivity) (by positivity)
  exact hup.trans ((Real.exp_le_exp.2 hexp).trans hlow)

/-- In standing the lower numerator of the blend eigen slope is at least
`σ_{j-1}^2 sin s_j (1 - aPrevTolA)(1 - kGrowthDrift εs - 2 blendInnerDrift εs)(1 - 6 εs)`. -/
private theorem numLo_ge_lin (d : LeafData) (hst : GenStanding d) :
    sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) *
      ((1 - d.cB.carried.aPrevTolA) *
        (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        (1 - 6 * d.epsS)) ≤ BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j := by
  have hεs := hst.hεs
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  obtain ⟨_, ha1⟩ := aPrevTolA_window d hst
  obtain ⟨_, hA0⟩ := A0_le d hst
  have hold := oldMassB_le d hst
  have hσ := sigAt_prev_pos d hst
  have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hsin19 : 19 / 20 * tiltScaleAt d.pd d.j ≤ Real.sin (tiltScaleAt d.pd d.j) := by
    have h := Real.sin_gt_sub_cube hs0
    have hs2 : tiltScaleAt d.pd d.j ^ 2 ≤ 3 / 10 := by nlinarith
    have : tiltScaleAt d.pd d.j ^ 3 ≤ 3 / 10 * tiltScaleAt d.pd d.j := by nlinarith
    nlinarith
  have hlo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hdr : d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  unfold BlendEigenBand.numLoBlend
  rw [hlo, hdr]
  have hv0 : 0 ≤ 1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) := by
    linarith
  have hv1 : 1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) ≤
      1 := by linarith
  have chord := GExpansionArith.sin_chord
    (ϑ := (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
      tiltScaleAt d.pd d.j)
    (s := tiltScaleAt d.pd d.j) (mul_nonneg hv0 hs0.le) (mul_le_of_le_one_left hs0.le hv1) hs0
    (by linarith [Real.pi_gt_three])
  have hsinlo : (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
      Real.sin (tiltScaleAt d.pd d.j) ≤
      Real.sin ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        tiltScaleAt d.pd d.j) := by
    have : tiltScaleAt d.pd d.j *
        ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        Real.sin (tiltScaleAt d.pd d.j)) ≤ tiltScaleAt d.pd d.j *
        Real.sin ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
          tiltScaleAt d.pd d.j) := by
      linarith
    exact le_of_mul_le_mul_left this hs0
  have hR : |(setupAt d.pd d.j).P.A0| + RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      40 / 19 * (d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) := by
    have h0 : 0 ≤ d.epsS * sigAt d.pd (d.j - 1) ^ 2 := by positivity
    have : d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) ≤
        20 / 19 * (d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j))) := by
      nlinarith [mul_le_mul_of_nonneg_left hsin19 h0]
    linarith
  have hD : 3 / 8 ≤ (1 - d.cB.carried.aPrevTolA) *
      (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) := by
    nlinarith
  have h0 : 0 ≤ sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) * d.epsS := by positivity
  have hstep : (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
      ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
        Real.sin (tiltScaleAt d.pd d.j)) ≤
      (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
          tiltScaleAt d.pd d.j) :=
    mul_le_mul_of_nonneg_left hsinlo (mul_nonneg (by linarith) (sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hD h0]

/-- In standing the sine of the top tilt ceiling over the blend is nonnegative and at most
`(1 + 2 blendInnerDrift εs + e kF εs) sin s_j`. -/
private theorem sin_phiTopHi_le_lin (d : LeafData) (hst : GenStanding d) :
    0 ≤ Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ∧
    Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ≤
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
        Real.sin (tiltScaleAt d.pd d.j) := by
  have hεs := hst.hεs
  obtain ⟨hs0, _, _⟩ := scale_window d hst
  obtain ⟨_, h2, h3, _⟩ := drift_small d hst
  have hφlo : 0 ≤ BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j :=
    le_trans (phiTopLoBlend_ge d hst).2.le (phiTopLoBlend_le_hi d hst)
  have hφhi := phiTopHiBlend_le d hst
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφlo (by linarith [hφhi.2, Real.pi_pos]), ?_⟩
  have e1 : BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j =
      (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
        tiltScaleAt d.pd d.j := by
    rw [phiTopHiBlend_eq d hst]; ring
  have hf0 : 0 ≤ d.L.kF * d.epsS := (mul_pos hst.hL.kF_pos hεs).le
  have hc1 : 1 ≤ 1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS) := by
    linarith
  have hcs : (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
      tiltScaleAt d.pd d.j ≤ Real.pi := by
    linarith
  rw [e1]
  have chord := GExpansionArith.sin_chord (ϑ := tiltScaleAt d.pd d.j)
    (s := (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
      tiltScaleAt d.pd d.j) hs0.le
    (le_mul_of_one_le_left hs0.le hc1) (by positivity) hcs
  have : tiltScaleAt d.pd d.j *
      Real.sin ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
      tiltScaleAt d.pd d.j) ≤ tiltScaleAt d.pd d.j * ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) +
      Real.exp 1 * (d.L.kF * d.epsS)) * Real.sin (tiltScaleAt d.pd d.j)) := by linarith
  exact le_of_mul_le_mul_left this hs0

/-- In standing `(1 + kLogCoef εs) usHiBlend ≤ (1 + kTopPair εs) N / σ_{j-1}`. -/
theorem topPair_le (d : LeafData) (hst : GenStanding d) :
    (1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j ≤
      (1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1) := by
  have hεs := hst.hεs
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  obtain ⟨ha0, ha1⟩ := aPrevTolA_window d hst
  have hσ := sigAt_prev_pos d hst
  have hN := Nlay_pos d hst
  obtain ⟨-, -, hupos, -⟩ := ell_window d hst
  have hsin0 : 0 < Real.sin (tiltScaleAt d.pd d.j) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hμ0 : 0 ≤ d.L.kLogCoef * d.epsS := (mul_pos hst.hL.kLogCoef_pos hεs).le
  have hT0 : 0 ≤ d.L.kTopPair * d.epsS := (mul_pos hst.hL.kTopPair_pos hεs).le
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have hTP := hst.hsmall.topPair_eps
  have hT4 : d.L.kTopPair * d.epsS ≤ 1 / 4 := hTP.trans hε4
  have hf0 : 0 ≤ d.L.kF * d.epsS := (mul_pos hst.hL.kF_pos hεs).le
  have hdomB := mul_le_mul_of_nonneg_right hst.hDom.kTopPair_domB hεs.le
  have hEA := mul_le_mul_of_nonneg_right hst.hDom.kEpsA_dom2 hεs.le
  have hKA := hst.hL.kARate_pos
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hchi : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hρ : d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  have haP : d.cB.carried.aPrevTolA ≤ 2 * d.L.kEpsA * d.epsS := by
    have e : d.cB.carried.aPrevTolA =
        2 * ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS) := by
      rw [cB_eq d hst]; rfl
    rw [e]
    have : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
    nlinarith
  have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hexp : 2 * (d.L.kLogCoef * d.epsS) + 4 * (d.L.kGrowthDrift * d.epsS) +
      4 * (d.L.blendInnerDrift d.W * d.epsS) +
      (2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) ≤
      2 * (4 / 5 * (d.L.kTopPair * d.epsS)) + (-(3 / 2 * d.cB.carried.aPrevTolA)) +
        (-(3 / 2 * (d.L.kGrowthDrift * d.epsS + 2 * (d.L.blendInnerDrift d.W * d.epsS)))) +
          (-(3 / 2 * (6 * d.epsS))) := by
    have hef3 : Real.exp 1 * (d.L.kF * d.epsS) ≤ 3 * (d.L.kF * d.epsS) :=
      mul_le_mul_of_nonneg_right he3 hf0
    nlinarith
  have hcore := core hμ0 hT4 h1 h2 hf0 (Real.exp_pos 1).le ha0 ha1 (by linarith) hεs.le
      (by linarith) hexp
  have hnum_ge := numLo_ge_lin d hst
  have hDpos : 0 < (1 - d.cB.carried.aPrevTolA) *
      (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
      (1 - 6 * d.epsS) := by
    have : 0 < 1 - d.cB.carried.aPrevTolA := by linarith
    have : 0 < 1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS) := by linarith
    have : 0 < 1 - 6 * d.epsS := by linarith
    positivity
  have hnum_pos : 0 < BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j :=
    lt_of_lt_of_le (by positivity) hnum_ge
  obtain ⟨hsinhi0, hsinhi⟩ := sin_phiTopHi_le_lin d hst
  have hℓ : (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 =
      (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
        Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) := by
    rw [hchi, hρ, mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have key : (1 + d.L.kLogCoef * d.epsS) ^ 2 * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 *
      sigAt d.pd (d.j - 1) ^ 2 * Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ≤
      (1 + d.L.kTopPair * d.epsS) ^ 2 * BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j := by
    rw [hℓ]
    have hx : 0 ≤ sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) := by positivity
    have hpref : 0 ≤ (1 + d.L.kLogCoef * d.epsS) ^ 2 * ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
        Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS))) * sigAt d.pd (d.j -
          1) ^ 2 := by positivity
    calc (1 + d.L.kLogCoef * d.epsS) ^ 2 * ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
          Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS))) * sigAt d.pd (d.j - 1) ^ 2 *
          Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)
        ≤ (1 + d.L.kLogCoef * d.epsS) ^ 2 * ((1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
          Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS))) * sigAt d.pd (d.j - 1) ^ 2 *
          ((1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS)) *
            Real.sin (tiltScaleAt d.pd d.j)) :=
          mul_le_mul_of_nonneg_left hsinhi hpref
      _ = ((1 + d.L.kLogCoef * d.epsS) ^ 2 * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ^ 2 *
            Real.exp (4 * (d.L.blendInnerDrift d.W * d.epsS)) *
            (1 + 2 * (d.L.blendInnerDrift d.W * d.epsS) + Real.exp 1 * (d.L.kF * d.epsS))) *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) := by ring
      _ ≤ ((1 + d.L.kTopPair * d.epsS) ^ 2 * ((1 - d.cB.carried.aPrevTolA) *
            (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
              (1 - 6 * d.epsS))) *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j)) :=
            mul_le_mul_of_nonneg_right hcore hx
      _ = (1 + d.L.kTopPair * d.epsS) ^ 2 *
          (sigAt d.pd (d.j - 1) ^ 2 * Real.sin (tiltScaleAt d.pd d.j) *
            ((1 - d.cB.carried.aPrevTolA) *
              (1 - d.L.kGrowthDrift * d.epsS - 2 * (d.L.blendInnerDrift d.W * d.epsS)) *
              (1 - 6 * d.epsS))) := by ring
      _ ≤ (1 + d.L.kTopPair * d.epsS) ^ 2 * BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j :=
          mul_le_mul_of_nonneg_left hnum_ge (by positivity)
  have husq : BlendReadings.usHiBlend d.cG d.cB d.pd d.j ^ 2 =
      (setupAt d.pd d.j).inp.Nlay ^ 2 * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 *
        Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) / BlendEigenBand.numLoBlend d.cG
          d.cB d.pd d.j := by
    unfold BlendReadings.usHiBlend
    rw [Real.sq_sqrt]
    · unfold BlendReadings.bHiBlend RecoverBPampBoxes.acoefLoBlend BlendEigenBand.numLoBlend
      unfold BlendEigenBand.numLoBlend at hnum_pos
      field_simp
    · unfold BlendReadings.bHiBlend RecoverBPampBoxes.acoefLoBlend
      unfold BlendEigenBand.numLoBlend at hnum_pos
      positivity
  have hx0 : 0 ≤ (1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j :=
    mul_nonneg (add_nonneg zero_le_one hμ0) (Real.sqrt_nonneg _)
  have hrhs0 : 0 ≤ (1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay /
      sigAt d.pd (d.j - 1) :=
    div_nonneg (mul_nonneg (add_nonneg zero_le_one hT0) hN.le) hσ.le
  have hL : ((1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j) ^ 2 =
      (1 + d.L.kLogCoef * d.epsS) ^ 2 *
        ((setupAt d.pd d.j).inp.Nlay ^ 2 * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 *
        Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) / BlendEigenBand.numLoBlend d.cG
          d.cB d.pd d.j := by
    grind
  have hR : ((1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)) ^ 2 =
      (1 + d.L.kTopPair * d.epsS) ^ 2 * (setupAt d.pd d.j).inp.Nlay ^ 2 /
        sigAt d.pd (d.j - 1) ^ 2 := by
    ring
  have hgoal_sq : ((1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j) ^ 2 ≤
      ((1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)) ^ 2 := by
    rw [hL, hR, div_le_div_iff₀ hnum_pos (pow_pos hσ 2)]
    have hN2 : 0 ≤ (setupAt d.pd d.j).inp.Nlay ^ 2 := sq_nonneg _
    calc (1 + d.L.kLogCoef * d.epsS) ^ 2 * ((setupAt d.pd d.j).inp.Nlay ^ 2 *
          (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 *
            Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) *
          sigAt d.pd (d.j - 1) ^ 2
        = (setupAt d.pd d.j).inp.Nlay ^ 2 * ((1 + d.L.kLogCoef * d.epsS) ^ 2 *
            (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) ^ 2 * sigAt d.pd (d.j - 1) ^ 2 *
            Real.sin (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) := by ring
      _ ≤ (setupAt d.pd d.j).inp.Nlay ^ 2 *
          ((1 + d.L.kTopPair * d.epsS) ^ 2 * BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j) :=
          mul_le_mul_of_nonneg_left key hN2
      _ = (1 + d.L.kTopPair * d.epsS) ^ 2 * (setupAt d.pd d.j).inp.Nlay ^ 2 *
          BlendEigenBand.numLoBlend d.cG d.cB d.pd d.j := by ring
  exact (pow_le_pow_iff_left₀ hx0 hrhs0 (by norm_num : (2 : ℕ) ≠ 0)).1 hgoal_sq

end AffineCore.Skeleton.StageAux.TrackLettersTopPair

end
