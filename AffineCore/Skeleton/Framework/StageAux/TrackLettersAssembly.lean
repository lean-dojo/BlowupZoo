/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import AffineCore.Skeleton.Framework.StageAux.TrackLettersEigen
import AffineCore.Skeleton.Framework.StageAux.TrackLettersRate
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
import Mathlib.Topology.Sheaves.Init

/-!
# Assembling the track letters

`trackLetters_of_raBound` proves the track letters `TrackLetters` in standing from a bound
`εs σ_{j-1} s_j Ra` on the sharp blend rate of `a` and the domination of `18 (Ra + ...)` by
`kLogCoef`. `dom_of_letters` checks this domination for
`Ra = 130 CW + 25 CW Cvth + 55 kBlendPrev + H1p`.
-/

public section

noncomputable section

namespace AffineCore.Skeleton.StageAux.TrackLettersAssembly

open Leaves Protocol BoxesGeneric StageAnalysis

/-- The track letters in standing, from the bound `raBlendSharp ≤ εs σ_{j-1} s_j Ra` on the sharp
rate of `a` in the blend and
`18 (Ra + 10 CW Cvth εs + 13 CW kF εs + 6 kBlendPrev kF εs) ≤ kLogCoef`. -/
theorem trackLetters_of_raBound (d : LeafData) (hst : GenStanding d) {Ra : ℝ}
    (hra : BlendAcoefRate.raBlendSharp d.P d.cG d.cB d.pd d.j
      (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * Ra)
    (hdom : 18 * (Ra + (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
      6 * d.L.kBlendPrev * (d.L.kF * d.epsS))) ≤ d.L.kLogCoef) :
    TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j :=
  ⟨TrackLettersOfStanding.aOldTolA_lt_one d hst,
    (TrackLettersOfStanding.phiTopLoBlend_ge d hst).2,
    (TrackLettersOfStanding.phiTopHiBlend_le d hst).2,
    TrackLettersOfStanding.bLoBlend_pos d hst,
    TrackLettersOfStanding.seedAmp_le d hst,
    TrackLettersEigen.rLoR_le d hst,
    TrackLettersEigen.usHi_le d hst,
    TrackLettersRate.budget_of_raBound d hst hra hdom⟩

/-- In standing the domination of `trackLetters_of_raBound` holds with
`Ra = 130 CW + 25 CW Cvth + 55 kBlendPrev + H1p`. -/
theorem dom_of_letters (d : LeafData) (hst : GenStanding d) :
    18 * ((130 * d.W.CW + 25 * d.W.CW * d.W.Cvth + 55 * d.L.kBlendPrev + 1 * d.P.H1p) +
        (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
          6 * d.L.kBlendPrev * (d.L.kF * d.epsS))) ≤ d.L.kLogCoef := by
  have hdom := hst.hDom.kLogCoef_domB
  obtain ⟨hs0, hsε, h28⟩ := TrackLettersOfStanding.scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := TrackLettersOfStanding.drift_small d hst
  have hCW : 0 < d.W.CW := TrackLettersRate.CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hkBP := hst.hL.kBlendPrev_pos
  have hH1 : 0 ≤ d.P.H1p := (abs_nonneg _).trans (hst.hP.eta_deriv_bound 0)
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hkFε : d.L.kF * d.epsS ≤ 1 / 4 := by nlinarith
  have hA : d.W.CW * d.W.Cvth * d.epsS ≤ d.W.CW * d.W.Cvth := by
    have : 0 ≤ d.W.CW * d.W.Cvth := by positivity
    nlinarith
  have hB : d.W.CW * (d.L.kF * d.epsS) ≤ d.W.CW * (1 / 4) := mul_le_mul_of_nonneg_left hkFε hCW.le
  have hC : d.L.kBlendPrev * (d.L.kF * d.epsS) ≤ d.L.kBlendPrev * (1 / 4) :=
    mul_le_mul_of_nonneg_left hkFε hkBP.le
  nlinarith

end AffineCore.Skeleton.StageAux.TrackLettersAssembly

end
