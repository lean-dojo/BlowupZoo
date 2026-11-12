/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Leaves.TrackLetters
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
import Mathlib.Topology.Sheaves.Init

/-!
# The letters and the rate statement for the tracking of step B

The tracking of step B follows the coefficients `a` and `b` of the newest layer through the blend.
`Letters` are the inequalities among the letters that it needs: the blend windows of `sqrt(a b)`
within `kGamma εs` of `Γ`, and the ceiling of the growing-mode slope against `N / σ_{j-1}`.
`RateSharp` is the statement that for `j ≥ 2`, on a blend run in the recovered boxes, the
logarithmic derivatives of `a` and `b` are at most `kLogCoef` times the rate scale `frakSAt`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.StepBTrackReadback

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The rate scale of stage `j`: `s_{j-1} σ_{j-2}` from the third stage on and `0` before. -/
@[expose] def frakSAt (pd : ProtocolData) (j : ℕ) : ℝ :=
  if j + 1 ≤ 2 then 0 else tiltScaleAt pd (j - 1) * sigAt pd (j - 2)

/-- The letters of the tracking: `εs ≤ 1`, the floor and ceiling of `sqrt(a b)` over the blend boxes
within `kGamma εs` of `Γ`, and `(1 + kLogCoef εs) usHiBlend ≤ (1 + kTopPair εs) N / σ_{j-1}`. -/
structure Letters (d : Leaves.LeafData) : Prop where
  /-- `εs ≤ 1`. -/
  epsS_le_one : d.epsS ≤ 1
  /-- The floor of `sqrt(a b)` over the blend boxes is at least `(1 - kGamma εs) Γ`. -/
  gam_lo : (1 - d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam ≤
    Real.sqrt (RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j *
      BlendReadings.bLoBlend d.cG d.cB d.pd d.j)
  /-- The ceiling of `sqrt(a b)` over the blend boxes is at most `(1 + kGamma εs) Γ`. -/
  gam_hi : Real.sqrt (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j *
      BlendReadings.bHiBlend d.cG d.cB d.pd d.j) ≤
        (1 + d.L.kGamma * d.epsS) * (setupAt d.pd d.j).inp.Gam
  /-- The ceiling of the slope over the blend boxes, widened by `kLogCoef εs`, is at most
  `(1 + kTopPair εs) N / σ_{j-1}`. -/
  topPair : (1 + d.L.kLogCoef * d.epsS) * BlendReadings.usHiBlend d.cG d.cB d.pd d.j ≤
    (1 + d.L.kTopPair * d.epsS) * (setupAt d.pd d.j).inp.Nlay / sigAt d.pd (d.j - 1)

/-- The sharp rates of the blend: for `j ≥ 2`, if the pre-steer solves the pre-steer field on
`[ta, t1]` from the blend start, stays in the recovered blend boxes, the blend start is in the
recovered growth boxes with the amplitude on target and the slope near `ustar`, and the track
letters and `Letters` hold, then `a` and `b` of the newest layer are differentiable on `(ta, t1)`
with `|a'| ≤ kLogCoef frakSAt a` and `|b'| ≤ kLogCoef frakSAt b`. -/
@[expose] def RateSharp (d : Leaves.LeafData) : Prop :=
  ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th) ((setupAt d.pd d.j).U d.pd.th)
      ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
      ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th) →
  (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
    blendStart d.pd d.j →
  (∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)) →
  (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j) →
  Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) = (setupAt d.pd d.j).inp.target →
  Readings.slope (blendStart d.pd d.j) (Fin.last d.j) /
      Readings.ustar d.pd.pr.eta (setupAt d.pd d.j).P ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
        (blendStart d.pd d.j) (Fin.last d.j) ∈
    Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS) →
  Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j →
  Letters d →
  2 ≤ d.j →
  (∀ s ∈ Ioo ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      ∃ a' : ℝ,
        HasDerivAt (fun r ↦ Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P r
          ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th r) (Fin.last d.j)) a' s ∧
        |a'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.acoef d.pd.pr.eta (setupAt d.pd d.j).P s
            ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th s) (Fin.last d.j)) ∧
  (∀ s ∈ Ioo ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      ∃ b' : ℝ,
        HasDerivAt (fun r ↦ Readings.bcoef (setupAt d.pd d.j).P
          ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th r) (Fin.last d.j)) b' s ∧
        |b'| ≤ d.L.kLogCoef * frakSAt d.pd d.j *
          Readings.bcoef (setupAt d.pd d.j).P ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th s)
            (Fin.last d.j))

end AffineCore.Skeleton.StageAux.StepBTrackReadback

end
