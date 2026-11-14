/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.BlendTiltPrevRate
public import AffineCore.Skeleton.Framework.StageAux.StepBTrackLetters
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
# Sizes of the sharp blend bounds for the previous layer

We name the sharp bounds of `BlendParentSharp` on the blend window of length `1/Γ`: `PhiSharp` for
the tilt and `OmSharp` for the vorticity of the previous layer. `RateSharpLines` records the two
inequalities that make the sharp rate of `acoef` and the feedback difference fit the budget
`kLogCoef frakS` of the stage letters.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BlendParentSharp

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- Sharp bound on the tilt of the previous layer over the blend: its forcing `phiPrevForcingB`
times the blend length `1/Γ` times `e`. -/
@[expose] def PhiSharp (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  BlendTiltPrevRate.phiPrevForcingB cG cB pd j * (1 / (setupAt pd j).inp.Gam) * Real.exp 1

/-- Sharp bound on the vorticity of the previous layer over the blend:
`(1 + aPrevTolA) σ_{j-1}² PhiSharp / Γ`. -/
@[expose] def OmSharp (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (1 + cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * PhiSharp cG cB pd j *
    (1 / (setupAt pd j).inp.Gam)

/-- The two budget lines of the sharp blend rates for the leaf data `d`: the sharp rate of `acoef`
and the feedback difference divided by `sin phiTopLoBlend`, both with the sharp sizes, are at most
`kLogCoef frakS`. -/
structure RateSharpLines (d : Leaves.LeafData) : Prop where
  /-- The sharp blend logarithmic a-coefficient rate is at most kLogCoef times frakSAt. -/
  line_a : BlendAcoefRate.raBlendSharp d.P d.cG d.cB d.pd d.j (OmSharp d.cG d.cB d.pd d.j) ≤
    d.L.kLogCoef * StepBTrackReadback.frakSAt d.pd d.j
  /-- The sharp feedback-difference cap divided by sin of the lower blend angle is at most
  kLogCoef times frakSAt. -/
  line_b : BlendReadings.feedbackDiffCapWith d.cG d.cB d.pd d.j (OmSharp d.cG d.cB d.pd d.j)
      (PhiSharp d.cG d.cB d.pd d.j) / Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
    d.L.kLogCoef * StepBTrackReadback.frakSAt d.pd d.j

end AffineCore.Skeleton.StageAux.BlendParentSharp

end
