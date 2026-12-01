/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Design.Statement.Schedule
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
# The Theorem A letters

The constants of Theorem A are the six letters of `Letters`. `Letters.Valid` asks each to be
positive, and `Letters.Order` lists, for an error size `ε`, the inequalities the time-derivative
bounds use. Beside them stand the derived constants (`cZetaSq`, `cBden`, `cSharpA`, ...), each a
fixed expression in the window letters and `ε`.

`letterGauge` is one sum of squares of letters from the windows, the Theorem A group and the design,
and `EpsSmall` asks `ε · letterGauge^8 ≤ 1`, the single smallness condition on `ε` against every
letter at once.
-/

public section

noncomputable section

namespace AffineCore

namespace TimeRegularity

/-- The six constants of Theorem A, each a letter with no value attached. -/
structure Letters where

  /-- A positive letter of the group, constrained only by `Valid`. -/
  cTheta0 : ℝ

  /-- The constant `c_unit` added to `c_Q^k` in the clock bound `unitTwo`. -/
  cUnit : ℝ

  /-- The constant `c_Q` with `crossSum ≤ c_Q^b Π_m^b` for the steering sums of Lemma 4.18(a). -/
  cQ : ℝ

  /-- A positive letter of the group, constrained only by `Valid`. -/
  cDbelow : ℝ

  /-- The constant in front of the derivative bounds on `‖ζ_m‖` and `‖ζ_m‖⁻¹` of Proposition
  4.20. -/
  cZetaDer : ℝ

  /-- The constant `c_cross` of the truncated clock sums and tail sums of Lemma 4.18(b). -/
  cCross : ℝ

/-- The bound `ζ_hi^2` on `‖ζ_m‖^2`. -/
@[expose] def cZetaSq (W : StageWindows) : ℝ := W.zetaHi ^ 2

/-- The bound `ζ_hi` on the horizontal component of `ζ_m`. -/
@[expose] def cZeta1 (W : StageWindows) : ℝ := W.zetaHi

/-- The lower bound `ζ_lo^2` on `‖ζ_m‖^2`, which bounds the denominator of `Bamp`. -/
@[expose] def cBden (W : StageWindows) : ℝ := W.zetaLo ^ 2

/-- The factor `2` in the bound `2 σ_{m-1}^2` on the gradient below stage `m`. -/
@[expose] def cGbelow : ℝ := 2

/-- The factor `2 ζ_hi` in the bound on `⟨ζ^⊥, Gbelow⟩`. -/
@[expose] def cC1 (W : StageWindows) : ℝ := 2 * W.zetaHi

/-- The bound `ζ_lo⁻²` on `‖ζ_m‖⁻²`. -/
@[expose] def cKappaInv (W : StageWindows) : ℝ := (W.zetaLo⁻¹) ^ 2

/-- The constant `C_ϑ` in the derivative bounds on the angles between layers. -/
@[expose] def cSharpTheta (W : StageWindows) : ℝ := W.Cvth

/-- The constant `2 ζ_hi` in the derivative bounds on the gradient amplitudes `Aamp`. -/
@[expose] def cSharpA (W : StageWindows) : ℝ := 2 * W.zetaHi

/-- The constant `(1 + ε) C_ϑ` in the derivative bounds on the effective gradients `calG`. -/
@[expose] def cSharpG (W : StageWindows) (eps : ℝ) : ℝ := (1 + eps) * W.Cvth

/-- The weight `ε` allowed to the previous layer in the derivative bounds on `calG`. -/
@[expose] def epsGPrev (eps : ℝ) : ℝ := eps

/-- The total weight `ε` allowed to the layers before the previous one in the bounds on `calG`. -/
@[expose] def epsGOld (eps : ℝ) : ℝ := eps

namespace Letters

/-- The Theorem A letters are all positive. -/
structure Valid (A : Letters) : Prop where
  /-- The base-angle constant cTheta0 is positive. -/
  cTheta0_pos : 0 < A.cTheta0
  /-- The additive clock-bound constant cUnit is positive. -/
  cUnit_pos : 0 < A.cUnit
  /-- The steering-sum constant cQ is positive. -/
  cQ_pos : 0 < A.cQ
  /-- The strain constant cDbelow is positive. -/
  cDbelow_pos : 0 < A.cDbelow
  /-- The covector-derivative constant cZetaDer is positive. -/
  cZetaDer_pos : 0 < A.cZetaDer
  /-- The truncated-clock and tail-sum constant cCross is positive. -/
  cCross_pos : 0 < A.cCross

/-- The ordering conditions on the Theorem A letters for the error size `ε`: lower bounds on
`c_unit`, `c_cross` and their product, and a lower bound on `c_Q` by a sum built from `q₀`, `ζ_hi`,
the gain windows and the first-stage kick. -/
structure Order (A : Letters) (W : StageWindows) (P : DesignParams) (eps : ℝ) : Prop where

  /-- The clock constant cUnit absorbs the lower margin 1 + 2ε. -/
  cUnit_lower : 1 + 2 * eps ≤ A.cUnit

  /-- After the loss factor 1 - ε, the clock constant still bounds one. -/
  cUnit_upper : 1 ≤ (1 - eps) * A.cUnit

  /-- The truncated-clock constant cCross is at least four. -/
  cCross_ge : 4 ≤ A.cCross

  /-- The product cCross*cUnit absorbs 3 - ε after multiplication by 1 - ε. -/
  cross_unit : 3 - eps ≤ (1 - eps) * (A.cCross * A.cUnit)

  /-- The steering-sum constant cQ is at least two. -/
  cQ_ge_two : 2 ≤ A.cQ

  /-- The steering-sum constant absorbs the tower factor 2(q₀+3)^12 ζ_hi exp(Ghi-Glo/2), the
  first kick c_Λ Λ₁ s_*, and the margin three. -/
  cQ_ge_sum : 2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
    P.cLam * P.Lambda1 * P.sStar + 3 ≤ A.cQ

end Letters

/-- The gauge of all letters: `2` plus the squares of the window letters, the Theorem A letters and
the design letters that the error size must beat. -/
@[expose] def letterGauge (W : StageWindows) (A : Letters) (P : DesignParams) : ℝ :=
  2 + W.CW ^ 2 + W.Cvth ^ 2 + W.Cphi ^ 2 + W.zetaHi ^ 2 +
    (W.zetaLo⁻¹) ^ 2 + W.COmHat ^ 2 + W.rhoPlus ^ 2 + W.CWall ^ 2 +
    A.cUnit ^ 2 + A.cQ ^ 2 + A.cZetaDer ^ 2 + A.cCross ^ 2 +
    P.cLam ^ 2 + (P.cLam⁻¹) ^ 2 + P.zPlus ^ 2 + P.psiPlus ^ 2 + P.sStar ^ 2 +
      P.Lambda1 ^ 2 + P.H2 ^ 2

/-- The error size is small against every letter at once: `0 ≤ ε` and `ε · letterGauge^8 ≤ 1`. -/
@[expose] def EpsSmall (W : StageWindows) (A : Letters) (P : DesignParams) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ eps * letterGauge W A P ^ 8 ≤ 1

end TimeRegularity

end AffineCore
