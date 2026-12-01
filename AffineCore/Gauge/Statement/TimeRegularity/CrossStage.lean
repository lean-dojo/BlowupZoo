/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Letters
public import AffineCore.Design.Statement.Rates
public import AffineCore.Skeleton.Statement.StdHypS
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
# Sums across stages

Lemma 4.18 bounds the series over all later stages that appear in the derivative bounds of Theorem
A. Part (a) bounds the steering sums by `c_Q^b Π_m^b` and shows that their terms decay like a
negative power of `σ_{l-2}`. Part (b) bounds the clock sums by `unitTwo`, and the clock sums
truncated by `min 1 (c σ_{i-1}/σ_{l-1})` and the steering tails weighted by `σ_i` by `c_cross` times
`unitTwo`. Part (d) records that all of these series converge.
-/

public section

noncomputable section
open scoped BigOperators

namespace AffineCore

namespace TimeRegularity

/-- The clock term truncated at `1`: `min 1 (c σ_{i-1}/σ_{l-1}) X_l^b` for the stages `l ≥ i`. -/
@[expose] def minClockTerm (c : ℝ) (sig X : ℕ → ℝ) (i b l : ℕ) : ℝ :=
  if i ≤ l then min 1 (c * clockQuot sig (i - 1) l) * X l ^ b else 0

/-- The term `λ*_l X_l^b` of the steering sum restricted to the stages `l > i`. -/
@[expose] def tailCrossTerm (lamStar X : ℕ → ℝ) (i b l : ℕ) : ℝ :=
  if i + 1 ≤ l then lamStar l * X l ^ b else 0

/-- Lemma 4.18(a), sum part: for `1 ≤ b ≤ Q_m` the steering sum of order `b` converges and is at
most `c_Q^b Π_m^b`. -/
@[expose]
def SteeringSumBound (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ Q P m →
    CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b ∧
      crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b ≤
        A.cQ ^ b * gaugePi P N1 m ^ b

/-- Lemma 4.18(a), tail part: there are `θ > 0` and `d` such that each term `ϖ_l X_l^n` with `l ≥ 3`
and `n + d ≤ Q_{l-1}` is at most `σ_{l-2}^{-θ}`. -/
@[expose]
def SteeringTailDecay (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∃ theta : ℝ, 0 < theta ∧ ∃ d : ℕ, ∀ l : ℕ, 3 ≤ l → ∀ n : ℕ, n + d ≤ Q P (l - 1) →
    steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) l ^ n ≤
      S.sigma (l - 2) ^ (-theta)

/-- Lemma 4.18(a): the sum part at stage `m` and the tail part. -/
@[expose]
def SteeringSums (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  SteeringSumBound A P N1 k S m ∧ SteeringTailDecay P N1 k S

/-- Lemma 4.18(b), clock part: for `b ≤ Q_m` and `i ≤ m` the clock sum converges and is at most
`(c_unit + c_Q^b) Π_m^b`. -/
@[expose]
def ClockSumBound (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ∀ b : ℕ, b ≤ Q P m → ∀ i : ℕ, i ≤ m →
    ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b ∧
      clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b ≤
        unitTwo A.cUnit A.cQ (gaugePi P N1) m b

/-- Lemma 4.18(b), truncated part: the truncated clock sums converge and are at most `c_cross` times
`unitTwo`. -/
@[expose] def TruncatedClockSumBound (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
    Summable (minClockTerm A.cCross S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b) ∧
      ∑' l : ℕ, minClockTerm A.cCross S.sigma
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b l ≤
        A.cCross * unitTwo A.cUnit A.cQ (gaugePi P N1) m b

/-- Lemma 4.18(b), tail part: `σ_i` times the steering tail after stage `i` is at most `c_cross`
times `unitTwo`. -/
@[expose]
def CrossTailBound (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → ∀ i : ℕ, i ≤ m →
    Summable
        (tailCrossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
          (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
          i (b - 1)) ∧
      S.sigma i *
          ∑' l : ℕ, tailCrossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i (b - 1) l ≤
        A.cCross * unitTwo A.cUnit A.cQ (gaugePi P N1) m b

/-- Lemma 4.18(b): the clock, truncated and tail parts at stage `m`. -/
@[expose] def ClockSums (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ClockSumBound A P N1 k S m ∧ TruncatedClockSumBound A P N1 k S m ∧ CrossTailBound A P N1 k S m

/-- Lemma 4.18(d): the steering sums, clock sums, tails and truncated sums converge at every
order. -/
@[expose] def CrossStageSummable (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ,
    CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n ∧
      ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n ∧
        Summable
          (tailCrossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i (n - 1)) ∧
          (1 ≤ i →
            Summable (minClockTerm A.cCross S.sigma
              (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n))

/-- Lemma 4.18: parts (a) and (b) at every stage `m ≥ 1`, the tail decay and the convergence (d). -/
@[expose] def CrossStageSums (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  (∀ m : ℕ, 1 ≤ m → SteeringSumBound A P N1 k S m ∧ ClockSums A P N1 k S m) ∧
    SteeringTailDecay P N1 k S ∧ CrossStageSummable A P N1 k S

/-- For valid windows and letters, an admissible compatible design, profile bounds that hold and `ε`
with `A.Order` and `EpsSmall`, the sum part of Lemma 4.18(a) holds at every stage `m ≥ 1` for every
readout satisfying `StdHypS`, once `N₁` is large. -/
@[expose] def SteeringSumBoundStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → A.Valid → A.Order W P ε → EpsSmall W A P ε → P.Admissible → P.Compatible W →
      B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 →
        ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
          StdHypS W P B ε N1 k S →
          ∀ m : ℕ, 1 ≤ m → SteeringSumBound A P N1 k S m

/-- Under the hypotheses of `SteeringSumBoundStatement`, Lemma 4.18(a) holds at every stage `m ≥ 1`
for every readout satisfying `StdHypS`, once `N₁` is large. -/
@[expose] def SteeringSumsStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → A.Valid → A.Order W P ε → EpsSmall W A P ε → P.Admissible → P.Compatible W →
      B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 →
        ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
          StdHypS W P B ε N1 k S →
          (∀ m : ℕ, 1 ≤ m → SteeringSums A P N1 k S m)

/-- Under the hypotheses of `SteeringSumBoundStatement`, Lemma 4.18(b) holds at every stage `m ≥ 1`
for every readout satisfying `StdHypS`, once `N₁` is large. -/
@[expose] def ClockSumsStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → A.Valid → A.Order W P ε → EpsSmall W A P ε → P.Admissible → P.Compatible W →
      B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 →
        ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
          StdHypS W P B ε N1 k S →
          ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m

/-- Under the hypotheses of `SteeringSumBoundStatement`, the convergence statements of Lemma 4.18(d)
hold for every readout satisfying `StdHypS`, once `N₁` is large. -/
@[expose] def CrossStageSummableStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → A.Valid → A.Order W P ε → EpsSmall W A P ε → P.Admissible → P.Compatible W →
      B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 →
        ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
          StdHypS W P B ε N1 k S → CrossStageSummable A P N1 k S

/-- Under the hypotheses of `SteeringSumBoundStatement`, all of Lemma 4.18 holds for every readout
satisfying `StdHypS`, once `N₁` is large. -/
@[expose] def CrossStageSumsStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → A.Valid → A.Order W P ε → EpsSmall W A P ε → P.Admissible → P.Compatible W →
      B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 →
        ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
          StdHypS W P B ε N1 k S → CrossStageSums A P N1 k S

end TimeRegularity

end AffineCore
