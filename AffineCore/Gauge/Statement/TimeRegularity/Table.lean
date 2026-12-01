/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Rows
public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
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
# The table of Proposition 4.11

We collect the ladder rows of `Rows` into `RowsAt` and state Proposition 4.11: for valid windows and
letters, an admissible compatible design and profile bounds that hold, there is a monotone family of
constants `C ≥ 1` with `C 0 = 1` such that, for every `ε` with `A.Order` and `EpsSmall` and all
large `N₁`, every readout satisfying the standing hypotheses `StdHypS` satisfies at every stage the
size bounds `Sizes` and every ladder row up to every order (`LadderBoundsStatement`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TimeRegularity

open BoussinesqBlowup Ladders

/-- All ladder rows E1 to E7 of the table at stage `l`, up to order `n`, for the readout `S`: angle
gaps, covector logs and lengths, amplitudes, vorticities, tilts, the top pair, angles between
layers, gradient amplitudes, effective gradients and the stirring angle. -/
@[expose]
def RowsAt (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (C : ℕ → ℝ) (n l : ℕ) : Prop :=
  RowE1 W C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.sTilt P N1 k) S.vartheta ∧
    RowE2rho W C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k) S.rho ∧
    RowE2zeta W C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k)
      (fun q t ↦ ‖S.zeta q t‖) ∧
    RowE3 ε C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma S.tB S.Pamp ∧
    RowE4 W C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma S.Omega ∧
    RowE5 W P ε C n l S.tIn S.tA S.tOne S.tB
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) (S.sTilt P N1 k) (S.varpi P N1 k) S.tilt ∧
    RowE6 W C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Pamp (S.Ytop P N1) ∧
    RowE7theta W P ε C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.sTilt P N1 k) S.thetaPair ∧
    RowE7A W ε C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k) (S.Aamp P N1) ∧
    RowE7G W ε C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k) (S.calG P N1 k) ∧
    RowE7psi P C n l (S.tIn l) (S.tB l)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) (S.varpi P N1 k) S.psi

/-- The induction hypothesis of Proposition 4.11 at order `n`: `C` is monotone up to `n` with `C 0 =
1`, and every stage `l ≥ 1` satisfies the size bounds and the ladder rows up to order `n`. -/
@[expose] def HypI (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (C : ℕ → ℝ) (n : ℕ) : Prop :=
  (C 0 = 1 ∧ ∀ i j : ℕ, i ≤ j → j ≤ n → C i ≤ C j) ∧
    (∀ l : ℕ, 1 ≤ l → Sizes W P B ε N1 k S l) ∧
      ∀ l : ℕ, 1 ≤ l → RowsAt W P ε N1 k S C n l

/-- Proposition 4.11 for a given readout and constants: the hypothesis `HypI` holds at every
order. -/
@[expose] def LadderBounds (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, HypI W P B ε N1 k S C n

/-- A family of constants that are at least `1`, start with `C 0 = 1` and increase. -/
@[expose] def MasterConstFamily (C : ℕ → ℝ) : Prop :=
  IsConstSeq C ∧ C 0 = 1 ∧ Monotone C

/-- Proposition 4.11. For valid windows and letters, an admissible compatible design and profile
bounds that hold, there are master constants `C` such that, for every `ε` with `A.Order` and
`EpsSmall`, all large `N₁`, every order sequence `k` and every readout satisfying `StdHypS` satisfy
`LadderBounds`. -/
@[expose] def LadderBoundsStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds),
    W.Valid → A.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ C : ℕ → ℝ,
        MasterConstFamily C ∧
          ∀ ε : ℝ, A.Order W P ε → EpsSmall W A P ε →
            ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
              StdHypS W P B ε N1 k S → LadderBounds W P B ε N1 k S C

end TimeRegularity

end AffineCore
