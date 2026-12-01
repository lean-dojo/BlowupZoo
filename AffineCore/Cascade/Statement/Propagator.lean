/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.StdHyp
public import AffineCore.Cascade.Statement.Hypotheses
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
# The propagator of the amplitude law, Proposition 5.1

Parts (c) and (d) of Proposition 5.1 are (H4) of the cascade hypotheses. `CascadeHypH4Prop` is the
bound `‖R(t, t')‖ ≤ C_R w(t) / w(t')` on every propagator of the amplitude law of stage `m`, and
`AmplitudeDerivBounds` bounds the time derivatives of the amplitude vector `Y_m` by
`C'_b Π_m^b ‖Y_m‖`. `PropagatorHyps` collects what they are proved from: (H0'), (H1), (H2), (H3),
(H8), the frame relations of Section 2 and the agreement of the amplitude coefficients with the
readout. The closed forms quantify over all letters and readouts under the standing hypotheses
`StdHypA`, and for (d) the constants `C'` are chosen before the readout.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore



namespace Cascade

/-- Proposition 5.1(d), the bounds of (H4) on the time derivatives of `Y_m`, with constants `C'`. -/
@[expose] def AmplitudeDerivBounds (_W : StageWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds)
    (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cprime : ℕ → ℝ) : Prop :=
  CascadeHypH4Deriv P N1 k S m Cprime

/-- The hypotheses of Proposition 5.1 at stage `m`: (H0'), (H1), (H2), (H3), (H8), `FrameRelations`
and `LayerCoeffsAgree`. -/
@[expose]
def PropagatorHyps (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) : Prop :=
  CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster ∧ CascadeHypH1 W Lc P B ε N1 k S m ∧
  CascadeHypH2 W Lc P B ε N1 k S m Cb cj K ∧ CascadeHypH3 W Lc P B ε N1 k S m ∧
  CascadeHypH8 W Lc P B ε N1 k S m ∧ FrameRelations P N1 k S m ∧ LayerCoeffsAgree P N1 k S m

/-- Under the standing hypotheses `StdHypA` and a valid cascade letter, at every stage `m ≥ 1` whose
log gain is at least `1`, the hypotheses of Proposition 5.1, with the constants `C` of Theorem A in
(H2), give its propagator bound. -/
@[expose] def PropagatorBoundStatement : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A
    C P B ε N1 k S → Lc.Valid →
    ∀ m : ℕ, 1 ≤ m → 1 ≤ logGain P N1 k m → ∀ (cj CRc : ℕ → ℝ) (K : ℝ) (Kmaster : ℕ → ℝ),
      PropagatorHyps W Lc P B ε N1 k S m C cj CRc K Kmaster →
      CascadeHypH4Prop W P ε N1 k S m

/-- For all letters and constants there are constants `C'` such that, under `StdHypA` and a valid
cascade letter, at every stage `m ≥ 1` the hypotheses of Proposition 5.1 give its derivative bounds
with these `C'`. -/
@[expose] def AmplitudeDerivBoundsStatement : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (cj : ℕ → ℝ),
    ∃ Cprime : ℕ → ℝ,
    ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S → Lc.Valid →
    ∀ m : ℕ, 1 ≤ m → ∀ (CRc : ℕ → ℝ) (K : ℝ) (Kmaster : ℕ → ℝ),
      PropagatorHyps W Lc P B ε N1 k S m C cj CRc K Kmaster →
      AmplitudeDerivBounds W Lc P B ε N1 k S m Cprime

end Cascade

end AffineCore
