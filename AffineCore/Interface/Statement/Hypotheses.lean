/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Interface.Statement.Threshold
public import AffineCore.Gauge.Statement.StdHyp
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
# The interface between Theorem A and the cascade

Proposition 6.1 delivers, at every stage, the hypotheses of the cascade lemma from Theorem A, Lemma
S and the largeness of `N₁`. Its parts are the cascade hypotheses `Cascade.CascadeHypH*` and
`Cascade.FrameRelations`, at the frame bound `frameBound` and the Bogovskii constants `CRcOf`;
`DeliveredDerivControl` adds `OrderBound` to part H2. Each closed form `Delivered*Statement` states
that its part holds for every readout satisfying `StdHypA`, the standing hypotheses together with
Theorem A, under `Largeness`.

The number of controlled derivatives `k_m` is chosen through a master threshold sequence:
`MasterSelected` asks `K (k m) ≤ log N_m`, `MasterDominates` asks `K` to dominate the Bogovskii
constants, and `OrderOfChoice` states that `kOfMaster` is an admissible choice that is selected.
-/

public section

noncomputable section
open Real Set

namespace AffineCore

open BoussinesqBlowup

namespace Interface

/-- The order `k m` of every stage passes its master threshold: `K (k m) ≤ log N_m`. -/
@[expose] def MasterSelected (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (Kmaster : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Kmaster (k m) ≤ Real.log (N P N1 m)

/-- The master sequence `K` increases and dominates `1 + CRc j` at every order. -/
@[expose] def MasterDominates (CRc Kmaster : ℕ → ℝ) : Prop :=
  Monotone Kmaster ∧ ∀ j : ℕ, 1 + CRc j ≤ Kmaster j

/-- The derivative count `r* = 9 k_m + 41` of the cascade at stage `m` stays below `Q_m`. -/
@[expose]
def OrderBound (P : DesignParams) (k : ℕ → ℕ) (m : ℕ) : Prop := Cascade.rStar k m + 1 ≤ Q P m

/-- The `C^kk` bound of the rotated Bogovskii operator `Planar.Rc` on sources supported in the ball
of radius `1/4`, as a real number. -/
@[expose] def CRcOf (P : DesignParams) (kk : ℕ) : ℝ := (Planar.CkR P.phi0 kk (1 / 4)).toReal

/-- The bound on the flow maps of stage `m`: `1` at the first stage and `C_K / s_m` afterwards. -/
@[expose] def frameBound (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) :
    ℝ :=
  if m = 1 then 1 else W.CK / S.sTilt P N1 k m

/-- Part H2 of Proposition 6.1 at stage `m`: `r* < Q_m`, the `Π_m` control up to order `r*` of the
flow maps at the frame bound, the strain, the coefficients, the ramp and the amplitude coefficients,
and the covector window `ζ_lo ≤ ‖ζ_m‖ ≤ ζ_hi`. -/
@[expose] def DeliveredDerivControl (W : StageWindows) (Lc : Cascade.CascadeLetters) (C : ℕ → ℝ)
    (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (cj : ℕ → ℝ) : Prop :=
  OrderBound P k m ∧ Cascade.CascadeHypH2 W Lc P B ε N1 k S m C cj (frameBound W P N1 k S m)

/-- What Proposition 6.1 delivers at stage `m`: `r* < Q_m`, the cascade hypotheses `CascadeHypBase`
and the nesting of the cores. -/
@[expose] def DeliveredHypsAt (W : StageWindows) (Lc : Cascade.CascadeLetters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (Cprime cj Kmaster : ℕ → ℝ) : Prop :=
  OrderBound P k m ∧
    Cascade.CascadeHypBase W Lc P B ε N1 k S m C Cprime cj (CRcOf P)
      (frameBound W P N1 k S m) Kmaster ∧
      Cascade.CascadeHypH6Nesting P N1 S m (frameBound W P N1 k S m)

/-- Proposition 6.1 for a given readout and constants: the delivery at every stage `m ≥ 1`. -/
@[expose]
def DeliveredHyps (W : StageWindows) (Lc : Cascade.CascadeLetters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (Cprime cj Kmaster : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → DeliveredHypsAt W Lc C P B ε N1 k S m Cprime cj Kmaster

/-- Part H0' of Proposition 6.1, `Cascade.CascadeHypH0p` at the constants `CRcOf`, holds at every
stage for every readout satisfying `StdHypA`, for valid cascade letters, under `Largeness` and with
`k` selected by a dominating master sequence `K`: `ℓ_m⁻¹ ≤ Π_m ≤ N_m^(5/Q_m)`, `Q_m ≥ 201`,
`1 ≤ σ_{m-1} ≤ Π_m`, `Π_m⁻¹ ≤ Γ_m ≤ Π_m`, a life `T_* - t_in` of at most `Π_m`, `k_m ≤ Q_m/120`,
`3 (1 + CRc j) K j ≤ N_m^(7/10)` for `j ≤ k_m`, and `ℓ_m N_m + 1 ≤ N_m`. -/
@[expose] def DeliveredSizesStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ, MasterDominates (CRcOf P) Kmaster →
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  MasterSelected P N1 k Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH0p W Lc P B ε N1 k S m (CRcOf P) Kmaster

/-- Part H1 of Proposition 6.1, `Cascade.CascadeHypH1` (the design is admissible and the profile
bounds hold), holds at every stage for every readout satisfying `StdHypA`, under `Largeness`. -/
@[expose] def DeliveredDesignStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH1 W Lc P B ε N1 k S m

/-- There are constants `cj` for which part H2 holds at every stage for every readout satisfying
`StdHypA`, under `Largeness`. -/
@[expose] def DeliveredDerivControlStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∃ cj : ℕ → ℝ,
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → DeliveredDerivControl W Lc C P B ε N1 k S m cj

/-- Part H3 of Proposition 6.1, `Cascade.CascadeHypH3`, holds at every stage for every readout
satisfying `StdHypA`, under `Largeness`: the top pair solves its law `Y' = calA Y`, `Θ_m < 0`, and
while the ramp climbs `|Θ_m| ≤ e^(1+ε) |θ_seed|` and `|Ω_m| ≤ (1 + ε) (N_m / σ_{m-1}) |Θ_m|`. -/
@[expose] def DeliveredAmplitudeLawStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH3 W Lc P B ε N1 k S m

/-- For any `cj` there are constants `C'` for which part H4 of Proposition 6.1,
`Cascade.CascadeHypH4`, holds for every readout satisfying `StdHypA`, at every stage where the
amplitude coefficients are controlled by `cj`, under `Largeness` and a selected dominating master
sequence: every propagator of the amplitude law is at most `C_R` times the weight ratio
`w(t) / w(t')`, and the derivatives of the top pair of order `b ≤ r*` are at most `C'_b Π_m^b`
times its size. -/
@[expose] def DeliveredPropagatorBoundsStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ cj : ℕ → ℝ,
  ∃ Cprime : ℕ → ℝ,
  ∀ Kmaster : ℕ → ℝ, MasterDominates (CRcOf P) Kmaster →
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster → MasterSelected P N1 k Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH2A P N1 k S m cj →
    Cascade.CascadeHypH4 W Lc P B ε N1 k S m Cprime

/-- Part H5 of Proposition 6.1, `Cascade.CascadeHypH5`, holds at every stage for every readout
satisfying `StdHypA`, under `Largeness` and `(1 + Ĉ_Ω) e^{G_hi + ε} ≤ C_Θ`: the top pair is at most
`θ*_m` and `|Θ_m| ≤ e^{G_hi + ε} N_m^{-7/8}`. -/
@[expose] def DeliveredAmplitudeBoundStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH5 W Lc P B ε N1 k S m

/-- Part H6 of Proposition 6.1, `Cascade.CascadeHypH6Nesting`, the nesting of the cores at the
frame bound, holds at every stage for every readout satisfying `StdHypA`, under `Largeness`. -/
@[expose] def DeliveredCoreNestingStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH6Nesting P N1 S m (frameBound W P N1 k S m)

/-- Part H7 of Proposition 6.1, `Cascade.CascadeHypH7`, holds at every stage for every readout
satisfying `StdHypA`, under `Largeness`: the rotated Bogovskii operator is bounded in `C^kk` by
`CRcOf` on sources supported in the ball of radius `1/4`, and commutes with time derivatives. -/
@[expose] def DeliveredBogovskiiBoundStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH7 W Lc P B ε N1 k S m (CRcOf P)

/-- Part H8 of Proposition 6.1, `Cascade.CascadeHypH8`, holds at every stage for every readout
satisfying `StdHypA`, under `Largeness`: the skeleton quantities of stage `m` are smooth and bounded
at every order, and the ramp switches on smoothly at `t_in m`. -/
@[expose] def DeliveredSmoothnessStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.CascadeHypH8 W Lc P B ε N1 k S m

/-- The facts of Section 2, `Cascade.FrameRelations`, hold at every stage for every readout
satisfying `StdHypA`, under `Largeness`: `M` and `M⁻¹` are inverse with `det M = 1`,
`ζ = M^{-T} p` with `‖p‖ = 1`, `M' = D M`, and the strain is trace free. -/
@[expose] def DeliveredFrameRelationsStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  ∀ Kmaster : ℕ → ℝ,
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  ∀ m : ℕ, 1 ≤ m → Cascade.FrameRelations P N1 k S m

/-- Proposition 6.1. For valid cascade letters and `(1 + Ĉ_Ω) e^{G_hi + ε} ≤ C_Θ` there are
constants `cj` and `C'` such that, for every dominating master sequence `K`, every readout
satisfying `StdHypA` with `Largeness` and with `k` selected by `K` satisfies `DeliveredHyps`, the
delivery at every stage. -/
@[expose] def DeliveredHypsStatement : Prop :=
  ∀ (W : StageWindows) (Lc : Cascade.CascadeLetters) (A : TimeRegularity.Letters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ), Lc.Valid →
  (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta →
  ∃ cj Cprime : ℕ → ℝ,
  ∀ Kmaster : ℕ → ℝ, MasterDominates (CRcOf P) Kmaster →
  ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
  Largeness W P ε N1 Kmaster →
  MasterSelected P N1 k Kmaster →
  DeliveredHyps W Lc C P B ε N1 k S Cprime cj Kmaster

/-- For every design, master sequence `K` and `N₁ ≥ 1` with `K 0 ≤ log N₁`, the choice `kOfMaster`
of the derivative counts is admissible and passes its master thresholds. -/
@[expose] def OrderOfChoice : Prop :=
  ∀ P : DesignParams, ∀ K : ℕ → ℝ, ∀ N1 : ℝ, 1 ≤ N1 → K 0 ≤ Real.log N1 →
    KAdmissible P (kOfMaster P N1 K) ∧ MasterSelected P N1 (kOfMaster P N1 K) K

end Interface

end AffineCore
