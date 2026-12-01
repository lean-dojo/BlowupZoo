/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Sign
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
# The landing of the first stage, Lemmas 4.10 and 4.11 and Proposition 4.12

We state how the first stage lands. During the kick the normalized slope `firstStageSlope` decreases
and the amplitude stays controlled (Lemma 4.10, `FirstStageKick`). The landing vorticity changes
sign with the slope, is continuous in the kick and has a least zero `λ₁` with
`(Λ₁/2 - 1/4) sin s* ≤ λ₁ ≤ Λ₁ sin s*`, and the log gain of the stage lies in
`[1 + log 2, 2 + 1/Λ₁]` (Lemma 4.11, `FirstKickChoice`). Proposition 4.12 collects the state after
the landing: the hold, the landed gradient and the new scale `σ₁`, the smoothness of `ψ`, the stage
length and the coefficient masses. `SecondStageGrowth` describes the growth of stage two exactly.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace StageAnalysis

/-- Lemma 4.10 for the first stage with readout `R`. During the kick `Θ₁ < 0` stays between `1/2`
and `1 + v₀ (τ - 1)` times its value at the start of the kick, with `v₀` the normalized slope
there, the slope decreases from `v₀` and stays below `cv1` in size, and over the whole steer
`|v| ≤ cv1` and `|Ω₁| ≤ cv1 N₁ P₁ / σ₀`. -/
@[expose] def FirstStageKick (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (R : SkeletonReadout) : Prop :=
  (∀ t ∈ Icc (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) (R.tB 1),
    R.Theta 1 t < 0 ∧
      1 / 2 ≤ R.Theta 1 t / R.Theta 1 (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) ∧
      R.Theta 1 t / R.Theta 1 (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) ≤
        1 + firstStageSlope P N1 R (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) / SkeletonReadout.Lam P N1 k 1 *
          (SkeletonReadout.Lam P N1 k 1 * (firstStageClock P N1 k R t - 1)) ∧
      firstStageSlope P N1 R t ≤ firstStageSlope P N1 R (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) ∧
      |firstStageSlope P N1 R t| ≤ P.cv1) ∧
  AntitoneOn (firstStageSlope P N1 R) (Icc (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) (R.tB 1)) ∧
  (∀ t ∈ Icc (R.tOne 1) (R.tB 1),
    R.Theta 1 t < 0 ∧ |firstStageSlope P N1 R t| ≤ P.cv1 ∧
      |R.Omega 1 t| ≤ P.cv1 * N P N1 1 * R.Pamp 1 t / R.sigma 0)

/-- Lemma 4.11 for the first stage. Over the kick family the landed vorticity has the sign opposite
to the landed slope, both are continuous in `λ` and the slope strictly decreasing, with an explicit
slope at `λ = 0` (positive, negative vorticity) and an upper bound at `λmax` (negative slope,
positive vorticity), so the landing function has a zero inside. The chosen kick `λ₁` is its least
zero, the protocol readout lands with `Ω₁ = v = 0`, `λ₁ / sin s*` equals `Λ₁ v₀ - Λ₁ Γ₁ ∫ v²` and
lies in `[Λ₁/2 - 1/4, Λ₁]`, the amplitude increases along the steer, and the log gain is given by
the integral of `v` and lies in `[1 + log 2, 2 + 1/Λ₁]`. Along every kick the log gain stays in
`[1, 2 + 1/Λ₁]`. -/
@[expose] def FirstKickChoice (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) :
    Prop :=
  (∀ lam ∈ Icc 0 (S.lamMax P N1 k 1),
    Real.sign ((Protocol.familyReadout W P N1 k 1 lam).Omega 1
        ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) =
      -Real.sign (firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
        ((Protocol.familyReadout W P N1 k 1 lam).tB 1))) ∧
  ContinuousOn
    (fun lam ↦ (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) (Icc 0 (S.lamMax P N1 k 1)) ∧
  ContinuousOn
    (fun lam ↦ firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) (Icc 0 (S.lamMax P N1 k 1)) ∧
  StrictAntiOn
    (fun lam ↦ firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1)) (Icc 0 (S.lamMax P N1 k 1)) ∧
  firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 0)
    ((Protocol.familyReadout W P N1 k 1 0).tB 1) =
    firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) /
      (1 + firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) / SkeletonReadout.Lam P N1 k 1) ∧
  0 < firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 0)
      ((Protocol.familyReadout W P N1 k 1 0).tB 1) ∧
  (Protocol.familyReadout W P N1 k 1 0).Omega 1 ((Protocol.familyReadout W P N1 k 1 0).tB 1) < 0 ∧
  firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1))
      ((Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1)).tB 1) ≤
    firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) -
      S.lamMax P N1 k 1 / (Real.sin P.sStar * SkeletonReadout.Lam P N1 k 1) ∧
  firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1))
      ((Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1)).tB 1) < 0 ∧
  0 < (Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1)).Omega 1
      ((Protocol.familyReadout W P N1 k 1 (S.lamMax P N1 k 1)).tB 1) ∧
  (∃ lam ∈ Ioo 0 (S.lamMax P N1 k 1),
    (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1) = 0) ∧
  S.lam 1 ∈ Icc 0 (S.lamMax P N1 k 1) ∧
  (∀ lam ∈ Ico 0 (S.lam 1),
    (Protocol.familyReadout W P N1 k 1 lam).Omega 1
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1) < 0) ∧
  S.Omega 1 (S.tB 1) = 0 ∧ firstStageSlope P N1 S (S.tB 1) = 0 ∧
  IntervalIntegrable (firstStageSlope P N1 S) volume (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) (S.tB 1) ∧
  AntitoneOn (firstStageSlope P N1 S) (Icc (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) (S.tB 1)) ∧
  (∀ t ∈ Icc (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) (S.tB 1),
    0 ≤ firstStageSlope P N1 S t ∧
      firstStageSlope P N1 S t ≤ firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹)) ∧
  S.lam 1 / Real.sin P.sStar =
    SkeletonReadout.Lam P N1 k 1 * firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) -
      SkeletonReadout.Lam P N1 k 1 * S.Gam P N1 k 1 *
        (∫ t in (S.tOne 1 + (S.Gam P N1 k 1)⁻¹)..(S.tB 1), firstStageSlope P N1 S t ^ 2) ∧
  SkeletonReadout.Lam P N1 k 1 * firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) -
      firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) ^ 2 ≤ S.lam 1 / Real.sin P.sStar ∧
  S.lam 1 / Real.sin P.sStar ≤
    SkeletonReadout.Lam P N1 k 1 * firstStageSlope P N1 S (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) ∧
  SkeletonReadout.Lam P N1 k 1 / 2 - 1 / 4 ≤ S.lam 1 / Real.sin P.sStar ∧
  S.lam 1 / Real.sin P.sStar ≤ SkeletonReadout.Lam P N1 k 1 ∧
  MonotoneOn (S.Pamp 1) (Icc (S.tOne 1) (S.tB 1)) ∧
  Real.log (S.Pamp 1 (S.tB 1) / S.Pamp 1 (S.tA 1)) =
    1 + S.Gam P N1 k 1 * (∫ t in (S.tOne 1)..(S.tOne 1 + (S.Gam P N1 k 1)⁻¹),
      firstStageSlope P N1 S t) +
      S.Gam P N1 k 1 * (∫ t in (S.tOne 1 + (S.Gam P N1 k 1)⁻¹)..(S.tB 1),
        firstStageSlope P N1 S t) ∧
  1 + Real.log 2 ≤ Real.log (S.Pamp 1 (S.tB 1) / S.Pamp 1 (S.tA 1)) ∧
  Real.log (S.Pamp 1 (S.tB 1) / S.Pamp 1 (S.tA 1)) ≤ 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ ∧
  (∀ lam ∈ Icc 0 (S.lamMax P N1 k 1),
    ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k 1 lam).tOne 1)
        ((Protocol.familyReadout W P N1 k 1 lam).tB 1),
      0 < (Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t ∧
      Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
            ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) =
        1 + (Protocol.familyReadout W P N1 k 1 lam).Gam P N1 k 1 *
          (∫ r in ((Protocol.familyReadout W P N1 k 1 lam).tOne 1)..t,
            firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam) r) ∧
      1 ≤ Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
            ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) ∧
      Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
            ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) ≤ 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ ∧
      (Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t ≤
        Real.exp (2 + (SkeletonReadout.Lam P N1 k 1)⁻¹) * N P N1 1 ^ (-1 + beta))

/-- Proposition 4.12 (a), the hold after the first landing. Shortly before `t_b(1)` and up to
`t_a(2)` the steer prescription and `ψ̇` vanish, `ψ = s*`, the first layer is flat with `ζ₁ = e₁`,
no vorticity and a constant amplitude, the strain below layer two vanishes and the gradient below it
is the base gradient plus the landed layer gradient. -/
@[expose]
def FirstLandingHold (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (S.tB 1 - δ) (S.tA 2),
    S.Zsteer P N1 k 1 t = 0 ∧ S.psidot t = 0 ∧ S.psi t = P.sStar ∧ S.phi 1 t = 0 ∧
    S.zeta 1 t = Mat2.unitAt 0 ∧ (S.zeta 1 t) 0 = 0 ∧ S.bcoef P N1 1 t = 0 ∧ S.Omega 1 t = 0 ∧
    S.Pamp 1 t = S.Pamp 1 (S.tB 1) ∧ S.Dbelow P N1 k 2 t = 0 ∧
    S.Gbelow P N1 k 2 t =
      -(P.A0 • Mat2.unitAt (-P.sStar)) - S.Aamp P N1 1 (S.tB 1) • Mat2.unitAt 0

/-- Proposition 4.12 (b), the landed gradient of the first layer, `A₁ = N₁ P₁` at `t_b(1)` between
`2e N₁^β` and `e^{2 + 1/Λ₁} N₁^β`. -/
@[expose]
def FirstLandingGradient (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  S.Aamp P N1 1 (S.tB 1) = N P N1 1 * S.Pamp 1 (S.tB 1) ∧
  2 * Real.exp 1 * N P N1 1 ^ beta ≤ S.Aamp P N1 1 (S.tB 1) ∧
  S.Aamp P N1 1 (S.tB 1) ≤ Real.exp (2 + (SkeletonReadout.Lam P N1 k 1)⁻¹) * N P N1 1 ^ beta

/-- Proposition 4.12 (c), the new scale. `σ₁²` is the length of the gradient below layer two, lies
between `A₁` and `A₁ + A₀` and in `[cSig N₁^β, CSig N₁^β]`, the gradient ratio `A₁/σ₁²` lies in
`[1 - ε, 1]`, `A₁ ≥ N₁^β` from the first hit to the second, and `|Θ₁| ≤ e^{2 + 1/Λ₁} N₁^{β-1}`. -/
@[expose] def FirstLandingScale (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  S.sigma 1 ^ 2 = ‖P.A0 • Mat2.unitAt (-P.sStar) + S.Aamp P N1 1 (S.tB 1) • Mat2.unitAt 0‖ ∧
  S.Aamp P N1 1 (S.tB 1) ≤ S.sigma 1 ^ 2 ∧ S.sigma 1 ^ 2 ≤ S.Aamp P N1 1 (S.tB 1) + P.A0 ∧
  W.cSig * N P N1 1 ^ beta ≤ S.sigma 1 ^ 2 ∧ S.sigma 1 ^ 2 ≤ W.CSig * N P N1 1 ^ beta ∧
  1 - ε ≤ S.Aamp P N1 1 (S.tB 1) / S.sigma 1 ^ 2 ∧ S.Aamp P N1 1 (S.tB 1) / S.sigma 1 ^ 2 ≤ 1 ∧
  (∀ t ∈ Icc (S.tA 1) (S.tA 2), N P N1 1 ^ beta ≤ S.Aamp P N1 1 t) ∧
  (∀ t ∈ Icc (S.tIn 1) (S.tA 2),
    |S.Theta 1 t| ≤ Real.exp (2 + (SkeletonReadout.Lam P N1 k 1)⁻¹) * N P N1 1 ^ (-1 + beta))

/-- Proposition 4.12 (d), the angle `ψ` up to the end of the second blend. It equals
`s* - arcsin Zsteer`, is smooth with every derivative bounded, and all its derivatives vanish at
`t_a(1)`, `t₁(1)`, the start of the kick and `t_b(1)`. -/
@[expose]
def FirstLandingAngle (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Icc 0 (S.tOne 2), S.psi t = P.sStar - Real.arcsin (S.Zsteer P N1 k 1 t)) ∧
  ContDiffOn ℝ ∞ S.psi (Icc 0 (S.tOne 2)) ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 (S.tOne 2),
      |iteratedDerivWithin n S.psi (Icc 0 (S.tOne 2)) t| ≤ C) ∧
  (∀ n : ℕ, 1 ≤ n →
    iteratedDerivWithin n S.psi (Icc 0 (S.tOne 2)) (S.tA 1) = 0 ∧
    iteratedDerivWithin n S.psi (Icc 0 (S.tOne 2)) (S.tOne 1) = 0 ∧
    iteratedDerivWithin n S.psi (Icc 0 (S.tOne 2)) (S.tOne 1 + (S.Gam P N1 k 1)⁻¹) = 0 ∧
    iteratedDerivWithin n S.psi (Icc 0 (S.tOne 2)) (S.tB 1) = 0)

/-- Proposition 4.12 (e), the length of the first stage, `(L₁ + 2 + 1/Λ₁)/Γ₁`. -/
@[expose]
def FirstStageLength (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  S.tIn 2 - S.tIn 1 = (logGain P N1 k 1 + 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹) / S.Gam P N1 k 1

/-- Proposition 4.12 (f), the coefficient masses of the first blend and steer: `∫ |â₁| = 2 + 1/Λ₁`,
`∫ |b̂₁| ≤ 2 + λmax/(Λ₁ sin s*)`, and the sum is at most `Cst`. -/
@[expose] def FirstStageMasses (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) :
    Prop :=
  IntervalIntegrable (fun t ↦ |S.ahat P N1 k 1 t|) volume (S.tA 1) (S.tB 1) ∧
  IntervalIntegrable (fun t ↦ |S.bhat 1 t|) volume (S.tA 1) (S.tB 1) ∧
  (∫ t in (S.tA 1)..(S.tB 1), |S.ahat P N1 k 1 t|) = 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ ∧
  (∫ t in (S.tA 1)..(S.tB 1), |S.bhat 1 t|) ≤
    2 + S.lamMax P N1 k 1 / (SkeletonReadout.Lam P N1 k 1 * Real.sin P.sStar) ∧
  (∫ t in (S.tA 1)..(S.tB 1), (|S.ahat P N1 k 1 t| + |S.bhat 1 t|)) ≤ W.Cst

/-- Proposition 4.12 (g), the mass of the first hold: `∫ |â₁|` from `t_b(1)` to `t_a(2)` equals
`Γ₁ (t_a(2) - t_b(1))` and is at most `(1 + kHoldMass εs) sin s*` and `Ch`. -/
@[expose]
def FirstHoldMass (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  IntervalIntegrable (fun t ↦ |S.ahat P N1 k 1 t|) volume (S.tB 1) (S.tA 2) ∧
  (∫ t in (S.tB 1)..(S.tA 2), |S.ahat P N1 k 1 t|) = S.Gam P N1 k 1 * (S.tA 2 - S.tB 1) ∧
  (∫ t in (S.tB 1)..(S.tA 2), |S.ahat P N1 k 1 t|) ≤ (1 + L.kHoldMass * εs) * Real.sin P.sStar ∧
  (∫ t in (S.tB 1)..(S.tA 2), |S.ahat P N1 k 1 t|) ≤ W.Ch

/-- Proposition 4.12, the conjunction of its parts (a) to (g). -/
@[expose]
def FirstLanding (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  FirstLandingHold P N1 k S ∧ FirstLandingGradient P N1 k S ∧ FirstLandingScale W P ε N1 k S ∧
    FirstLandingAngle P N1 k S ∧
    FirstStageLength P N1 k S ∧ FirstStageMasses W P N1 k S ∧ FirstHoldMass W L P εs N1 k S

/-- The growth of stage two. Up to the end of its blend `ψ` stays `s*`, the first layer stays flat
with constant amplitude, the strain below vanishes, layer two keeps the identity flow map and its
tilt `s₂`, its coefficients `a` and `b` are explicit and positive, `Θ₂` and `Ω₂` grow exactly like
`e^{√(ab) (t - t_in)}` from the growing mode, the hit comes at `t_in + L₂/√(ab)`, and `ab` is within
`1 ± ε` of `Γ₂²`. -/
@[expose]
def SecondStageGrowth (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) :
    Prop :=
  (∀ t ∈ Icc (S.tIn 2) (S.tOne 2),
    S.psidot t = 0 ∧ S.psi t = P.sStar ∧ S.feedback P N1 k 1 t = 0 ∧ S.feedback P N1 k 2 t = 0 ∧
    S.phi 1 t = 0 ∧ S.Omega 1 t = 0 ∧ S.Theta 1 t = S.Theta 1 (S.tB 1) ∧ S.Dbelow P N1 k 2 t = 0 ∧
    S.M 2 t = ContinuousLinearMap.id ℝ R2 ∧ S.Minv 2 t = ContinuousLinearMap.id ℝ R2 ∧
    S.zeta 2 t = S.p 2 ∧ S.phi 2 t = S.sTilt P N1 k 2 ∧
    S.acoef P N1 k 2 t =
      (P.A0 * Real.sin (S.sTilt P N1 k 2 + P.sStar) +
        S.Aamp P N1 1 (S.tB 1) * Real.sin (S.sTilt P N1 k 2)) / N P N1 2 ∧
    0 < S.acoef P N1 k 2 t ∧
    S.bcoef P N1 2 t = N P N1 2 * Real.sin (S.sTilt P N1 k 2) ∧ 0 < S.bcoef P N1 2 t ∧
    S.Theta 2 t =
      Real.exp (Real.sqrt (S.acoef P N1 k 2 (S.tIn 2) * S.bcoef P N1 2 (S.tIn 2)) * (t - S.tIn 2)) *
        S.Theta 2 (S.tIn 2) ∧
    S.Omega 2 t =
      Real.exp (Real.sqrt (S.acoef P N1 k 2 (S.tIn 2) * S.bcoef P N1 2 (S.tIn 2)) * (t - S.tIn 2)) *
        S.Omega 2 (S.tIn 2)) ∧
  S.Omega 2 (S.tIn 2) =
    Real.sqrt (S.bcoef P N1 2 (S.tIn 2) / S.acoef P N1 k 2 (S.tIn 2)) * S.Theta 2 (S.tIn 2) ∧
  S.tA 2 = S.tIn 2 +
    logGain P N1 k 2 / Real.sqrt (S.acoef P N1 k 2 (S.tIn 2) * S.bcoef P N1 2 (S.tIn 2)) ∧
  (1 - ε) * S.Gam P N1 k 2 ^ 2 ≤ S.acoef P N1 k 2 (S.tIn 2) * S.bcoef P N1 2 (S.tIn 2) ∧
  S.acoef P N1 k 2 (S.tIn 2) * S.bcoef P N1 2 (S.tIn 2) ≤ (1 + ε) * S.Gam P N1 k 2 ^ 2

/-- Lemma 4.11 holds for the protocol readout under the standing hypotheses, for admissible `k` with
its schedule facts and a first stage with no default. -/
@[expose] def FirstKickChoiceStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstKickChoice W P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (a) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstLandingHoldStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstLandingHold P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (b) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstLandingGradientStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstLandingGradient P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (c) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstLandingScaleStatement : Prop :=
  ForallStanding fun W _ P ε εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstLandingScale W P ε N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (d) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstLandingAngleStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstLandingAngle P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (e) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstStageLengthStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstStageLength P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (f) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstStageMassesStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstStageMasses W P N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 (g) holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstHoldMassStatement : Prop :=
  ForallStanding fun W L P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstHoldMass W L P εs N1 k (Protocol.readout W P N1 k)

/-- Proposition 4.12 holds for the protocol readout under the standing hypotheses, for admissible
`k` with its schedule facts and a first stage with no default. -/
@[expose] def FirstLandingStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstLanding W L P ε εs N1 k (Protocol.readout W P N1 k)

/-- The growth of stage two holds for the protocol readout under the standing hypotheses, for
admissible `k` with its schedule facts and a first stage with no default. -/
@[expose] def SecondStageGrowthStatement : Prop :=
  ForallStanding fun W _ P ε εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      SecondStageGrowth P ε N1 k (Protocol.readout W P N1 k)

end StageAnalysis

end AffineCore
