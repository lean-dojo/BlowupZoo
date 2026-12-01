/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Design.Statement.Planar
public import AffineCore.Cascade.Statement.LayerFields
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
# The base of the construction

Proposition 7.1 describes the base, the swap of the sine datum for the linear profile followed by
the rigid stirring. Part (a) gives smoothness, oddness, support, the initial value `θ_in`, the swap
formula for `t ≤ 1`, the profile form for `t ≥ 1` and a sup bound. Part (b) says the base velocity
is the rotation `ψ' R x` with vorticity `2ψ'` on the ball of radius `R₀ + 1` and that the profile
form is carried exactly by it. Part (c) says the temperature force of the base is
`η'(t)(θ^♯ - θ_in)`, odd, supported in the ball of radius `R₀` and zero after `t = 1`. Part (d)
describes the vorticity and velocity forces of the base, and part (e) the derivatives at the origin
and the exact linear form on the base strip.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- The temperature force of the base, its residual in the temperature equation. -/
@[expose] def forceThetaBase (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  Planar.Rtheta (Fields.baseTheta P S) (Fields.basePsi P S) t x

/-- The vorticity force of the base, its residual in the vorticity equation. -/
@[expose] def forceOmegaBase (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  Planar.Romega (Fields.baseTheta P S) (Fields.basePsi P S) t x

/-- The velocity force of the base, the rotated Bogovskii image of its vorticity residual. -/
@[expose] def forceUBase (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : R2 :=
  Planar.substFu P.phi0 (Fields.baseTheta P S) (Fields.basePsi P S) t x

/-- Proposition 7.1(a): the base temperature is smooth, odd and supported in the ball of radius
`R₀`, equals `θ_in` at `t = 0`, equals `η θ^♯ + (1 - η) θ_in` for `t ≤ 1` and the profile form for
`t ≥ 1`, and is bounded by `A₀/N₀ C_χ (2 F_0 + 1)`. The base stream function is `ψ' H`, smooth,
even, zero for `t ≤ 1`, and both have finite `C^j` norms. -/
@[expose] def BaseProfileSwap (P : DesignParams) (B : ProfileBounds) (S : SkeletonReadout) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.baseTheta P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  Planar.OddOn (Ico 0 S.Tstar) (Fields.baseTheta P S) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (Fields.baseTheta P S t) ⊆ Metric.ball (0 : R2) P.R0) ∧
  (∀ x : R2, Fields.baseTheta P S 0 x = thetaIn P.A0 P.chi0 x) ∧
  (∀ t ∈ Ico 0 S.Tstar, t ≤ 1 → ∀ x : R2,
    Fields.baseTheta P S t x =
      P.eta t * Fields.baseTheta0Sharp P x + (1 - P.eta t) * thetaIn P.A0 P.chi0 x) ∧
  (∀ t ∈ Ico 0 S.Tstar, 1 ≤ t → ∀ x : R2, Fields.baseTheta P S t x = Fields.baseTheta0 P S t x) ∧
  (∀ Cχ : ℝ, (∀ y : R2, |P.chi0 y| ≤ Cχ) →
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |Fields.baseTheta P S t x| ≤
      P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1)) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.basePsi P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, Fields.basePsi P S t x = S.psidot t * P.H x) ∧
  Planar.EvenOn (Ico 0 S.Tstar) (Fields.basePsi P S) ∧
  (∀ t ∈ Ico 0 S.Tstar, t ≤ 1 → ∀ x : R2, Fields.basePsi P S t x = 0) ∧
  (∀ j : ℕ, Planar.cnormST (Ico 0 S.Tstar) j (Fields.baseTheta P S) < (⊤ : ℝ≥0∞) ∧
    Planar.cnormST (Ico 0 S.Tstar) j (Fields.basePsi P S) < (⊤ : ℝ≥0∞))

/-- Proposition 7.1(b): on the ball of radius `R₀ + 1` the base velocity is the rotation `ψ' R x`
with vorticity `2ψ'`, the base vorticity has integral zero, and the profile form `baseTheta0` is
transported by the base velocity with no force. -/
@[expose] def BaseRigidRotation (P : DesignParams) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar, ContDiff ℝ ∞ (Fields.basePsi P S t)) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, ‖x‖ < P.R0 + 1 →
    Fields.baseU P S t x = S.psidot t • Mat2.rotGen x ∧
    HasFDerivAt (Fields.baseU P S t) (S.psidot t • Mat2.rotGen) x ∧
    Fields.baseOmega P S t x = 2 * S.psidot t) ∧
  (∀ t ∈ Ico 0 S.Tstar, Integrable (Fields.baseOmega P S t) ∧ ∫ x, Fields.baseOmega P S t x = 0) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.baseTheta0 P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
    DifferentiableWithinAt ℝ (fun τ ↦ Fields.baseTheta0 P S τ x) (Ici 0) t ∧
    DifferentiableAt ℝ (Fields.baseTheta0 P S t) x ∧
    pdt (Fields.baseTheta0 P S) t x + advect (Fields.baseU P S t) (Fields.baseTheta0 P S t) x = 0)

/-- Proposition 7.1(c): the temperature force of the base is `η'(t)(θ^♯ - θ_in)`, odd, supported in
the ball of radius `R₀` and zero for `t > 1`. -/
@[expose] def BaseTemperatureForce (P : DesignParams) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
    forceThetaBase P S t x = deriv P.eta t * (Fields.baseTheta0Sharp P x - thetaIn P.A0 P.chi0 x)) ∧
  Planar.OddOn (Ico 0 S.Tstar) (forceThetaBase P S) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (forceThetaBase P S t) ⊆ Metric.ball (0 : R2) P.R0) ∧
  (∀ t ∈ Ico 0 S.Tstar, 1 < t → ∀ x : R2, forceThetaBase P S t x = 0)

/-- Proposition 7.1(d): the vorticity force of the base is `ψ'' ΔH - ∂_0 θ_base`, smooth, even, of
integral zero and supported in the ball of radius `R_H`, and the velocity force of the base is odd,
smooth, supported in the closed ball of radius `R_H` and of finite `C^j` norms. -/
@[expose] def BaseVorticityVelocityForces (P : DesignParams) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar, ∃ a : ℝ, HasDerivWithinAt S.psidot a (Ico 0 S.Tstar) t ∧
    ∀ x : R2, DifferentiableAt ℝ (Fields.baseTheta P S t) x ∧
      forceOmegaBase P S t x = a * Δ P.H x - pd 0 (Fields.baseTheta P S t) x) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ forceOmegaBase P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  Planar.EvenOn (Ico 0 S.Tstar) (forceOmegaBase P S) ∧
  (∀ t ∈ Ico 0 S.Tstar,
    Integrable (forceOmegaBase P S t) ∧ ∫ x, forceOmegaBase P S t x = 0) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (forceOmegaBase P S t) ⊆ Metric.ball (0 : R2) P.RH) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, forceUBase P S t (-x) = -forceUBase P S t x) ∧
  (∀ i : Fin 2,
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (forceUBase P S z.1 z.2) i) (Ico 0 S.Tstar ×ˢ univ)) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (forceUBase P S t) ⊆ Metric.closedBall (0 : R2) P.RH) ∧
  (∀ j : ℕ, Planar.cnormST (Ico 0 S.Tstar) j (forceOmegaBase P S) < (⊤ : ℝ≥0∞) ∧
    ∀ i : Fin 2, Planar.cnormST (Ico 0 S.Tstar) j (fun t x ↦ (forceUBase P S t x) i) < (⊤ : ℝ≥0∞))

/-- Proposition 7.1(e): at the origin `∇θ_base = -A₀ ê₀(t)` and `∇u_base = ψ' R`, and for `t ≥ 1`
the base temperature equals `-A₀ ⟨ê₀(t), x⟩` on the ball of radius `2` intersected with the base
strip. -/
@[expose] def BaseLinearAtOrigin (P : DesignParams) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar,
    HasFDerivAt (Fields.baseTheta P S t) (innerSL ℝ ((-P.A0) • S.ehat 0 t)) 0 ∧
    HasFDerivAt (Fields.baseU P S t) (S.psidot t • Mat2.rotGen) 0) ∧
  (∀ t ∈ Ico 0 S.Tstar, 1 ≤ t →
    ∀ x ∈ Metric.ball (0 : R2) 2 ∩ TwoScale.cell P.N0 (S.ehat 0 t) P.s0,
      Fields.baseTheta P S t x = -(P.A0 * inner ℝ (S.ehat 0 t) x))

/-- Part (a) holds for every readout satisfying `StdHypA`, the standing hypotheses with Theorem
A. -/
@[expose] def BaseProfileSwapStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
    BaseProfileSwap P B S

/-- Part (b) holds for every readout satisfying `StdHypA`, the standing hypotheses with Theorem
A. -/
@[expose] def BaseRigidRotationStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
    BaseRigidRotation P S

/-- Part (c) holds for every readout satisfying `StdHypA`, the standing hypotheses with Theorem
A. -/
@[expose] def BaseTemperatureForceStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
    BaseTemperatureForce P S

/-- Part (d) holds for every readout satisfying `StdHypA`, the standing hypotheses with Theorem
A. -/
@[expose] def BaseVorticityVelocityForcesStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
    BaseVorticityVelocityForces P S

/-- Part (e) holds for every readout satisfying `StdHypA`, the standing hypotheses with Theorem
A. -/
@[expose] def BaseLinearAtOriginStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypA W A C P B ε N1 k S →
    BaseLinearAtOrigin P S

end Assembly

end AffineCore
