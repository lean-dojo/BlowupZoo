/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Assembled
public import AffineCore.Assembly.Statement.Uniqueness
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
# The data and the class of the assembled solution

Proposition 7.3 (`AssembledDataClass`) lists what the assembled fields satisfy at the start and on
the core: they take the datum `θ_in` and `u = 0` at time `0`, with `∇θ(0) = -A₀ e₁`, they are odd in
the sense of `InClassP` with even vorticity and pressure, their gradients at the origin are the
gradient and strain below the current stage, the temperature, the vorticity and the forces vanish
outside the ball of radius `R_H`, the initial pressure and force balance the buoyancy, and the
fields lie in the uniqueness class `InXClass` before `T_*`. `LipschitzClassBelow` adds the Lipschitz
class of the uniqueness theorem.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- Proposition 7.3 for given fields: the initial data, the symmetry class, the gradient `Gbelow`
and strain `Dbelow` at the origin with vorticity `2 ψ'` plus the ramped `Ω_j` of the planted layers
there, vanishing of the temperature, the vorticity and the forces outside the ball of radius `R_H`,
the balance of the initial pressure with buoyancy and force, and membership of `InXClass` on every
`[0, τ]` with `0 < τ < T_*`. -/
@[expose] def AssembledDataClass (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2) : Prop :=
  θ 0 = thetaIn P.A0 P.chi0 ∧ u 0 = uIn ∧
  HasFDerivAt (θ 0) (innerSL ℝ ((-P.A0) • (e 1 : R2))) 0 ∧
  HasFDerivAt (u 0) (0 : Mat2) 0 ∧
  (∀ t ∈ Ico 0 S.Tstar,
    Differentiable ℝ (θ t) ∧ Differentiable ℝ (u t) ∧ Differentiable ℝ (fu t) ∧
    Differentiable ℝ (p t) ∧
    InClassP (θ t) (u t) ∧ InClassP (fθ t) (fu t) ∧
    (∀ x : R2, curl2 (u t) (-x) = curl2 (u t) x) ∧
    (∀ x : R2, curl2 (fu t) (-x) = curl2 (fu t) x) ∧
    (∀ x : R2, p t (-x) = p t x) ∧
    u t 0 = 0 ∧ p t 0 = 0) ∧
  (∀ t ∈ Ico 0 S.Tstar, t ≤ S.tIn 1 →
    HasFDerivAt (θ t) (innerSL ℝ (S.Gbelow P N1 k 1 t)) 0 ∧
    HasFDerivAt (u t) (S.Dbelow P N1 k 1 t) 0 ∧ Mat2.tr (S.Dbelow P N1 k 1 t) = 0 ∧
    curl2 (u t) 0 = 2 * S.psidot t) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), t < S.Tstar →
    HasFDerivAt (θ t) (innerSL ℝ (S.Gbelow P N1 k (m + 1) t)) 0 ∧
    HasFDerivAt (u t) (S.Dbelow P N1 k (m + 1) t) 0 ∧ Mat2.tr (S.Dbelow P N1 k (m + 1) t) = 0 ∧
    curl2 (u t) 0 = 2 * S.psidot t + ∑ j ∈ Finset.Icc 1 m, S.ramp P N1 k j t * S.Omega j t) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, P.RH < ‖x‖ →
    θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
  (Differentiable ℝ (p 0) ∧ Differentiable ℝ (fu 0) ∧ ∀ x : R2, ∀ i : Fin 2,
    pd i (p 0) x = thetaIn P.A0 P.chi0 x * (if i = 1 then 1 else 0) + (fu 0 x) i) ∧
  (Differentiable ℝ (thetaIn P.A0 P.chi0) ∧ ∀ x : R2,
    curl2 (fu 0) x = forceOmegaBase P S 0 x ∧
    forceOmegaBase P S 0 x = -pd 0 (thetaIn P.A0 P.chi0) x) ∧
  (∀ τ : ℝ, 0 < τ → τ < S.Tstar → InXClass τ θ u)

/-- Proposition 7.3 holds for every assembled solution built on a readout satisfying
`StdHypFull`. -/
@[expose] def AssembledDataClassStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      AssembledDataClass P N1 k S θ p fθ u fu

/-- The fields lie in the Lipschitz class `InLipschitzClass 1 T'` for every `0 < T' < T_*`. -/
@[expose]
def LipschitzClassBelow (S : SkeletonReadout) (θ fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2) : Prop :=
  ∀ T' < S.Tstar, 0 < T' → InLipschitzClass 1 T' θ u fθ fu

/-- Every assembled solution built on a readout satisfying `StdHypFull` lies in the Lipschitz class
up to every time before `T_*`. -/
@[expose] def LipschitzClassBelowStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      LipschitzClassBelow S θ fθ u fu

end Assembly

end AffineCore
