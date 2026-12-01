/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
# The flow map comparison of Lemma 4.4

We state Lemma 4.4 (c): a flow map driven by a trace-free strain is bounded by the integral of the
symmetric part of the strain, once the covector it transports stays in a band.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore

namespace StageAnalysis

/-- The frame of Lemma 4.4 on `[t₀, t₁]`: a continuous trace-free strain `D` and a flow map `M` with
`M' = D M` and `M(t₀) = 1`. -/
@[expose] def IsStrainFlow (t₀ t₁ : ℝ)
    (D M : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) : Prop :=
  t₀ ≤ t₁ ∧
    ContinuousOn D (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁,
      LinearMap.trace ℝ _ (D t : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0) ∧
    ContinuousOn M (Icc t₀ t₁) ∧ (∀ t ∈ Ioo t₀ t₁, HasDerivAt M ((D t).comp (M t)) t) ∧
    M t₀ = ContinuousLinearMap.id ℝ _

/-- The setting of Lemma 4.4: the frame together with a unit vector `p` and a covector `ζ` with
`M^T ζ = p` whose length stays in `[ζlo, ζhi]` with `ζlo > 0`. -/
@[expose] def StrainFlowCovector (t₀ t₁ ζlo ζhi : ℝ)
    (D M : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (ζ : ℝ → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsStrainFlow t₀ t₁ D M ∧ 0 < ζlo ∧ ‖p‖ = 1 ∧
    (∀ t ∈ Icc t₀ t₁, ContinuousLinearMap.adjoint (M t) (ζ t) = p) ∧
    (∀ t ∈ Icc t₀ t₁, ζlo ≤ ‖ζ t‖ ∧ ‖ζ t‖ ≤ ζhi)

/-- Lemma 4.4 (c). In the setting of the lemma, `‖M(t₁)‖ ≤ ζhi (1 + 2 ζlo⁻² ∫ ‖sym D‖) + ζlo⁻¹`,
with `sym D` the symmetric part of the strain. -/
@[expose] def FlowMapNormBoundStatement : Prop :=
  ∀ (t₀ t₁ ζlo ζhi : ℝ) (D M : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (ζ : ℝ → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)),
    StrainFlowCovector t₀ t₁ ζlo ζhi D M ζ p →
    ‖M t₁‖ ≤
      ζhi * (1 + 2 * (ζlo ^ 2)⁻¹ *
          ∫ t in t₀..t₁, ‖(2 : ℝ)⁻¹ • (D t + ContinuousLinearMap.adjoint (D t))‖) + ζlo⁻¹

end StageAnalysis

end AffineCore
