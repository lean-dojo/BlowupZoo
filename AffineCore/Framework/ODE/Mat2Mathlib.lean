/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Mat2
public import Mathlib.LinearAlgebra.Trace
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
# Matching `Mat2` with Mathlib

We relate the hand-made 2×2 operations of `AffineCore.Mat2` to Mathlib: entries are those of
`LinearMap.toMatrix` in the standard basis, `tr` is `LinearMap.trace`, `transpose` is the adjoint,
and `cotrans M` is the inverse of the transpose of an invertible `M`. The last fact gives the
covector `ζ = M⁻ᵀ p` of a layer.
-/

public section

noncomputable section

open BoussinesqBlowup

namespace AffineCore
namespace Mat2

/-- `Mat2.entry A i k` is the `(i, k)` entry of the Mathlib matrix of `A` in the standard basis. -/
private theorem toMatrix_stdBasis_apply (A : Mat2) (i k : Fin 2) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (A : R2 →ₗ[ℝ] R2) i k = entry A i k := by rfl

/-- `Mat2.tr` agrees with Mathlib's `LinearMap.trace`. -/
theorem tr_eq_trace (A : Mat2) : Mat2.tr A = LinearMap.trace ℝ R2 (A : R2 →ₗ[ℝ] R2) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.trace_fin_two, toMatrix_stdBasis_apply, toMatrix_stdBasis_apply]
  rfl

example : Mat2 = (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl

/-- `Mat2.transpose` is the adjoint `ContinuousLinearMap.adjoint`, by definition. -/
theorem transpose_eq_adjoint (A : Mat2) : Mat2.transpose A = ContinuousLinearMap.adjoint A := by rfl

/-- For `det M ≠ 0`, `M ∘ (cotrans M)ᵀ` is the identity, so `cotrans M` is the inverse transpose. -/
theorem comp_transpose_cotrans (M : Mat2) (h : det M ≠ 0) :
    M.comp (transpose (cotrans M)) = ContinuousLinearMap.id ℝ R2 := by
  have h1 := cotrans_comp_transpose M h
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rw [ContinuousLinearMap.adjoint_comp] at h2
  unfold transpose at h2 ⊢
  rw [ContinuousLinearMap.adjoint_adjoint] at h2
  rw [h2, ContinuousLinearMap.adjoint_id]

/-- For `det M ≠ 0`, `(cotrans M)ᵀ ∘ M` is the identity. -/
theorem transpose_cotrans_comp (M : Mat2) (h : det M ≠ 0) :
    (transpose (cotrans M)).comp M = ContinuousLinearMap.id ℝ R2 := by
  have h1 := transpose_comp_cotrans M h
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rw [ContinuousLinearMap.adjoint_comp] at h2
  unfold transpose at h2 ⊢
  rw [ContinuousLinearMap.adjoint_adjoint] at h2
  rw [h2, ContinuousLinearMap.adjoint_id]

/-- For `det M ≠ 0`, the solution of `Mᵀ ζ = p` is `ζ = cotrans M p`. -/
theorem eq_cotrans_of_transpose_apply (M : Mat2) (h : det M ≠ 0) (ζ p : R2)
    (hζ : transpose M ζ = p) : ζ = cotrans M p := by
  have h1 := cotrans_comp_transpose M h
  have h2 := congrArg (fun T : Mat2 ↦ T ζ) h1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at h2
  rw [hζ] at h2
  exact h2.symm

end Mat2
end AffineCore
