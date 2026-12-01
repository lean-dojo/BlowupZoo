/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Two by two matrices on the plane

`Mat2` is the space of continuous linear maps of the plane `R2`, used for the flow maps and strains
of the affine core. We define coordinates (`entry`, `ofEntries`), the determinant, trace, transpose
and inverse transpose `cotrans`, the rotation generator `rotGen` with `rotGen v = perp v`, the
rotations `rot ψ` and the outer products `outer u v`, together with the plane vectors `perp v`,
`unitVec v` and `unitAt φ`. The covector of a layer with flow map `M` is `cotrans M p`, and
`cotrans M` inverts the transpose whenever `det M ≠ 0`.
-/

public section

noncomputable section

open BoussinesqBlowup

namespace AffineCore

/-- Two by two real matrices, as continuous linear maps of the plane `R2`. -/
abbrev Mat2 := R2 →L[ℝ] R2

/- Shortcut instances. Without them, instance search on `StageState` times out
from Mathlib v4.34 on. -/
/-- Scalar multiplication on `Mat2` is jointly continuous. -/
instance : ContinuousSMul ℝ Mat2 := inferInstance
/-- `Mat2` is complete, being finite dimensional. -/
instance : CompleteSpace Mat2 := FiniteDimensional.completeSpace ℝ _

namespace Mat2

/-- The quarter turn counterclockwise, `perp v = (-v₁, v₀)`. -/
@[expose] def perp (v : R2) : R2 := (-(v 1)) • e 0 + (v 0) • e 1

/-- The normalised vector `v / ‖v‖`, which is `0` for `v = 0`. -/
@[expose] def unitVec (v : R2) : R2 := (1 / ‖v‖) • v

/-- The unit vector `(sin φ, cos φ)`, the vertical `e₁` turned clockwise by the angle `φ`. -/
@[expose] def unitAt (φ : ℝ) : R2 := Real.sin φ • e 0 + Real.cos φ • e 1

/-- The coordinates of `unitAt φ` are `sin φ` and `cos φ`. -/
theorem unitAt_coord (φ : ℝ) : unitAt φ 0 = Real.sin φ ∧ unitAt φ 1 = Real.cos φ := by
  constructor <;> simp [unitAt, e]

/-- The `i`-th coordinate of the basis vector `e k` is `1` when `i = k` and `0` otherwise. -/
theorem e_apply (i k : Fin 2) : (e k : R2) i = if i = k then 1 else 0 := by
  simp [e]

/-- The coordinates of `perp v` are `-v₁` and `v₀`. -/
theorem perp_coord (v : R2) : perp v 0 = -(v 1) ∧ perp v 1 = v 0 := by
  constructor <;> simp [perp, e]

/-- The entry `M_ik`, the `i`-th coordinate of the image `M e_k`. -/
@[expose] def entry (M : Mat2) (i k : Fin 2) : ℝ := M (e k) i

/-- A matrix applied to a vector in coordinates, `(M v)_i = M_i0 v₀ + M_i1 v₁`. -/
theorem apply_coord (M : Mat2) (v : R2) (i : Fin 2) :
    M v i = entry M i 0 * v 0 + entry M i 1 * v 1 := by
  conv_lhs => rw [eq_smul_e_add_smul_e v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, entry]
  ring

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
@[expose] def ofEntries (a b c d : ℝ) : Mat2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (a • e 0 + c • e 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (b • e 0 + d • e 1)

/-- `ofEntries a b c d` sends `v` to `(a v₀ + b v₁, c v₀ + d v₁)`. -/
theorem ofEntries_apply (a b c d : ℝ) (v : R2) :
    ofEntries a b c d v 0 = a * v 0 + b * v 1 ∧ ofEntries a b c d v 1 = c * v 0 + d * v 1 := by
  constructor <;> simp [ofEntries, e] <;> ring

/-- The entries `M₀₀, M₀₁, M₁₀, M₁₁` of `ofEntries a b c d` are `a, b, c, d`. -/
theorem entry_ofEntries (a b c d : ℝ) :
    entry (ofEntries a b c d) 0 0 = a ∧ entry (ofEntries a b c d) 0 1 = b ∧
      entry (ofEntries a b c d) 1 0 = c ∧ entry (ofEntries a b c d) 1 1 = d := by
  simp only [entry]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(ofEntries_apply a b c d (e 0)).1]; simp [e_apply]
  · rw [(ofEntries_apply a b c d (e 1)).1]; simp [e_apply]
  · rw [(ofEntries_apply a b c d (e 0)).2]; simp [e_apply]
  · rw [(ofEntries_apply a b c d (e 1)).2]; simp [e_apply]

/-- Two plane vectors with the same two coordinates are equal. -/
theorem ext_coord {v w : R2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two matrices with the same four entries are equal. -/
theorem ext_entry {M N : Mat2} (h : ∀ i k, entry M i k = entry N i k) : M = N := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_coord
  · rw [apply_coord M v 0, apply_coord N v 0, h 0 0, h 0 1]
  · rw [apply_coord M v 1, apply_coord N v 1, h 1 0, h 1 1]

/-- The determinant `M₀₀ M₁₁ - M₀₁ M₁₀`. -/
@[expose] def det (M : Mat2) : ℝ := entry M 0 0 * entry M 1 1 - entry M 0 1 * entry M 1 0

/-- The trace `M₀₀ + M₁₁`. -/
@[expose] def tr (M : Mat2) : ℝ := entry M 0 0 + entry M 1 1

/-- The transpose, the adjoint of `M` for the Euclidean inner product. -/
@[expose] def transpose (M : Mat2) : Mat2 := ContinuousLinearMap.adjoint M

/-- The coordinates of the adjoint, `(Nᵀ v)_i = v₀ (N e_i)₀ + v₁ (N e_i)₁`. -/
theorem adjoint_coord (N : Mat2) (v : R2) (i : Fin 2) :
    (ContinuousLinearMap.adjoint N) v i = v 0 * N (e i) 0 + v 1 * N (e i) 1 := by
  have h : ∀ (w : R2), w i = inner ℝ w (e i) := by
    intro w
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h, ContinuousLinearMap.adjoint_inner_left, inner_coord]

/-- The entries of the transpose are those of `M` with the two indices swapped. -/
theorem entry_transpose (M : Mat2) (i k : Fin 2) : entry (transpose M) i k = entry M k i := by
  simp only [entry, transpose]
  rw [adjoint_coord]
  fin_cases k <;> simp [e_apply]

/-- The inverse transpose `M⁻ᵀ = (det M)⁻¹` times the matrix with rows `(M₁₁, -M₁₀)` and
`(-M₀₁, M₀₀)`. A layer with flow map `M` and planted unit vector `p` has covector `M⁻ᵀ p`. -/
@[expose] def cotrans (M : Mat2) : Mat2 :=
  (det M)⁻¹ • ofEntries (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0)

/-- For `det M ≠ 0`, the transpose composed with `cotrans M` is the identity. -/
theorem transpose_comp_cotrans (M : Mat2) (h : det M ≠ 0) :
    (transpose M).comp (cotrans M) = ContinuousLinearMap.id ℝ R2 := by
  apply ContinuousLinearMap.ext
  intro v
  have hd : det M = entry M 0 0 * entry M 1 1 - entry M 0 1 * entry M 1 0 := rfl
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    cotrans, FunLike.coe_smul, Pi.smul_apply]
  obtain ⟨h0, h1⟩ := ofEntries_apply (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0) v
  apply ext_coord
  · rw [apply_coord, entry_transpose, entry_transpose, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, h0, h1]
    field_simp
    rw [hd]; ring
  · rw [apply_coord, entry_transpose, entry_transpose, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, h0, h1]
    field_simp
    rw [hd]; ring

/-- For `det M ≠ 0`, `cotrans M` composed with the transpose is the identity, so `cotrans M` is
the two sided inverse of `Mᵀ`. -/
theorem cotrans_comp_transpose (M : Mat2) (h : det M ≠ 0) :
    (cotrans M).comp (transpose M) = ContinuousLinearMap.id ℝ R2 := by
  apply ContinuousLinearMap.ext
  intro v
  have hd : det M = entry M 0 0 * entry M 1 1 - entry M 0 1 * entry M 1 0 := rfl
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    cotrans, FunLike.coe_smul, Pi.smul_apply]
  obtain ⟨h0, h1⟩ := ofEntries_apply (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0)
    (transpose M v)
  have t0 := apply_coord (transpose M) v 0
  have t1 := apply_coord (transpose M) v 1
  rw [entry_transpose, entry_transpose] at t0 t1
  apply ext_coord
  · rw [PiLp.smul_apply, smul_eq_mul, h0, t0, t1]
    field_simp
    rw [hd]; ring
  · rw [PiLp.smul_apply, smul_eq_mul, h1, t0, t1]
    field_simp
    rw [hd]; ring

/-- The generator of rotations `R`, with rows `(0, -1)` and `(1, 0)`. On the core the base
velocity is the solid rotation `ψ' R x`. -/
@[expose] def rotGen : Mat2 := ofEntries 0 (-1) 1 0

/-- The rotation generator acts as the quarter turn, `R v = perp v`. -/
theorem rotGen_apply (v : R2) : rotGen v = perp v := by
  unfold rotGen
  obtain ⟨h0, h1⟩ := ofEntries_apply 0 (-1) 1 0 v
  obtain ⟨p0, p1⟩ := perp_coord v
  apply ext_coord
  · rw [h0, p0]; ring
  · rw [h1, p1]; ring

/-- The counterclockwise rotation by the angle `ψ`. -/
@[expose] def rot (ψ : ℝ) : Mat2 := ofEntries (Real.cos ψ) (-(Real.sin ψ)) (Real.sin ψ) (Real.cos ψ)

/-- The rotation by `ψ` sends `e₁` to `(-sin ψ, cos ψ)`. -/
theorem rot_e1_coord (ψ : ℝ) : rot ψ (e 1) 0 = -(Real.sin ψ) ∧ rot ψ (e 1) 1 = Real.cos ψ := by
  unfold rot
  obtain ⟨h0, h1⟩ := ofEntries_apply (Real.cos ψ) (-(Real.sin ψ)) (Real.sin ψ) (Real.cos ψ) (e 1)
  rw [h0, h1]
  simp [e_apply]

/-- Rotations have determinant `1`. -/
theorem det_rot (ψ : ℝ) : det (rot ψ) = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    entry_ofEntries (Real.cos ψ) (-(Real.sin ψ)) (Real.sin ψ) (Real.cos ψ)
  unfold det rot
  rw [h00, h01, h10, h11]
  have := Real.cos_sq_add_sin_sq ψ
  nlinarith [this]

/-- The identity has determinant `1`. -/
theorem det_id : det (ContinuousLinearMap.id ℝ R2) = 1 := by
  simp [det, entry, e_apply]

/-- The rotation generator is trace free. -/
theorem tr_rotGen : tr rotGen = 0 := by
  obtain ⟨h00, _, _, h11⟩ := entry_ofEntries (0 : ℝ) (-1) 1 0
  unfold tr rotGen
  rw [h00, h11]; ring

/-- The outer product `u ⊗ v`, the rank one map `w ↦ ⟨v, w⟩ u`. -/
@[expose] def outer (u v : R2) : Mat2 := (innerSL ℝ v).smulRight u

/-- Evaluation of the outer product, `(u ⊗ v) w = ⟨v, w⟩ u`, which holds by definition. -/
theorem outer_apply (u v w : R2) : outer u v w = (inner ℝ v w) • u := by rfl

end Mat2
end AffineCore
