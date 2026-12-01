/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import NavierStokes.Nonuniqueness.Exact.AuxSolve.TransportParity
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity
import Mathlib.Tactic.Field

/-!
# The table of the transposed derivative `(∇a)ᵀ u` of two fields of tables

## Motivation

The adjoint expression of the linearized stationary operator at a base field `a`
(`NavierStokes.stationaryVelocityAdjoint`) has the term `(∇a)ᵀ u`: the transposed derivative of
`a` applied to the field `u`. For two fields that are given by tables in the compactified radius
`β` and the polar angle `θ`, which table has the frame components of this term, with the weight
`sin β / cos² β`?

## The idea

The spherical frame is orthonormal, so the component `k` of `(∇a)ᵀ u` is
`∑_j ⟪e_j, (∇a) e_k⟫ ⟪e_j, u⟫`: the column `k` of the frame matrix of the derivative of `a`,
paired with the components of `u`. In the variables `(β, θ)` the frame matrix is PDEAtlas's
`compactifiedGradientMatrix`. Its first column has the factor `cos² β / s` and the other two the
factor `cos β / (s sin β)`. The components of the two fields are `cos β · A_j` and `cos β · U_j`.
With the weight `sin β / cos² β` every `sin β` in a denominator cancels, and the result is

* radial: `(sin β cos β / s) ∑_j (cos β ∂_β A_j - sin β A_j) U_j`;
* polar: `(cos β / s) ((∂_θ A_0 - A_1) U_0 + (∂_θ A_1 + A_0) U_1 + ∂_θ A_2 U_2)`;
* azimuthal: `(cos β / s) (A_0 U_2 - A_2 U_0 + cos θ A_1 (U_2 / sin θ) - cos θ (A_2 / sin θ) U_1)`.

One quotient is left, by `sin θ` in the azimuthal component. It is taken of the two swirl
tables, as in the convection table of level 8, and exists when they have no cosine in `θ`.

## Main results

All for tables of any degrees, with output degrees `Nβ ≥ Kβ + Mβ + 3` and `Nθ ≥ Kθ + Mθ + 1`,
where `(Kβ, Kθ)` is the degree of `A` and `(Mβ, Mθ)` that of `U` (scope: all).

* `transposedConvection` (coefficients in any field): the three tables.
* `eval_transposedConvection_zero`, `eval_transposedConvection_one`,
  `eval_transposedConvection_two` (real coefficients): their values, the three formulas above.
* `inner_frame_adjoint_fderiv` (real coefficients, swirl tables without cosines in `θ`, every
  point off the axis): the frame component `k` of `(∇a)ᵀ u`, times `sin β / cos² β`, is the value
  of `transposedConvection s A U k`.
* `transposedConvection_parityAtθ_zero` (real coefficients, tables of `A` and of `U` with the
  parities about `θ = 0` of an axisymmetric velocity): so has the table.
* `transposedConvection_parityAtθ_pi_div_two` (real coefficients, tables of `A` with the parities
  about `θ = π/2` of a velocity even in `z`, tables of `U` with those of a velocity odd in `z`,
  swirl tables without cosines in `θ`): the table has the parities of a velocity odd in `z`.

## Relations

Uses PDEAtlas's `frame_fderiv_axisymmetricField_compactifiedProfile`,
`axisymmetricField_compactifiedProfile_point`, `inner_eq_sum_frame`, `inner_frame_frameVector`
and `TrigPoly2.eval_divSinθ_mul_sin`, Mathlib's `ContinuousLinearMap.adjoint_inner_right`, and
level 8's `field`, `profile` and `swirlDivSinθ`. The twin for the transport `(a·∇)u` is level
8's `convection` with `inner_frame_convection`, whose proof this module follows. Level 8's
`gradient s A` is the same frame matrix as a table, for tables that can be divided by `sin β`
(`Supported`); the table here is `sin β / cos β` times its column `k` paired with `U`, and needs
no quotient by `sin β`. The two parity statements are proved by the tactic `table_parity` of
`Exact/AuxSolve/TransportParity.lean`, which has the same statements for `drift` and
`convection`. `Exact/AuxSolve/FirstOrderFrame.lean` extends `inner_frame_adjoint_fderiv` to
fields that agree with fields of tables near the point, and `Exact/AuxSolve/SolveTables.lean`
uses the table for the adjoint residual of a stored odd field at a profile.

## What stays open

The parities of the table in `β` are not stated. About `θ = π/2` only the case of a base even
in `z` and a field odd in `z` is stated. The identity with the table `gradient` is not stated
in Lean. That the table commutes with ring homomorphisms of the coefficients, which level 8 has
for `gradient` (`map_gradient`), is not stated either.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ}

/-- The weighted transposed term `(∇a)ᵀ u` in frame components, for the velocity `a` with tables
`A` and the velocity `u` with tables `U`. With `S = sin β`, `c = cos β`: the radial table is
`(S c / s) ∑_j (c ∂_β A_j - S A_j) U_j`, the polar table
`(c / s) (∂_θ A_0 U_0 - A_1 U_0 + ∂_θ A_1 U_1 + A_0 U_1 + ∂_θ A_2 U_2)` and the azimuthal table
`(c / s) (A_0 U_2 - A_2 U_0 + cos θ A_1 (U_2 / sin θ) - cos θ (A_2 / sin θ) U_1)`, the two
quotients by `sin θ` being `swirlDivSinθ`. Every summand is a product of two tables, so that
the signs of its parities multiply. -/
def transposedConvection {R : Type} [Field R] (s : R) (A : Fin 3 → TrigPoly2 Kβ Kθ R)
    (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![(1 / s) • (sinβ.mul (cosβ.mul
        ((cosβ.mul (A 0).dβ - sinβ.mul (A 0)).mul (U 0) +
          (cosβ.mul (A 1).dβ - sinβ.mul (A 1)).mul (U 1) +
          (cosβ.mul (A 2).dβ - sinβ.mul (A 2)).mul (U 2)))).resize,
    (1 / s) • (cosβ.mul ((A 0).dθ.mul (U 0) - (A 1).mul (U 0) + (A 1).dθ.mul (U 1) +
        (A 0).mul (U 1) + (A 2).dθ.mul (U 2))).resize,
    (1 / s) • ((cosβ.mul ((A 0).mul (U 2) - (A 2).mul (U 0))).resize +
      (cosβ.mul (cosθ.mul ((A 1).mul (swirlDivSinθ U)))).resize -
      (cosβ.mul (cosθ.mul ((swirlDivSinθ A).mul (U 1)))).resize)]

/-! ### Values -/

/-- The radial table of the transposed term evaluates to
`(sin β cos β / s) ∑_j (cos β ∂_β A_j - sin β A_j) U_j` when the output degrees contain the
products: `Nβ ≥ Kβ + Mβ + 3` and `Nθ ≥ Kθ + Mθ + 1`. -/
theorem eval_transposedConvection_zero (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ)
    (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (transposedConvection s A U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.sin β * Real.cos β *
        ((Real.cos β * (A 0).dβ.eval β θ - Real.sin β * (A 0).eval β θ) * (U 0).eval β θ +
          (Real.cos β * (A 1).dβ.eval β θ - Real.sin β * (A 1).eval β θ) * (U 1).eval β θ +
          (Real.cos β * (A 2).dβ.eval β θ - Real.sin β * (A 2).eval β θ) * (U 2).eval β θ)) := by
  simp (disch := omega) only [transposedConvection, Matrix.cons_val_zero, eval_smul, eval_add,
    eval_sub, eval_resize, eval_mul, eval_sinβ, eval_cosβ, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- The polar table of the transposed term evaluates to
`(cos β / s) ((∂_θ A_0 - A_1) U_0 + (∂_θ A_1 + A_0) U_1 + ∂_θ A_2 U_2)` when the output degrees
contain the products: `Nβ ≥ Kβ + Mβ + 3` and `Nθ ≥ Kθ + Mθ + 1`. -/
theorem eval_transposedConvection_one (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ)
    (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (transposedConvection s A U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.cos β * (((A 0).dθ.eval β θ - (A 1).eval β θ) * (U 0).eval β θ +
        ((A 1).dθ.eval β θ + (A 0).eval β θ) * (U 1).eval β θ +
        (A 2).dθ.eval β θ * (U 2).eval β θ)) := by
  simp (disch := omega) only [transposedConvection, Matrix.cons_val_one, Matrix.cons_val_zero,
    eval_smul, eval_add, eval_sub, eval_resize, eval_mul, eval_cosβ, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- The azimuthal table of the transposed term evaluates to
`(cos β / s) (A_0 U_2 - A_2 U_0 + cos θ A_1 (U_2 / sin θ) - cos θ (A_2 / sin θ) U_1)`, with the
quotient tables `swirlDivSinθ U` and `swirlDivSinθ A`, when the output degrees contain the
products: `Nβ ≥ Kβ + Mβ + 3` and `Nθ ≥ Kθ + Mθ + 1`. -/
theorem eval_transposedConvection_two (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ)
    (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (transposedConvection s A U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.cos β * ((A 0).eval β θ * (U 2).eval β θ - (A 2).eval β θ * (U 0).eval β θ +
        Real.cos θ * (A 1).eval β θ * (swirlDivSinθ U).eval β θ -
        Real.cos θ * (swirlDivSinθ A).eval β θ * (U 1).eval β θ)) := by
  simp (disch := omega) only [transposedConvection, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, eval_smul, eval_add, eval_sub, eval_resize, eval_mul, eval_cosβ,
    eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-! ### The frame identity -/

/-- **The weighted transposed term `(∇a)ᵀ u` in frame components.** Let `a` and `u` be the
fields of the tables `A` and `U` at one scale `s > 0`, and let the swirl tables `A 2` and `U 2`
have no cosine in `θ`. At the point of radius `s tan β`, `β ∈ (0, π/2)`, and polar angle
`θ ∈ (0, π)`, the frame component `k` of the adjoint of the derivative of `a` applied to `u`,
times `sin β / cos² β`, is the value of `transposedConvection s A U k`, for all output degrees
`Nβ ≥ Kβ + Mβ + 3` and `Nθ ≥ Kθ + Mθ + 1`.

The adjoint moves the derivative to the frame vector; the pairing is expanded in the frame; the
frame matrix of the derivative is `compactifiedGradientMatrix`, and the components of `u` are
`cos β` times its tables. The two quotients by `sin θ` of the azimuthal component are replaced
by the quotient tables. -/
theorem inner_frame_adjoint_fderiv {s β θ : ℝ} (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ}
    {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hA : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      ContinuousLinearMap.adjoint (fderiv ℝ (field s A) (point (s * Real.tan β) θ φ))
        (field s U (point (s * Real.tan β) θ φ))⟫ =
      (transposedConvection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hS : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hQA : (A 2).eval β θ = (swirlDivSinθ A).eval β θ * Real.sin θ :=
    (eval_divSinθ_mul_sin _ hA β θ).symm
  have hQU : (U 2).eval β θ = (swirlDivSinθ U).eval β θ * Real.sin θ :=
    (eval_divSinθ_mul_sin _ hU β θ).symm
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_sum_frame θ φ, Fin.sum_univ_three,
    field, field]
  simp only [frame_fderiv_axisymmetricField_compactifiedProfile (φ := φ) hs hβ hθ
    (contDiff_profile A).contDiffAt,
    axisymmetricField_compactifiedProfile_point (g := profile U) hs hβ hθ φ,
    inner_frame_frameVector]
  fin_cases k
  · simp only [Fin.zero_eta, compactifiedGradientMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, profile,
      deriv_cos_mul_eval_β]
    rw [eval_transposedConvection_zero s A U β θ h₁ h₂]
    field
  · simp only [Fin.mk_one, compactifiedGradientMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, profile,
      deriv_const_mul_eval_θ]
    rw [eval_transposedConvection_one s A U β θ h₁ h₂]
    field
  · simp only [Fin.reduceFinMk, compactifiedGradientMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, profile]
    rw [eval_transposedConvection_two s A U β θ h₁ h₂, hQA, hQU]
    field

/-! ### Parities in `θ` -/

section Parity

variable {s : ℝ} {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- If the tables of `A` and of `U` have the parities of an axisymmetric velocity about `θ = 0`
(radial even, polar and swirl odd), so does the table `transposedConvection s A U` of the
transposed term. Every summand of the table is a product, and the quotients by `sin θ` are even
about `θ = 0` for every table. -/
theorem transposedConvection_parityAtθ_zero (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ 0 (![true, false, false] k) (A k))
    (hU : ∀ k, ParityAtθ 0 (![true, false, false] k) (U k)) (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k)
      (transposedConvection s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  table_parity transposedConvection hA hU k

/-- If the tables of `A` have the parities of a velocity even in `z` about `θ = π/2` (radial and
swirl even, polar odd) and those of `U` the parities of a velocity odd in `z` (radial and swirl
odd, polar even), then the table `transposedConvection s A U` of the transposed term has the
parities of a velocity odd in `z`. The swirl tables must have no cosine in `θ`. -/
theorem transposedConvection_parityAtθ_pi_div_two
    (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0) (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ (Real.pi / 2) (![true, false, true] k) (A k))
    (hU : ∀ k, ParityAtθ (Real.pi / 2) (![false, true, false] k) (U k)) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k)
      (transposedConvection s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  table_parity transposedConvection hA hU k

end Parity

end NavierStokes.SpectralProfile.CompactifiedTrig
