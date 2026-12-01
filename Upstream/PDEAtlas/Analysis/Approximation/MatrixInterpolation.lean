/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.BilinearInterpolation
public import Upstream.SymLean.Numerics.MatrixEigenvalues
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Eigenvalue bounds of a matrix-valued function on a cell

## Motivation

A symmetric matrix `Q(s, θ)` depends on two variables, and its largest eigenvalue is known at
the four vertices of a rectangular cell. How much larger can it be inside the cell, if the
second derivatives of `Q` are bounded in the Frobenius norm?

## The idea

Fix a vector `x`. The scalar function `(s, θ) ↦ xᵀ Q(s, θ) x` has the second derivatives
`xᵀ ∂ss Q x` and `xᵀ ∂θθ Q x`, which are at most `Dss |x|²` and `Dθθ |x|²` in absolute value
when the Frobenius norms of `∂ss Q` and `∂θθ Q` are at most `Dss` and `Dθθ`. The error bound of
bilinear interpolation, with the pure second derivatives only, gives
`|xᵀ Q x - I(s, θ)| ≤ (hs² Dss + hθ² Dθθ) |x|² / 8` for the interpolant `I` of the four vertex
values. The interpolant is a convex combination of the vertex values. So a bound `M |x|²` of
the form at the vertices gives `(M + (hs² Dss + hθ² Dθθ) / 8) |x|²` in the cell, and the same
with the opposite signs for lower bounds. For symmetric `Q` these are bounds of the largest and
of the smallest eigenvalue.

## Main results

* `MatrixCellBound` (definition): the hypotheses, entry by entry, on a cell `[a, b] × [c, d]`.
* `MatrixCellBound.abs_quadForm_sub_bilinearInterpolant_le` (all matrix functions with these
  bounds): the interpolation error of the quadratic form.
* `MatrixCellBound.dotProduct_mulVec_le`, `MatrixCellBound.le_dotProduct_mulVec` (all such
  functions): the upper and the lower bound of the form in the cell from the four vertices.
* `MatrixCellBound.eigenvalues_le`, `MatrixCellBound.le_eigenvalues` (all symmetric such
  functions): `λmax(Q(s, θ)) ≤ max λmax(vertices) + (hs² Dss + hθ² Dθθ) / 8` and
  `λmin(Q(s, θ)) ≥ min λmin(vertices) - (hs² Dss + hθ² Dθθ) / 8`.
* `le_bilinearInterpolant` (all functions): a common lower bound of the vertex values bounds
  the interpolant from below.

## Relations

The scalar estimate is `abs_sub_bilinearInterpolant_le`, and the bound of the interpolant
`bilinearInterpolant_le`. The form of the second derivative is bounded by
`CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius`, and the eigenvalue forms come from
`CAS.Numerics.eigenvalues_le_iff_quadFormLE` and `CAS.Numerics.le_eigenvalues_iff`. Level 8 of
BlowupZoo runs this argument inline for the compensation matrix, in
`NavierStokes.SpectralProfile.publishedCompensation_hemisphere_quadForm_le` and three more
places; they are instances of `MatrixCellBound.dotProduct_mulVec_le`. The quadratic form of a
Gram-type matrix `∑ᵢ (∑ₖ uₖ Gᵢₖ)²` has its own cell bound,
`PDE.Analysis.TrigPoly2.quadForm_le_of_cell`.

## What stays open

The hypotheses ask for classical second derivatives of every entry inside the cell. A function
that is only piecewise smooth is covered by cells that do not cross the breaks.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Section 7.4, pp. 67-68.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Approximation

/-- A common lower bound of the four vertex values bounds the bilinear interpolant from below.
It is `bilinearInterpolant_le` for `-f`. -/
theorem le_bilinearInterpolant {f : ℝ → ℝ → ℝ} {a b c d x y B : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hac : B ≤ f a c) (had : B ≤ f a d)
    (hbc : B ≤ f b c) (hbd : B ≤ f b d) : B ≤ bilinearInterpolant f a b c d x y := by
  have h := bilinearInterpolant_le (f := fun u v ↦ -f u v) (B := -B) hab hcd hx hy
    (neg_le_neg hac) (neg_le_neg had) (neg_le_neg hbc) (neg_le_neg hbd)
  have e : bilinearInterpolant (fun u v ↦ -f u v) a b c d x y =
      -bilinearInterpolant f a b c d x y := by
    simp only [bilinearInterpolant, linearInterpolant]
    ring
  rw [e] at h
  linarith

variable {ι : Type*} [Fintype ι]

/-- The hypotheses of the matrix interpolation estimate on the cell `[a, b] × [c, d]`: every
entry of `Q` is continuous in each variable on the closed cell and has the classical first and
second derivatives `Qs`, `Qss` in the first variable and `Qθ`, `Qθθ` in the second inside the
cell, and the Frobenius norms of `Qss` and `Qθθ` are at most `Dss` and `Dθθ` there. -/
structure MatrixCellBound (Q Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix ι ι ℝ) (a b c d Dss Dθθ : ℝ) :
    Prop where
  /-- Every entry is continuous in the first variable on `[a, b]`. -/
  contS : ∀ i j, ∀ θ ∈ Set.Icc c d, ContinuousOn (fun s ↦ Q s θ i j) (Set.Icc a b)
  /-- `Qs` is the derivative in the first variable inside `(a, b)`. -/
  derivS : ∀ i j, ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b,
    HasDerivAt (fun z ↦ Q z θ i j) (Qs s θ i j) s
  /-- `Qss` is the second derivative in the first variable inside `(a, b)`. -/
  derivSS : ∀ i j, ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b,
    HasDerivAt (fun z ↦ Qs z θ i j) (Qss s θ i j) s
  /-- The Frobenius norm of `Qss` is at most `Dss`. -/
  boundS : ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b, ∑ i, ∑ j, Qss s θ i j ^ 2 ≤ Dss ^ 2
  /-- Every entry is continuous in the second variable on `[c, d]`. -/
  contθ : ∀ i j, ∀ s ∈ Set.Icc a b, ContinuousOn (fun θ ↦ Q s θ i j) (Set.Icc c d)
  /-- `Qθ` is the derivative in the second variable inside `(c, d)`. -/
  derivθ : ∀ i j, ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d,
    HasDerivAt (fun z ↦ Q s z i j) (Qθ s θ i j) θ
  /-- `Qθθ` is the second derivative in the second variable inside `(c, d)`. -/
  derivθθ : ∀ i j, ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d,
    HasDerivAt (fun z ↦ Qθ s z i j) (Qθθ s θ i j) θ
  /-- The Frobenius norm of `Qθθ` is at most `Dθθ`. -/
  boundθ : ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d, ∑ i, ∑ j, Qθθ s θ i j ^ 2 ≤ Dθθ ^ 2
  /-- The bound `Dss` is nonnegative. -/
  nonnegS : 0 ≤ Dss
  /-- The bound `Dθθ` is nonnegative. -/
  nonnegθ : 0 ≤ Dθθ

namespace MatrixCellBound

variable {Q Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix ι ι ℝ} {a b c d Dss Dθθ : ℝ}

/-- **Interpolation error of the quadratic form.** On a cell with `MatrixCellBound`, the form
`xᵀ Q(s, θ) x` differs from the bilinear interpolant of its four vertex values by at most
`Dss |x|² (b - a)² / 8 + Dθθ |x|² (d - c)² / 8`. This is `abs_sub_bilinearInterpolant_le` for
the scalar function `(s, θ) ↦ xᵀ Q(s, θ) x`, whose second derivatives are forms of `Qss` and
`Qθθ`. -/
theorem abs_quadForm_sub_bilinearInterpolant_le
    (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ) (hab : a < b) (hcd : c < d)
    (x : ι → ℝ) {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |∑ i, ∑ j, Q s θ i j * x i * x j -
        bilinearInterpolant (fun u v ↦ ∑ i, ∑ j, Q u v i j * x i * x j) a b c d s θ| ≤
      Dss * (∑ i, x i ^ 2) * (b - a) ^ 2 / 8 + Dθθ * (∑ i, x i ^ 2) * (d - c) ^ 2 / 8 :=
  abs_sub_bilinearInterpolant_le
    (f := fun u v ↦ ∑ i, ∑ j, Q u v i j * x i * x j)
    (fx := fun u v ↦ ∑ i, ∑ j, Qs u v i j * x i * x j)
    (fxx := fun u v ↦ ∑ i, ∑ j, Qss u v i j * x i * x j)
    (fy := fun u v ↦ ∑ i, ∑ j, Qθ u v i j * x i * x j)
    (fyy := fun u v ↦ ∑ i, ∑ j, Qθθ u v i j * x i * x j) hab hcd
    (fun v hv ↦ continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hQ.contS i j v hv).mul_const (x i)).mul_const (x j))
    (fun v hv u hu ↦ HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hQ.derivS i j v hv u hu).mul_const (x i)).mul_const (x j))
    (fun v hv u hu ↦ HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hQ.derivSS i j v hv u hu).mul_const (x i)).mul_const (x j))
    (fun v hv u hu ↦
      CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius hQ.nonnegS (hQ.boundS v hv u hu) x)
    (fun u hu ↦ continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hQ.contθ i j u hu).mul_const (x i)).mul_const (x j))
    (fun u hu v hv ↦ HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hQ.derivθ i j u hu v hv).mul_const (x i)).mul_const (x j))
    (fun u hu v hv ↦ HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hQ.derivθθ i j u hu v hv).mul_const (x i)).mul_const (x j))
    (fun u hu v hv ↦
      CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius hQ.nonnegθ (hQ.boundθ u hu v hv) x)
    hs hθ

/-- **Matrix interpolation estimate, upper form** (Hou, Wang and Yang, Section 7.4). On a cell
with `MatrixCellBound`, if `xᵀ Q x ≤ M |x|²` at the four vertices, then
`xᵀ Q(s, θ) x ≤ (M + ((b - a)² Dss + (d - c)² Dθθ) / 8) |x|²` in the cell. The interpolant of
the vertex values is at most `M |x|²`, and the interpolation error is the remainder. -/
theorem dotProduct_mulVec_le (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ)
    (hab : a < b) (hcd : c < d) (x : ι → ℝ) {M : ℝ}
    (hac : x ⬝ᵥ Q a c *ᵥ x ≤ M * (x ⬝ᵥ x)) (had : x ⬝ᵥ Q a d *ᵥ x ≤ M * (x ⬝ᵥ x))
    (hbc : x ⬝ᵥ Q b c *ᵥ x ≤ M * (x ⬝ᵥ x)) (hbd : x ⬝ᵥ Q b d *ᵥ x ≤ M * (x ⬝ᵥ x))
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    x ⬝ᵥ Q s θ *ᵥ x ≤ (M + (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8) * (x ⬝ᵥ x) := by
  have hv : ∀ u v, x ⬝ᵥ Q u v *ᵥ x = ∑ i, ∑ j, Q u v i j * x i * x j := fun u v ↦
    (CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec (Q u v) x).symm
  rw [hv, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct x] at hac had hbc hbd ⊢
  have hint := bilinearInterpolant_le (f := fun u v ↦ ∑ i, ∑ j, Q u v i j * x i * x j)
    hab hcd hs hθ hac had hbc hbd
  have hup := (abs_le.mp (hQ.abs_quadForm_sub_bilinearInterpolant_le hab hcd x hs hθ)).2
  have e : (M + (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8) * ∑ i, x i ^ 2 =
      M * (∑ i, x i ^ 2) + (Dss * (∑ i, x i ^ 2) * (b - a) ^ 2 / 8 +
        Dθθ * (∑ i, x i ^ 2) * (d - c) ^ 2 / 8) := by ring
  rw [e]
  linarith

/-- **Matrix interpolation estimate, lower form** (Hou, Wang and Yang, Section 7.4). On a cell
with `MatrixCellBound`, if `m |x|² ≤ xᵀ Q x` at the four vertices, then
`(m - ((b - a)² Dss + (d - c)² Dθθ) / 8) |x|² ≤ xᵀ Q(s, θ) x` in the cell. -/
theorem le_dotProduct_mulVec (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ)
    (hab : a < b) (hcd : c < d) (x : ι → ℝ) {m : ℝ}
    (hac : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q a c *ᵥ x) (had : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q a d *ᵥ x)
    (hbc : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q b c *ᵥ x) (hbd : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q b d *ᵥ x)
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    (m - (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8) * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q s θ *ᵥ x := by
  have hv : ∀ u v, x ⬝ᵥ Q u v *ᵥ x = ∑ i, ∑ j, Q u v i j * x i * x j := fun u v ↦
    (CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec (Q u v) x).symm
  rw [hv, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct x] at hac had hbc hbd ⊢
  have hint := le_bilinearInterpolant (f := fun u v ↦ ∑ i, ∑ j, Q u v i j * x i * x j)
    hab hcd hs hθ hac had hbc hbd
  have hlow := (abs_le.mp (hQ.abs_quadForm_sub_bilinearInterpolant_le hab hcd x hs hθ)).1
  have e : (m - (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8) * ∑ i, x i ^ 2 =
      m * (∑ i, x i ^ 2) - (Dss * (∑ i, x i ^ 2) * (b - a) ^ 2 / 8 +
        Dθθ * (∑ i, x i ^ 2) * (d - c) ^ 2 / 8) := by ring
  rw [e]
  linarith

variable [DecidableEq ι]

/-- **The largest eigenvalue on a cell** (Hou, Wang and Yang, Section 7.4). For a symmetric
matrix function with `MatrixCellBound`, if every eigenvalue at the four vertices is at most `M`,
then every eigenvalue at every point of the cell is at most
`M + ((b - a)² Dss + (d - c)² Dθθ) / 8`. In the paper's words:
`λmax(Q) ≤ max λmax(Q_{i,j}) + (hs² Dss + hθ² Dθθ) / 8`. -/
theorem eigenvalues_le (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ) (hab : a < b)
    (hcd : c < d) (hsymm : ∀ u v, (Q u v).IsHermitian) {M : ℝ}
    (hac : ∀ k, (hsymm a c).eigenvalues k ≤ M) (had : ∀ k, (hsymm a d).eigenvalues k ≤ M)
    (hbc : ∀ k, (hsymm b c).eigenvalues k ≤ M) (hbd : ∀ k, (hsymm b d).eigenvalues k ≤ M)
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) (k : ι) :
    (hsymm s θ).eigenvalues k ≤ M + (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8 :=
  CAS.Numerics.eigenvalues_le_of_quadFormLE (hsymm s θ)
    (fun x ↦ hQ.dotProduct_mulVec_le hab hcd x
      (CAS.Numerics.quadFormLE_of_eigenvalues_le (hsymm a c) hac x)
      (CAS.Numerics.quadFormLE_of_eigenvalues_le (hsymm a d) had x)
      (CAS.Numerics.quadFormLE_of_eigenvalues_le (hsymm b c) hbc x)
      (CAS.Numerics.quadFormLE_of_eigenvalues_le (hsymm b d) hbd x) hs hθ) k

/-- **The smallest eigenvalue on a cell** (Hou, Wang and Yang, Section 7.4). For a symmetric
matrix function with `MatrixCellBound`, if every eigenvalue at the four vertices is at least
`m`, then every eigenvalue at every point of the cell is at least
`m - ((b - a)² Dss + (d - c)² Dθθ) / 8`. -/
theorem le_eigenvalues (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ) (hab : a < b)
    (hcd : c < d) (hsymm : ∀ u v, (Q u v).IsHermitian) {m : ℝ}
    (hac : ∀ k, m ≤ (hsymm a c).eigenvalues k) (had : ∀ k, m ≤ (hsymm a d).eigenvalues k)
    (hbc : ∀ k, m ≤ (hsymm b c).eigenvalues k) (hbd : ∀ k, m ≤ (hsymm b d).eigenvalues k)
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) (k : ι) :
    m - (Dss * (b - a) ^ 2 + Dθθ * (d - c) ^ 2) / 8 ≤ (hsymm s θ).eigenvalues k :=
  CAS.Numerics.le_eigenvalues_of_forall_le (hsymm s θ)
    (fun x ↦ hQ.le_dotProduct_mulVec hab hcd x
      (CAS.Numerics.forall_le_of_le_eigenvalues (hsymm a c) hac x)
      (CAS.Numerics.forall_le_of_le_eigenvalues (hsymm a d) had x)
      (CAS.Numerics.forall_le_of_le_eigenvalues (hsymm b c) hbc x)
      (CAS.Numerics.forall_le_of_le_eigenvalues (hsymm b d) hbd x) hs hθ) k

end MatrixCellBound

end PDE.Analysis.Approximation
