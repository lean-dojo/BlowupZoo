/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.ShapeJetUnit
import PDE.Analysis.Scalar.Discrete
import PDE.Analysis.Scalar.Sums

/-!
# A spline given by jets is joined to the order of its jets

The splines must have matching derivatives up to a given order across the mesh lines, and for a
spline given by jets this order is built in. `Breakdown.CertCell.GivenShape.jetSplineJoined` proves
it, as `JetSplineJoined`: a jet spline `H` with jet axes on `[0, 1]` and `[-1, 1]` satisfies
`IsJoinedSpline (H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline`. At an interior break the
polynomials of a degree of freedom on the two sides have equal derivatives of order below the depth.
`NavierStokes.Unforced.CertCell.ShapeJetValid`, `NavierStokes.Unforced.CertCell.CellLayerJunctions`
and five modules of `CellReduction` use it.

## Motivation

The splines of the given field must be continuously differentiable to a given order across
the mesh lines of the chart. When a spline is given by jets, the order is built in. This
module proves it (`JetSplineJoined`). It serves the validity of the shape data of the cell
layer (question `unforced`).

## The idea

On each cell of a jet axis the degrees of freedom are of two kinds. A node `(k, p)` stands
for the derivative of order `p` at the break `k`; its polynomial on the cell to the right
of the break is `nodalLeft`, on the cell to the left `nodalRight`, and zero on all other
cells. A bubble lives on one cell. The derivatives of order below the depth `n` of
`nodalLeft` at its left end are `1` in order `p` and `0` otherwise and vanish at its right
end; `nodalRight` is the mirror image; a bubble vanishes to order `n` at both ends. Hence
at an interior break the derivatives of order below `n` of the polynomial of any degree of
freedom agree from both sides. A piece of the spline is a sum of products of a polynomial
in `t` and a polynomial in `x`; derivatives and evaluation in one variable act on one
factor. So the spline is joined to order `n_t - 1` in `t` and `n_x - 1` in `x`.

## Main results

* **all** `Breakdown.CertCell.GivenShape.jetSplineJoined`: the proposition
  `JetSplineJoined`. For every jet spline `H` whose first axis is a jet axis on `[0, 1]`
  and whose second axis is one on `[-1, 1]`,
  `IsJoinedSpline (H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline`.
* **all** `Breakdown.CertCell.GivenShape.jetSplineJoined_of_endJets`: the same from the six
  statements on the end derivatives of `nodalLeft`, `nodalRight` and `bubblePoly`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.dofPoly_jets_agree`: under the six
  statements, for a jet axis with increasing breaks, an interior break `i`, an order
  `o < A.depth` and a degree of freedom `d`, the derivatives of order `o` of
  `A.dofPoly (i - 1) d` and of `A.dofPoly i d` at the break `i` are equal.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.toSpline_piece`: the piece `(i, j)` of
  `H.toSpline` is the sum over the degrees of freedom `d`, `e` of the two axes of
  `H.coef d e` times the polynomial of `d` in `t` times the polynomial of `e` in `x`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.atFirst_term`,
  `Breakdown.CertCell.GivenShape.Internal.atSecond_term`,
  `Breakdown.CertCell.GivenShape.Internal.atFirst_sum`,
  `Breakdown.CertCell.GivenShape.Internal.atSecond_sum`: evaluating the first (second)
  variable of a product term evaluates its first (second) factor, and is additive.

The other 12 public declarations are steps: partial derivatives of the embedded
polynomials and of product terms, sums, and the breaks of `H.toSpline`.

## Relations

The module uses the end derivatives proved in
`NavierStokes.Unforced.CertCell.ShapeJetUnit`; the statement is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. `jetSplineJoined` is used by
`NavierStokes.Unforced.CertCell.ShapeJetValid` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and with the lemmas by modules of the
folder `CellReduction`, among them `NavierStokes.Unforced.CellReduction.PotCell`,
`NavierStokes.Unforced.CellReduction.PotFluxPolar` and
`NavierStokes.Unforced.CellReduction.PotScalarOff`.

The module uses the shared lemma `PDE.Analysis.getD_lt_getD_of_pairwise_lt` of
`PDE.Analysis.Scalar.Discrete`.

## What stays open

Nothing: the statement holds for all jet splines on the two reference intervals.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline TensorMesh cellCount atFirst atSecond tDeriv xDeriv)
open Polynomial

namespace Internal

theorem pderiv_zero_embedFirst (P : ℂ[X]) :
    MvPolynomial.pderiv 0 (embedFirst P) = embedFirst (derivative P) := by
  unfold embedFirst
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]

theorem pderiv_zero_embedSecond (Q : ℂ[X]) : MvPolynomial.pderiv 0 (embedSecond Q) = 0 := by
  unfold embedSecond
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_of_ne (by decide), smul_zero]

theorem pderiv_one_embedSecond (Q : ℂ[X]) :
    MvPolynomial.pderiv 1 (embedSecond Q) = embedSecond (derivative Q) := by
  unfold embedSecond
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]

theorem pderiv_one_embedFirst (P : ℂ[X]) : MvPolynomial.pderiv 1 (embedFirst P) = 0 := by
  unfold embedFirst
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_of_ne (by decide), smul_zero]

theorem tDeriv_sum (o : ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    tDeriv o (∑ x ∈ s, f x) = ∑ x ∈ s, tDeriv o (f x) :=
  iterate_pderiv_sum 0 o s f

theorem xDeriv_sum (o : ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    xDeriv o (∑ x ∈ s, f x) = ∑ x ∈ s, xDeriv o (f x) :=
  iterate_pderiv_sum 1 o s f

theorem tDeriv_term (o : ℕ) (c : ℂ) (P Q : ℂ[X]) :
    tDeriv o (MvPolynomial.C c * embedFirst P * embedSecond Q) =
      MvPolynomial.C c * embedFirst (derivative^[o] P) * embedSecond Q := by
  induction o with
  | zero => rfl
  | succ o ih =>
    unfold tDeriv at ih ⊢
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Derivation.leibniz,
      Derivation.leibniz, MvPolynomial.pderiv_C, pderiv_zero_embedFirst, pderiv_zero_embedSecond]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    ring

theorem xDeriv_term (o : ℕ) (c : ℂ) (P Q : ℂ[X]) :
    xDeriv o (MvPolynomial.C c * embedFirst P * embedSecond Q) =
      MvPolynomial.C c * embedFirst P * embedSecond (derivative^[o] Q) := by
  induction o with
  | zero => rfl
  | succ o ih =>
    unfold xDeriv at ih ⊢
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Derivation.leibniz,
      Derivation.leibniz, MvPolynomial.pderiv_C, pderiv_one_embedFirst, pderiv_one_embedSecond]
    simp only [smul_eq_mul, mul_zero, add_zero]

theorem atFirst_term (z c : ℂ) (P Q : ℂ[X]) :
    atFirst z (MvPolynomial.C c * embedFirst P * embedSecond Q) =
      MvPolynomial.C c * MvPolynomial.C (P.eval z) * embedSecond Q := by
  unfold atFirst embedFirst embedSecond
  rw [map_mul, map_mul, MvPolynomial.bind₁_C_right, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
  simp only [ite_true, show ((1 : Fin 2) = 0) = False by decide, ite_false]
  rw [← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

theorem atSecond_term (z c : ℂ) (P Q : ℂ[X]) :
    atSecond z (MvPolynomial.C c * embedFirst P * embedSecond Q) =
      MvPolynomial.C c * embedFirst P * MvPolynomial.C (Q.eval z) := by
  unfold atSecond embedFirst embedSecond
  rw [map_mul, map_mul, MvPolynomial.bind₁_C_right, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
  simp only [ite_true, show ((0 : Fin 2) = 1) = False by decide, ite_false]
  rw [← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- If six facts on end derivatives hold, the two polynomials of a degree of freedom at an interior
break agree in the derivatives of order below the depth. That is,
`derivative^[o] (A.dofPoly (i - 1) d)` and `derivative^[o] (A.dofPoly i d)` have the same value at
`A.breaks.getD i 0`, for a jet axis `A` with increasing breaks, `1 ≤ i`, `i < cellCount A.breaks`
and `o < A.depth`. The six facts are the values at `a` and `b` of the derivatives of order below `n`
of `nodalLeft n p a b`, `nodalRight n p a b` and `bubblePoly n s a b`: `1` in the order `p` at the
own end of a node, and `0` otherwise. -/
theorem dofPoly_jets_agree (hLl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalLeft n p a b)).eval (a : ℂ) = if o = p then 1 else 0)
    (hLr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalLeft n p a b)).eval (b : ℂ) = 0)
    (hRr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalRight n p a b)).eval (b : ℂ) = if o = p then 1 else 0)
    (hRl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalRight n p a b)).eval (a : ℂ) = 0)
    (hBl : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (a : ℂ) = 0)
    (hBr : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (b : ℂ) = 0)
    (A : JetAxis) (hA : A.breaks.Pairwise (· < ·)) (i : ℕ) (hi1 : 1 ≤ i) (hi : i < cellCount A.breaks)
    (o : ℕ) (ho : o < A.depth) (d : JetDof) :
    (derivative^[o] (A.dofPoly (i - 1) d)).eval ((A.breaks.getD i 0 : ℝ) : ℂ) =
      (derivative^[o] (A.dofPoly i d)).eval ((A.breaks.getD i 0 : ℝ) : ℂ) := by
  have hlen : i + 1 < A.breaks.length := by unfold cellCount at hi; omega
  have hab : A.breaks.getD (i - 1) 0 ≠ A.breaks.getD i 0 :=
    (getD_lt_getD_of_pairwise_lt hA (by omega) (by omega)).ne
  have hbc : A.breaks.getD i 0 ≠ A.breaks.getD (i + 1) 0 :=
    (getD_lt_getD_of_pairwise_lt hA (by omega) hlen).ne
  have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  cases d with
  | node k p =>
    simp only [JetAxis.dofPoly, hsub]
    by_cases hp : p < A.depth
    · simp only [hp, ite_true]
      by_cases h1 : k = i - 1
      · have h2 : k ≠ i := by omega
        have h3 : k ≠ i + 1 := by omega
        simp only [h1, ite_true, show i - 1 ≠ i by omega, show i - 1 ≠ i + 1 by omega, ite_false,
          iterate_derivative_zero, eval_zero]
        rw [← hsub, hLr _ _ _ (hsub ▸ hab) ho]
      · by_cases h2 : k = i
        · subst h2
          simp only [h1, ite_false, ite_true]
          rw [hRr _ _ _ hab ho, hLl _ _ _ hbc ho]
        · by_cases h3 : k = i + 1
          · subst h3
            simp only [h1, h2, ite_false, ite_true, iterate_derivative_zero, eval_zero]
            rw [hRl _ _ _ hbc ho]
          · simp only [h1, h2, h3, ite_false, iterate_derivative_zero, eval_zero]
    · simp only [hp, ite_false]
  | bubble i' s =>
    simp only [JetAxis.dofPoly, hsub]
    split_ifs
    · rw [hBr _ _ _ _ _ ho, hBl _ _ _ _ _ ho]
    · rw [hBr _ _ _ _ _ ho, iterate_derivative_zero, eval_zero]
    · rw [hBl _ _ _ _ _ ho, iterate_derivative_zero, eval_zero]
    · rfl

theorem atFirst_sum (z : ℂ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    atFirst z (∑ x ∈ s, f x) = ∑ x ∈ s, atFirst z (f x) := by
  unfold atFirst
  exact map_sum _ _ _

theorem atSecond_sum (z : ℂ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    atSecond z (∑ x ∈ s, f x) = ∑ x ∈ s, atSecond z (f x) := by
  unfold atSecond
  exact map_sum _ _ _

/-- Each piece of the spline of a jet spline `H` is a sum of products of a polynomial in `t` and one
in `x`, over the degrees of freedom of the two axes. That is, `H.toSpline.piece i j = ∑ d ∈
H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs, MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) *
embedSecond (H.xAxis.dofPoly j e)`. -/
theorem toSpline_piece (H : JetSpline) (i j : ℕ) :
    H.toSpline.piece i j = ∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs,
      MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) * embedSecond (H.xAxis.dofPoly j e) :=
  rfl

theorem toSpline_tBreaks (H : JetSpline) : H.toSpline.mesh.tBreaks = H.tAxis.breaks := rfl

theorem toSpline_xBreaks (H : JetSpline) : H.toSpline.mesh.xBreaks = H.xAxis.breaks := rfl

/-- A jet spline is joined to the orders `depth - 1` of its axes, given six facts on end
derivatives. The facts give, at the two ends of a cell, the derivatives of order `o < n` of
`nodalLeft n p a b`, `nodalRight n p a b` and `bubblePoly n s a b`, and the axes of `H` are jet axes
on `[0, 1]` and `[-1, 1]`. The proof expands each piece with `toSpline_piece`, moves the derivative
and the evaluation in one variable to the factor in that variable (`tDeriv_term`, `atFirst_term` and
their analogues in `x`), and applies `dofPoly_jets_agree` at each interior break. -/
theorem jetSpline_isJoined_of_endJets (hLl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalLeft n p a b)).eval (a : ℂ) = if o = p then 1 else 0)
    (hLr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalLeft n p a b)).eval (b : ℂ) = 0)
    (hRr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalRight n p a b)).eval (b : ℂ) = if o = p then 1 else 0)
    (hRl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalRight n p a b)).eval (a : ℂ) = 0)
    (hBl : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (a : ℂ) = 0)
    (hBr : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (b : ℂ) = 0)
    (H : JetSpline) (ht : IsJetAxis H.tAxis 0 1) (hx : IsJetAxis H.xAxis (-1) 1) :
    IsJoinedSpline (H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline := by
  refine ⟨⟨ht.sorted, hx.sorted, ht.first, ht.last, hx.first, hx.last⟩, ?_, ?_⟩
  · intro i hi1 hi j hj o ho
    rw [toSpline_tBreaks] at hi ⊢
    have ho' : o < H.tAxis.depth := by have := ht.depth_pos; omega
    rw [toSpline_piece, toSpline_piece, tDeriv_sum, tDeriv_sum, atFirst_sum, atFirst_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tDeriv_sum, tDeriv_sum, atFirst_sum, atFirst_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [tDeriv_term, tDeriv_term, atFirst_term, atFirst_term,
      dofPoly_jets_agree hLl hLr hRr hRl hBl hBr H.tAxis ht.sorted i hi1 hi o ho' d]
  · intro j hj1 hj i hi o ho
    rw [toSpline_xBreaks] at hj ⊢
    have ho' : o < H.xAxis.depth := by have := hx.depth_pos; omega
    rw [toSpline_piece, toSpline_piece, xDeriv_sum, xDeriv_sum, atSecond_sum, atSecond_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [xDeriv_sum, xDeriv_sum, atSecond_sum, atSecond_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [xDeriv_term, xDeriv_term, atSecond_term, atSecond_term,
      dofPoly_jets_agree hLl hLr hRr hRl hBl hBr H.xAxis hx.sorted j hj1 hj o ho' e]

end Internal

/-- The six facts on the end derivatives of the basis polynomials give `JetSplineJoined`. That is,
every jet spline `H` whose axes are jet axes on `[0, 1]` and `[-1, 1]` satisfies `IsJoinedSpline
(H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline`. The proof is
`Internal.jetSpline_isJoined_of_endJets` applied to the six facts and to `H`. -/
theorem jetSplineJoined_of_endJets (hLl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalLeft n p a b)).eval (a : ℂ) = if o = p then 1 else 0)
    (hLr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalLeft n p a b)).eval (b : ℂ) = 0)
    (hRr : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n →
      (derivative^[o] (nodalRight n p a b)).eval (b : ℂ) = if o = p then 1 else 0)
    (hRl : ∀ (n p o : ℕ) {a b : ℝ}, a ≠ b → o < n → (derivative^[o] (nodalRight n p a b)).eval (a : ℂ) = 0)
    (hBl : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (a : ℂ) = 0)
    (hBr : ∀ (n s o : ℕ) (a b : ℝ), o < n → (derivative^[o] (bubblePoly n s a b)).eval (b : ℂ) = 0) : JetSplineJoined :=
  fun H ht hx => Internal.jetSpline_isJoined_of_endJets hLl hLr hRr hRl hBl hBr H ht hx

/-- A spline given by jets is joined to the order of its jets: `JetSplineJoined`. For every jet
spline `H` whose first axis is a jet axis on `[0, 1]` and whose second axis is one on `[-1, 1]`,
`IsJoinedSpline (H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline`. The proof is
`jetSplineJoined_of_endJets` applied to the six lemmas on the end derivatives of `nodalLeft`,
`nodalRight` and `bubblePoly`, such as `iterate_derivative_nodalLeft_eval_left`. -/
theorem jetSplineJoined : JetSplineJoined :=
  jetSplineJoined_of_endJets (fun n p o _ _ hab ho => iterate_derivative_nodalLeft_eval_left n p o hab ho)
    (fun n p o _ _ hab ho => iterate_derivative_nodalLeft_eval_right n p o hab ho)
    (fun n p o _ _ hab ho => iterate_derivative_nodalRight_eval_right n p o hab ho)
    (fun n p o _ _ hab ho => iterate_derivative_nodalRight_eval_left n p o hab ho)
    (fun n s o a b ho => iterate_derivative_bubblePoly_eval_left n s o a b ho)
    (fun n s o a b ho => iterate_derivative_bubblePoly_eval_right n s o a b ho)

end GivenShape

end CertCell

end Breakdown
