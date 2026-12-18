/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Discrete

/-!
# Agreement of splines on their mesh, and its rules under reflection and conjugation

Two splines agree (`SplineAgrees`) when they have the same mesh and the same polynomial pieces on
its cells. `Breakdown.CertCell.GivenShape.splineAgreementRules` proves the nine rules of
`SplineAgreementRules` for all splines, among them: agreement is an equivalence relation,
conjugation and reflection respect it, and it transfers the join conditions and, on a full mesh, the
values. `Breakdown.CertCell.GivenShape.closureDataValid` and
`NavierStokes.Unforced.CertCell.ShapeJetValid` apply the rules, and
`NavierStokes.Unforced.CertCell.ShapeKeyConj` uses
`Breakdown.CertCell.GivenShape.Internal.evalHalf_of_agrees`.

## Motivation

Valid field data prescribe the amplitudes of the key `-κ` and of the flipped key as the
conjugate or the reflection of the amplitudes of `κ`. A spline stores a polynomial for every
pair of indices, also outside its mesh, so "the same spline" has to mean: the same mesh and
the same pieces on the cells of the mesh (`SplineAgrees`). This module proves the rules of
this relation that the shape lemmas use. It serves the shape step of the cell layer
(question `unforced`).

## The idea

Agreement is reflexive, symmetric and transitive. Conjugation conjugates the coefficients of
each piece. Reflection replaces `x` by `-x` in each piece, reverses the order of the cells in
`x`, and multiplies by a sign `±1`. Both operations keep the number of cells, so they respect
agreement. Two conjugations return each piece. Two reflections return each piece inside the
mesh, because the index `n - 1 - (n - 1 - j)` is `j` for `j < n` and the square of the sign is
one. The two operations commute. The join conditions involve only pieces inside the mesh, so
agreement transfers them. On a full mesh the cell index of every point is inside the mesh, so
two splines that agree take the same values.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.splineAgreementRules`: the proposition
  `SplineAgreementRules`, the nine rules above for all splines `S`, `T`, `U`, all join orders
  `a`, `b` and both parities of the reflection.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.evalHalf_of_agrees`: if `S` and `T`
  agree and the mesh of `S` is full, then `S.evalHalf t x = T.evalHalf t x` for all real `t`, `x`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.joined_of_agrees`: if `S` and `T` agree
  and `S` is joined to the orders `(a, b)`, so is `T`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.agrees_refl`,
  `Breakdown.CertCell.GivenShape.Internal.agrees_symm`,
  `Breakdown.CertCell.GivenShape.Internal.agrees_trans`: agreement is an equivalence relation.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.agrees_conj`,
  `Breakdown.CertCell.GivenShape.Internal.agrees_reflect`: conjugation and reflection respect
  agreement.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.agrees_conj_conj`,
  `Breakdown.CertCell.GivenShape.Internal.agrees_reflect_reflect`,
  `Breakdown.CertCell.GivenShape.Internal.agrees_reflect_conj`: the double conjugate and the
  double reflection agree with the spline, and the conjugate of the reflection agrees with the
  reflection of the conjugate.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.cellIndex_lt`: for a list of at least
  two breaks, the cell index of every real number is smaller than the number of cells.

And 8 further lemmas on the reflection and the conjugation of one polynomial, on the sign
`±1`, on the number of cells of a reflected list, and on the length of a list of breaks.

## Relations

`Breakdown.CertCell.GivenShape.SplineAgrees` and
`Breakdown.CertCell.GivenShape.reflectSpline` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and the proposition in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The rules are the field `agreement_rules` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. They are hypotheses in
`NavierStokes.Unforced.CertCell.ShapeClosureData` and
`NavierStokes.Unforced.CertCell.ShapeJetValid`, and
`NavierStokes.Unforced.CertCell.ShapeKeyConj` uses `evalHalf_of_agrees`.

## What stays open

Nothing: the rules are proved for all splines.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount cellIndex)

namespace Internal

theorem reflectPoly_C_mul (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    reflectPoly (MvPolynomial.C c * P) = MvPolynomial.C c * reflectPoly P := by
  unfold reflectPoly
  rw [map_mul, MvPolynomial.bind₁_C_right]

theorem reflectPoly_reflectPoly (P : MvPolynomial (Fin 2) ℂ) : reflectPoly (reflectPoly P) = P := by
  unfold reflectPoly
  rw [MvPolynomial.bind₁_bind₁]
  have h : (fun i : Fin 2 => MvPolynomial.bind₁
      (fun k : Fin 2 => if k = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else -MvPolynomial.X 1)
      (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else -MvPolynomial.X 1)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> simp [MvPolynomial.bind₁]
  rw [h, MvPolynomial.bind₁_X_left]
  rfl

theorem map_reflectPoly (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (reflectPoly P) = reflectPoly (MvPolynomial.map (starRingEnd ℂ) P) := by
  unfold reflectPoly
  rw [MvPolynomial.map_bind₁]
  have h : (fun i : Fin 2 => MvPolynomial.map (starRingEnd ℂ)
      (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else -MvPolynomial.X 1)) =
      fun k : Fin 2 => if k = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else -MvPolynomial.X 1 := by
    funext i
    split_ifs <;> simp
  rw [h]

theorem cellCount_reflect (l : List ℝ) : cellCount ((l.map Neg.neg).reverse) = cellCount l := by
  simp [cellCount]

theorem agrees_refl (S : Spline) : SplineAgrees S S := ⟨rfl, fun _ _ _ _ => rfl⟩

theorem agrees_symm {S T : Spline} (h : SplineAgrees S T) : SplineAgrees T S := by
  refine ⟨h.mesh_eq.symm, fun i hi j hj => ?_⟩
  rw [← h.mesh_eq] at hi hj
  exact (h.piece_eq i hi j hj).symm

theorem agrees_trans {S T U : Spline} (h1 : SplineAgrees S T) (h2 : SplineAgrees T U) :
    SplineAgrees S U := by
  refine ⟨h1.mesh_eq.trans h2.mesh_eq, fun i hi j hj => ?_⟩
  have hi' := hi
  have hj' := hj
  rw [h1.mesh_eq] at hi' hj'
  exact (h1.piece_eq i hi j hj).trans (h2.piece_eq i hi' j hj')

theorem agrees_conj {S T : Spline} (h : SplineAgrees S T) : SplineAgrees S.conj T.conj := by
  refine ⟨h.mesh_eq, fun i hi j hj => ?_⟩
  show MvPolynomial.map (starRingEnd ℂ) (S.piece i j) = MvPolynomial.map (starRingEnd ℂ) (T.piece i j)
  rw [h.piece_eq i hi j hj]

theorem agrees_reflect (odd : Bool) {S T : Spline} (h : SplineAgrees S T) :
    SplineAgrees (reflectSpline odd S) (reflectSpline odd T) := by
  refine ⟨?_, fun i hi j hj => ?_⟩
  · simp only [reflectSpline, h.mesh_eq]
  · have hj' : j < cellCount S.mesh.xBreaks := by
      have hc := cellCount_reflect S.mesh.xBreaks
      dsimp only [reflectSpline] at hj
      omega
    dsimp only [reflectSpline]
    rw [← h.mesh_eq, h.piece_eq i hi _ (by omega)]

theorem agrees_conj_conj (S : Spline) : SplineAgrees S.conj.conj S :=
  ⟨rfl, fun i _ j _ => mvPolynomial_map_conj_map_conj (S.piece i j)⟩

theorem agrees_reflect_reflect (odd : Bool) (S : Spline) :
    SplineAgrees (reflectSpline odd (reflectSpline odd S)) S := by
  refine ⟨?_, fun i hi j hj => ?_⟩
  · obtain ⟨⟨tb, xb⟩, p⟩ := S
    simp [reflectSpline]
  · have hc := cellCount_reflect S.mesh.xBreaks
    have hj' : j < cellCount S.mesh.xBreaks := by
      dsimp only [reflectSpline] at hj
      simp only [cellCount_reflect] at hj
      exact hj
    dsimp only [reflectSpline]
    rw [hc, reflectPoly_C_mul, ← mul_assoc, ← map_mul, ite_neg_one_one_mul_self, map_one, one_mul,
      reflectPoly_reflectPoly]
    congr 1
    omega

theorem agrees_reflect_conj (odd : Bool) (S : Spline) :
    SplineAgrees (reflectSpline odd S).conj (reflectSpline odd S.conj) := by
  refine ⟨rfl, fun i _ j _ => ?_⟩
  dsimp only [reflectSpline, CellCert.GivenFields.Spline.conj]
  rw [map_mul, MvPolynomial.map_C, map_reflectPoly, conj_ite_neg_one_one]

/-- If `S` and `T` agree and `S` is joined to the orders `(a, b)`, so is `T`. -/
theorem joined_of_agrees {a b : ℕ} {S T : Spline} (h : SplineAgrees S T) (hS : IsJoinedSpline a b S) :
    IsJoinedSpline a b T := by
  obtain ⟨hm, hp⟩ := h
  refine ⟨by rw [← hm]; exact hS.mesh, fun i hi hic j hj o ho => ?_, fun j hj hjc i hi o ho => ?_⟩
  · rw [← hm] at hic hj ⊢
    rw [← hp (i - 1) (by omega) j hj, ← hp i hic j hj]
    exact hS.t_joins i hi hic j hj o ho
  · rw [← hm] at hjc hi ⊢
    rw [← hp i hi (j - 1) (by omega), ← hp i hi j hjc]
    exact hS.x_joins j hj hjc i hi o ho

theorem cellIndex_lt {l : List ℝ} (h : 2 ≤ l.length) (u : ℝ) : cellIndex l u < cellCount l := by
  unfold cellIndex cellCount
  have hf := List.length_filter_le (fun b => decide (b ≤ u)) ((l.drop 1).dropLast)
  simp only [List.length_dropLast, List.length_drop] at hf
  omega

/-- If `S` and `T` agree and the mesh of `S` is full, then `S.evalHalf t x = T.evalHalf t x` for all
real `t`, `x`. -/
theorem evalHalf_of_agrees {S T : Spline} (h : SplineAgrees S T) (hm : IsFullMesh S.mesh) (t x : ℝ) :
    S.evalHalf t x = T.evalHalf t x := by
  have ht := cellIndex_lt (two_le_length_of_head_ne_getLast _ (by norm_num) hm.t_first hm.t_last) t
  have hx := cellIndex_lt (two_le_length_of_head_ne_getLast _ (by norm_num) hm.x_first hm.x_last) x
  unfold CellCert.GivenFields.Spline.evalHalf
  rw [← h.mesh_eq, h.piece_eq _ ht _ hx]

end Internal

open Internal in
/-- Agreement of splines is an equivalence relation, and conjugation and reflection respect it. This
is `SplineAgreementRules`, nine rules for all splines and both parities of the reflection: besides
these, the double conjugate and the double reflection agree with the spline, conjugation commutes
with reflection up to agreement, and agreement transfers `IsJoinedSpline a b` and, on a full mesh,
the values of `evalHalf`. The proof gives each rule by its lemma of the namespace `Internal`, from
`agrees_refl` to `evalHalf_of_agrees`. -/
theorem splineAgreementRules : SplineAgreementRules := by
  intro a b odd S T U
  exact ⟨agrees_refl S, agrees_symm, agrees_trans, fun h => ⟨agrees_conj h, agrees_reflect odd h⟩,
    agrees_conj_conj S, agrees_reflect_reflect odd S, agrees_reflect_conj odd S, joined_of_agrees,
    fun h hm => evalHalf_of_agrees h hm⟩

end GivenShape

end CertCell

end Breakdown
