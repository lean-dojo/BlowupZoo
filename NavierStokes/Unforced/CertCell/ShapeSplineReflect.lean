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
public import PDE.Analysis.Scalar.Discrete

/-!
# The reflection of a joined spline is joined and takes the reflected values

The reflection `reflectSpline odd S` of a spline replaces `x` by `-x` in every piece, reverses the
cells in `x`, and multiplies by `-1` if `odd`. `Breakdown.CertCell.GivenShape.splineReflection`
shows that if `S` is joined to the orders `(a, b)`, then so is `reflectSpline odd S`, and its value
at `(t, x)` is `S.evalHalf t (-x)` times that sign. `Breakdown.CertCell.GivenShape.closureDataValid`
uses the theorem, and `NavierStokes.Unforced.CertCell.ShapeKeyFlip` uses its second half,
`Breakdown.CertCell.GivenShape.Internal.evalHalf_reflect`.

## Motivation

The amplitudes of the flipped key are reflections `x ↦ -x` of the amplitudes of `κ`, and the
stream and swirl amplitudes are odd in `x`. For the symmetry of the field one needs that the
reflected spline has the same regularity and the reflected values. This module proves both.
It serves the shape step of the cell layer (question `unforced`).

## The idea

`reflectSpline odd S` negates and reverses the breaks in `x`, takes on the cell `j` the piece
of the cell `n - 1 - j` with `x` replaced by `-x`, and multiplies by `-1` if `odd`. A
derivative in `x` of the reflected piece is the reflected derivative times a sign, so the join
conditions of `S` at a break `c` become those of the reflection at `-c`. For the values there
is one point to check. The cell of a point is chosen by counting the breaks `≤ x`, which takes
the right cell at a break; after the reflection this becomes the left cell. So at a break the
reflected spline evaluates the neighbouring piece of `S` at `-x`. The two pieces have the same
value there, because a joined spline is continuous across its breaks.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.splineReflection`: the proposition
  `SplineReflection`. If `S` is joined to the orders `(a, b)`, then so is `reflectSpline odd S`,
  and `(reflectSpline odd S).evalHalf t x = ± S.evalHalf t (-x)` for all real `t`, `x`, with
  the sign `-` if `odd` and `+` otherwise.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.evalHalf_reflect`,
  `Breakdown.CertCell.GivenShape.Internal.joined_reflect`: the two parts of the statement.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.eval_reflect`: the value at `(t, x)` of
  `s` times the reflected polynomial is `s` times the value of the polynomial at `(t, -x)`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.tDeriv_reflect`,
  `Breakdown.CertCell.GivenShape.Internal.xDeriv_reflect`: the iterated derivatives of a
  reflected polynomial; the derivative of order `o` in `x` gains the factor `(-1) ^ o`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.cellIndex_reflect`: the cell index of
  `x` in the reflected list is the number of interior breaks `b` with `-x ≤ b`.
* **general lemma** `PDE.Analysis.two_le_length_of_head_ne_getLast` (in `PDE.Analysis.Scalar.Discrete`),
  `Breakdown.CertCell.GivenShape.Internal.cellIndex_lt`: a list with two different end points has at
  least two elements, and then every cell index is smaller than the number of cells.

And 12 further lemmas on the reflection of one polynomial (substitution, partial derivatives,
restriction to a line) and on reflected and sorted lists of breaks.

## Relations

`Breakdown.CertCell.GivenShape.reflectSpline` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and the proposition in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field
`spline_reflection` of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. It is a hypothesis in
`NavierStokes.Unforced.CertCell.ShapeClosureData`, and
`NavierStokes.Unforced.CertCell.ShapeKeyFlip` uses `evalHalf_reflect`.

The module uses the shared lemmas `PDE.Analysis.length_filter_ge_add_length_filter_le` of
`PDE.Analysis.Scalar.Discrete`.

## What stays open

Nothing: the statement is proved for all joined splines.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount cellIndex atFirst atSecond tDeriv xDeriv)

namespace Internal

theorem reflectPoly_C_mul (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    reflectPoly (MvPolynomial.C s * P) = MvPolynomial.C s * reflectPoly P := by
  simp [reflectPoly]

theorem pderiv_zero_reflectPoly (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 0 (reflectPoly P) = reflectPoly (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [reflectPoly]
  | add p q hp hq =>
    simp only [reflectPoly] at hp hq ⊢
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    simp only [reflectPoly] at hp ⊢
    simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, map_add, hp]
    fin_cases i <;> simp [MvPolynomial.pderiv_X]

theorem pderiv_one_reflectPoly (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 1 (reflectPoly P) = -reflectPoly (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [reflectPoly]
  | add p q hp hq =>
    simp only [reflectPoly] at hp hq ⊢
    rw [map_add, map_add, hp, hq, map_add, map_add, neg_add]
  | mul_X p i hp =>
    simp only [reflectPoly] at hp ⊢
    simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, map_add, hp]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

theorem tDeriv_reflect (o : ℕ) (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    tDeriv o (MvPolynomial.C s * reflectPoly P) = MvPolynomial.C s * reflectPoly (tDeriv o P) := by
  induction o with
  | zero => simp [tDeriv]
  | succ n ih =>
    simp only [tDeriv, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, MvPolynomial.pderiv_C_mul, pderiv_zero_reflectPoly]

theorem xDeriv_reflect (o : ℕ) (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    xDeriv o (MvPolynomial.C s * reflectPoly P) = MvPolynomial.C (s * (-1) ^ o) * reflectPoly (xDeriv o P) := by
  induction o with
  | zero => simp [xDeriv]
  | succ n ih =>
    simp only [xDeriv, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, MvPolynomial.pderiv_C_mul, pderiv_one_reflectPoly]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

theorem atFirst_reflect (c s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    atFirst c (MvPolynomial.C s * reflectPoly P) = MvPolynomial.C s * reflectPoly (atFirst c P) := by
  simp only [atFirst, reflectPoly, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_bind₁]
  refine congrArg (fun g => MvPolynomial.C s * MvPolynomial.bind₁ g P) (funext fun k => ?_)
  fin_cases k <;> simp [MvPolynomial.bind₁]

theorem atSecond_reflect (c s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    atSecond (-c) (MvPolynomial.C s * reflectPoly P) = MvPolynomial.C s * reflectPoly (atSecond c P) := by
  simp only [atSecond, reflectPoly, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_bind₁]
  refine congrArg (fun g => MvPolynomial.C s * MvPolynomial.bind₁ g P) (funext fun k => ?_)
  fin_cases k <;> simp [MvPolynomial.bind₁]

/-- The value at `(t, x)` of `s` times the reflected polynomial is `s` times the value of the
polynomial at `(t, -x)`. -/
theorem eval_reflect (t x : ℝ) (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (MvPolynomial.C s * reflectPoly P) =
      s * MvPolynomial.eval ![(t : ℂ), ((-x : ℝ) : ℂ)] P := by
  rw [map_mul, MvPolynomial.eval_C, reflectPoly, mvPolynomial_eval_bind₁]
  refine congrArg (fun v => s * MvPolynomial.eval v P) (funext fun k => ?_)
  fin_cases k <;> simp

theorem eval_atSecond_self (t y : ℝ) (Q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![(t : ℂ), (y : ℂ)] (atSecond (y : ℂ) Q) = MvPolynomial.eval ![(t : ℂ), (y : ℂ)] Q := by
  rw [atSecond, mvPolynomial_eval_bind₁]
  refine congrArg (fun v => MvPolynomial.eval v Q) (funext fun k => ?_)
  fin_cases k <;> simp

theorem cellCount_reflect (l : List ℝ) : cellCount (l.map Neg.neg).reverse = cellCount l := by
  simp [cellCount]

/-- The cell index of `x` in the reflected list is the number of interior breaks `b` with `-x ≤ b`.
-/
theorem cellIndex_reflect (l : List ℝ) (x : ℝ) :
    cellIndex (l.map Neg.neg).reverse x = (((l.drop 1).dropLast).filter (fun b => decide (-x ≤ b))).length := by
  unfold cellIndex
  rw [dropLast_drop_one_reverse_map_neg, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_reverse,
    List.countP_map]
  congr 1
  funext b
  simp [neg_le]

theorem cellIndex_lt (l : List ℝ) (hl : 2 ≤ l.length) (u : ℝ) : cellIndex l u < cellCount l := by
  unfold cellIndex cellCount
  have := List.length_filter_le (fun b => decide (b ≤ u)) ((l.drop 1).dropLast)
  simp only [List.length_dropLast, List.length_drop] at this
  omega

theorem evalHalf_reflect (a b : ℕ) (odd : Bool) (S : Spline) (hS : IsJoinedSpline a b S) (t x : ℝ) :
    (reflectSpline odd S).evalHalf t x = (if odd then -1 else 1) * S.evalHalf t (-x) := by
  have hm := hS.mesh
  set l := S.mesh.xBreaks with hl
  set I := (l.drop 1).dropLast with hI
  have hlen : 2 ≤ l.length := two_le_length_of_head_ne_getLast l (by norm_num) hm.x_first hm.x_last
  have htlen : 2 ≤ S.mesh.tBreaks.length := two_le_length_of_head_ne_getLast _ (by norm_num) hm.t_first hm.t_last
  have hIlen : I.length = cellCount l - 1 := by
    simp only [hI, List.length_dropLast, List.length_drop, cellCount]
  have hIs : I.Pairwise (· < ·) := (hm.x_sorted.sublist (List.drop_sublist 1 l)).sublist (List.dropLast_sublist _)
  have hsplit := length_filter_ge_add_length_filter_le I hIs.nodup (-x)
  have hti := cellIndex_lt _ htlen t
  simp only [Spline.evalHalf, reflectSpline]
  rw [eval_reflect]
  congr 1
  rw [cellIndex_reflect]
  change MvPolynomial.eval _ (S.piece _ (cellCount l - 1 - (I.filter (fun b => decide (-x ≤ b))).length)) =
    MvPolynomial.eval _ (S.piece _ ((I.filter (fun b => decide (b ≤ -x))).length))
  by_cases hx : -x ∈ I
  · rw [ite_eq_left hx] at hsplit
    obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hx
    have hcount := length_filter_le_getElem I hIs p hp
    rw [hpx] at hcount
    rw [hcount]
    have e1 : cellCount l - 1 - (I.filter (fun b => decide (-x ≤ b))).length = p := by omega
    rw [e1]
    have hgd : l.getD (p + 1) 0 = -x := by
      rw [getD_succ_eq_getElem_dropLast_drop l p hp]
      exact hpx
    have hj := hS.x_joins (p + 1) (by omega) (by rw [← hl]; omega) _ hti 0 (Nat.zero_le _)
    simp only [xDeriv, Function.iterate_zero, id, Nat.add_sub_cancel] at hj
    rw [← hl, hgd] at hj
    have := congrArg (MvPolynomial.eval ![(t : ℂ), (((-x : ℝ)) : ℂ)]) hj
    rwa [eval_atSecond_self, eval_atSecond_self] at this
  · rw [ite_eq_right hx] at hsplit
    have e1 : cellCount l - 1 - (I.filter (fun b => decide (-x ≤ b))).length =
        (I.filter (fun b => decide (b ≤ -x))).length := by omega
    rw [e1]

theorem joined_reflect (a b : ℕ) (odd : Bool) (S : Spline) (hS : IsJoinedSpline a b S) :
    IsJoinedSpline a b (reflectSpline odd S) := by
  have hm := hS.mesh
  refine ⟨⟨hm.t_sorted, ?_, hm.t_first, hm.t_last, ?_, ?_⟩, ?_, ?_⟩
  · show ((S.mesh.xBreaks.map Neg.neg).reverse).Pairwise (· < ·)
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hm.x_sorted.imp fun h => neg_lt_neg h
  · show ((S.mesh.xBreaks.map Neg.neg).reverse).head? = some (-1)
    rw [List.head?_reverse, List.getLast?_map, hm.x_last]
    rfl
  · show ((S.mesh.xBreaks.map Neg.neg).reverse).getLast? = some 1
    rw [List.getLast?_reverse, List.head?_map, hm.x_first]
    simp
  · intro i hi1 hi2 j hj o ho
    simp only [reflectSpline, cellCount_reflect] at hi2 hj ⊢
    rw [tDeriv_reflect, tDeriv_reflect, atFirst_reflect, atFirst_reflect,
      hS.t_joins i hi1 hi2 _ (by omega) o ho]
  · intro j hj1 hj2 i hi o ho
    simp only [reflectSpline, cellCount_reflect] at hj2 hi ⊢
    have hlen : j < S.mesh.xBreaks.length := by unfold cellCount at hj2; omega
    rw [getD_reverse_map_neg _ _ hlen, Complex.ofReal_neg, xDeriv_reflect, xDeriv_reflect, atSecond_reflect,
      atSecond_reflect]
    have hj := hS.x_joins (cellCount S.mesh.xBreaks - j) (by omega) (by omega) i hi o ho
    have e0 : S.mesh.xBreaks.length - 1 - j = cellCount S.mesh.xBreaks - j := by unfold cellCount; omega
    have e1 : cellCount S.mesh.xBreaks - 1 - (j - 1) = cellCount S.mesh.xBreaks - j := by omega
    have e2 : cellCount S.mesh.xBreaks - 1 - j = cellCount S.mesh.xBreaks - j - 1 := by omega
    rw [e0, e1, e2, hj]

end Internal

/-- The proposition `SplineReflection`. If `S` is joined to the orders `(a, b)`, then so is
`reflectSpline odd S`, and `(reflectSpline odd S).evalHalf t x = ± S.evalHalf t (-x)` for all real
`t`, `x`, with the sign `-` if `odd` and `+` otherwise. -/
theorem splineReflection : SplineReflection := fun a b odd S hS =>
  ⟨Internal.joined_reflect a b odd S hS, Internal.evalHalf_reflect a b odd S hS⟩

end GivenShape

end CertCell

end Breakdown
