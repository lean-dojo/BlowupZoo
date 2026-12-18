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
public import PDE.Analysis.Calculus.Deriv

/-!
# The partial derivatives of a joined spline are the splines of the differentiated pieces

A joined spline can be differentiated piece by piece: the result is again a joined spline, with one
order of joining less in that variable. `Breakdown.CertCell.GivenShape.splineDerivatives_holds`
states it for `S` joined to the orders `(a, b)`: if `1 ≤ a`, then `tDerivSpline S` is joined to the
orders `(a - 1, b)` and its values are those of `∂ₜ S`, and likewise in `x`. The proof rests on
`Breakdown.CertCell.GivenShape.Internal.piecewise_hasDerivAt`, for pieces that match in value and
derivative at the breaks. Seven modules use the theorem, among them
`NavierStokes.Unforced.CertCell.ShapeKeyDivergence`.

## Motivation

The components of a key field contain derivatives of the amplitude splines in the chart
coordinates `t` and `x`. To work with them one needs that the derivative of a spline is again
a spline, with the pieces differentiated, and that it loses only one order of joining. This
module proves that. It serves the shape step of the cell layer (question `unforced`).

## The idea

A spline is evaluated at `(t, x)` by the polynomial of the cell that contains the point. Fix
`x`. As a function of `t` it is a piecewise polynomial on the line. If two neighbouring pieces
have the same value and the same first derivative at their common break, the piecewise
function is differentiable at the break, with the common derivative: the one-sided
derivatives agree, and near the break the cell index is constant on each side. This is the
general lemma `piecewise_hasDerivAt`. For a spline `S` joined to the order `a ≥ 1` in `t` it
gives that `∂ₜ S` is the spline whose pieces are the derivatives in `t` of the pieces of `S`.
The join conditions of the new spline are those of `S` of one order higher in `t`, and the
derivative in `t` of those in `x`, because `∂ₜ` commutes with `∂ₓ` and with the restriction to
a break in `x`. The same holds with the two variables exchanged.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.splineDerivatives_holds`: the proposition
  `SplineDerivatives`. Let `S` be joined to the orders `(a, b)`. If `1 ≤ a`, then
  `tDerivSpline S` is joined to the orders `(a - 1, b)` and its value at `(t, x)` is the
  derivative of `t' ↦ S.evalHalf t' x` at `t`. If `1 ≤ b`, the same holds for `xDerivSpline S`
  with the orders `(a, b - 1)` and the derivative in `x`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.piecewise_hasDerivAt`: for a strictly
  increasing list of breaks and functions `f i` with derivatives `f' i` whose values and
  derivatives match at the interior breaks, `s ↦ f (cellIndex l s) s` has the derivative
  `f' (cellIndex l u) u` at every `u`.
* **general lemma** `Breakdown.CellCert.GivenFields.cellIndex_right` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields`),
  `Breakdown.CellCert.GivenFields.cellIndex_left` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields`): the cell index is constant on a
  right neighbourhood of every point, and on a punctured left neighbourhood it is the number of
  interior breaks strictly below the point.
* **general lemma** `PDE.Analysis.two_le_length_of_head_ne_getLast` (in `PDE.Analysis.Scalar.Discrete`),
  `Breakdown.CertCell.GivenShape.Internal.cellIndex_lt_count`: a list with two different end points
  has at least two elements, and then every cell index is smaller than the number of cells.

And 8 further lemmas: the partial derivatives commute with each other, with the iterated
derivatives and with the substitution of a constant for the other variable; the substitution
does not change the value at a point with that coordinate; a count for sorted lists.

* **general lemma** `Breakdown.CertCell.GivenShape.spline_hasDerivAt_t`,
  `Breakdown.CertCell.GivenShape.spline_hasDerivAt_x`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

`Breakdown.CertCell.GivenShape.tDerivSpline` and `Breakdown.CertCell.GivenShape.xDerivSpline`
are defined in `NavierStokes.Unforced.CertCell.ShapeDefs`, and the proposition in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field
`spline_derivatives` of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. Seven further modules use it, among them
`NavierStokes.Unforced.CertCell.ShapeKeyDivergence`,
`NavierStokes.Unforced.CertCell.ShapeTypeOneDecay`,
`NavierStokes.Unforced.CertCell.ShapeTypeOneOff` and
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder`.

The module uses the shared lemmas `PDE.Analysis.hasDerivAt_eval_pderiv_zero` and
`PDE.Analysis.hasDerivAt_eval_pderiv_one` of `PDE.Analysis.Calculus.Deriv`.

## What stays open

Nothing: the statement is proved for all joined splines.
-/

open PDE.Analysis

@[expose] public section

open Filter Topology

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount cellIndex atFirst atSecond tDeriv xDeriv)

namespace Internal

theorem atSecond_pderiv_zero (c : ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
    atSecond c (MvPolynomial.pderiv 0 Q) = MvPolynomial.pderiv 0 (atSecond c Q) := by
  unfold atSecond
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hp, MvPolynomial.pderiv_X, MvPolynomial.bind₁_X_right]

theorem atFirst_pderiv_one (c : ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
    atFirst c (MvPolynomial.pderiv 1 Q) = MvPolynomial.pderiv 1 (atFirst c Q) := by
  unfold atFirst
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hp, MvPolynomial.pderiv_X, MvPolynomial.bind₁_X_right]

theorem eval_atFirst (c y : ℂ) (R : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![c, y] (atFirst c R) = MvPolynomial.eval ![c, y] R := by
  unfold atFirst
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hp, MvPolynomial.bind₁_X_right]

theorem eval_atSecond (c y : ℂ) (R : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![y, c] (atSecond c R) = MvPolynomial.eval ![y, c] R := by
  unfold atSecond
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hp, MvPolynomial.bind₁_X_right]

theorem cellIndex_lt_count (l : List ℝ) (hl : 2 ≤ l.length) (u : ℝ) : cellIndex l u < cellCount l := by
  have h : cellIndex l u ≤ ((l.drop 1).dropLast).length := List.length_filter_le _ _
  simp only [List.length_dropLast, List.length_drop] at h
  unfold cellCount
  omega

/-- For a strictly increasing list `l` of breaks, the piecewise function `s ↦ f (cellIndex l s) s`
has the derivative `f' (cellIndex l u) u` at every `u`. It assumes that each `f i` has the
derivative `f' i` everywhere and that the values and the derivatives of neighbouring pieces agree at
the interior breaks. -/
theorem piecewise_hasDerivAt (l : List ℝ) (hs : l.Pairwise (· < ·)) (f f' : ℕ → ℝ → ℂ)
    (hd : ∀ i s, HasDerivAt (f i) (f' i s) s)
    (h0 : ∀ i, 1 ≤ i → i < cellCount l → f (i - 1) (l.getD i 0) = f i (l.getD i 0))
    (h1 : ∀ i, 1 ≤ i → i < cellCount l → f' (i - 1) (l.getD i 0) = f' i (l.getD i 0)) (u : ℝ) :
    HasDerivAt (fun s => f (cellIndex l s) s) (f' (cellIndex l u) u) u := by
  have hR := CellCert.GivenFields.cellIndex_right l u
  have hL := CellCert.GivenFields.cellIndex_left l u
  by_cases hu : u ∈ (l.drop 1).dropLast
  · obtain ⟨p, hp, hpu⟩ := List.getElem_of_mem hu
    subst hpu
    have hIs : ((l.drop 1).dropLast).Pairwise (· < ·) :=
      List.Pairwise.sublist ((List.dropLast_sublist _).trans (List.drop_sublist 1 l)) hs
    obtain ⟨hlt, hle⟩ := length_filter_lt_and_le_getElem _ hIs p hp
    have hk : cellIndex l ((l.drop 1).dropLast)[p] = p + 1 := hle
    have hlen : ((l.drop 1).dropLast).length = l.length - 1 - 1 := by simp
    have hcount : p + 1 < cellCount l := by unfold cellCount; omega
    have hget : l.getD (p + 1) 0 = ((l.drop 1).dropLast)[p] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [List.getElem_dropLast]
    have hv0 := h0 (p + 1) (by omega) hcount
    have hv1 := h1 (p + 1) (by omega) hcount
    simp only [Nat.add_sub_cancel, hget] at hv0 hv1
    rw [hk]
    have hRd : HasDerivWithinAt (fun s => f (cellIndex l s) s) (f' (p + 1) ((l.drop 1).dropLast)[p])
        (Set.Ici ((l.drop 1).dropLast)[p]) ((l.drop 1).dropLast)[p] := by
      refine (hd (p + 1) _).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hR] with s hs
        rw [hs, hk]
      · simp only [hk]
    have hLd : HasDerivWithinAt (fun s => f (cellIndex l s) s) (f' (p + 1) ((l.drop 1).dropLast)[p])
        (Set.Iic ((l.drop 1).dropLast)[p]) ((l.drop 1).dropLast)[p] := by
      rw [← hv1]
      refine HasDerivWithinAt.Iic_of_Iio ?_
      refine (hd p _).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hL] with s hs
        rw [hs, hlt]
      · simp only [hk, hv0]
    have h := hLd.union hRd
    rw [Set.Iic_union_Ici] at h
    exact hasDerivWithinAt_univ.1 h
  · have heq : ((l.drop 1).dropLast.filter (fun b => decide (b < u))) =
        (l.drop 1).dropLast.filter (fun b => decide (b ≤ u)) := by
      refine List.filter_congr fun b hb => ?_
      have hne : b ≠ u := fun h => hu (h ▸ hb)
      simp [lt_iff_le_and_ne, hne]
    have hev : ∀ᶠ s in 𝓝 u, cellIndex l s = cellIndex l u := by
      rw [← nhdsLT_sup_nhdsGE]
      refine Filter.eventually_sup.2 ⟨?_, hR⟩
      filter_upwards [hL] with s hs
      rw [hs, heq]
      rfl
    refine (hd (cellIndex l u) u).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [hs]

end Internal

/-- The proposition `SplineDerivatives`, for a spline `S` that is joined to the orders `(a, b)`
(`IsJoinedSpline a b S`). If `1 ≤ a`, then `tDerivSpline S` is joined to the orders `(a - 1, b)` and
its value at `(t, x)` is the derivative of `t' ↦ S.evalHalf t' x` at `t`. If `1 ≤ b`, then
`xDerivSpline S` is joined to the orders `(a, b - 1)` and its value at `(t, x)` is the derivative of
`x' ↦ S.evalHalf t x'` at `x`. -/
theorem splineDerivatives_holds : SplineDerivatives := by
  intro a b S hS
  have htl := two_le_length_of_head_ne_getLast S.mesh.tBreaks (by norm_num) hS.mesh.t_first hS.mesh.t_last
  have hxl := two_le_length_of_head_ne_getLast S.mesh.xBreaks (by norm_num) hS.mesh.x_first hS.mesh.x_last
  refine ⟨fun ha => ⟨⟨hS.mesh, ?_, ?_⟩, ?_⟩, fun hb => ⟨⟨hS.mesh, ?_, ?_⟩, ?_⟩⟩
  · intro i hi1 hi2 j hj o ho
    have h := hS.t_joins i hi1 hi2 j hj (o + 1) (by omega)
    simpa only [tDerivSpline, tDeriv, Function.iterate_add_apply] using h
  · intro j hj1 hj2 i hi o ho
    have h := congrArg (MvPolynomial.pderiv 0) (hS.x_joins j hj1 hj2 i hi o ho)
    show atSecond _ (xDeriv o (tDeriv 1 _)) = atSecond _ (xDeriv o (tDeriv 1 _))
    simp only [tDeriv, Function.iterate_one]
    rw [CellCert.GivenFields.xDeriv_pderiv_zero, CellCert.GivenFields.xDeriv_pderiv_zero, Internal.atSecond_pderiv_zero,
      Internal.atSecond_pderiv_zero]
    exact h
  · intro t x
    have hj := Internal.cellIndex_lt_count _ hxl x
    exact (Internal.piecewise_hasDerivAt S.mesh.tBreaks hS.mesh.t_sorted
      (fun i s => MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (S.piece i (cellIndex S.mesh.xBreaks x)))
      (fun i s => MvPolynomial.eval ![(s : ℂ), (x : ℂ)]
        (MvPolynomial.pderiv 0 (S.piece i (cellIndex S.mesh.xBreaks x))))
      (fun i s => hasDerivAt_eval_pderiv_zero _ _ s)
      (fun i h1 h2 => by
        have h := congrArg (MvPolynomial.eval ![((S.mesh.tBreaks.getD i 0 : ℝ) : ℂ), (x : ℂ)])
          (hS.t_joins i h1 h2 _ hj 0 (Nat.zero_le _))
        simpa only [tDeriv, Function.iterate_zero, id, Internal.eval_atFirst] using h)
      (fun i h1 h2 => by
        have h := congrArg (MvPolynomial.eval ![((S.mesh.tBreaks.getD i 0 : ℝ) : ℂ), (x : ℂ)])
          (hS.t_joins i h1 h2 _ hj 1 ha)
        simpa only [tDeriv, Function.iterate_one, Internal.eval_atFirst] using h) t).deriv
  · intro i hi1 hi2 j hj o ho
    have h := congrArg (MvPolynomial.pderiv 1) (hS.t_joins i hi1 hi2 j hj o ho)
    show atFirst _ (tDeriv o (xDeriv 1 _)) = atFirst _ (tDeriv o (xDeriv 1 _))
    simp only [xDeriv, Function.iterate_one]
    rw [CellCert.GivenFields.tDeriv_pderiv_one, CellCert.GivenFields.tDeriv_pderiv_one, Internal.atFirst_pderiv_one,
      Internal.atFirst_pderiv_one]
    exact h
  · intro j hj1 hj2 i hi o ho
    have h := hS.x_joins j hj1 hj2 i hi (o + 1) (by omega)
    simpa only [xDerivSpline, xDeriv, Function.iterate_add_apply] using h
  · intro t x
    have hi := Internal.cellIndex_lt_count _ htl t
    exact (Internal.piecewise_hasDerivAt S.mesh.xBreaks hS.mesh.x_sorted
      (fun j s => MvPolynomial.eval ![(t : ℂ), (s : ℂ)] (S.piece (cellIndex S.mesh.tBreaks t) j))
      (fun j s => MvPolynomial.eval ![(t : ℂ), (s : ℂ)]
        (MvPolynomial.pderiv 1 (S.piece (cellIndex S.mesh.tBreaks t) j)))
      (fun j s => hasDerivAt_eval_pderiv_one _ _ s)
      (fun j h1 h2 => by
        have h := congrArg (MvPolynomial.eval ![(t : ℂ), ((S.mesh.xBreaks.getD j 0 : ℝ) : ℂ)])
          (hS.x_joins j h1 h2 _ hi 0 (Nat.zero_le _))
        simpa only [xDeriv, Function.iterate_zero, id, Internal.eval_atSecond] using h)
      (fun j h1 h2 => by
        have h := congrArg (MvPolynomial.eval ![(t : ℂ), ((S.mesh.xBreaks.getD j 0 : ℝ) : ℂ)])
          (hS.x_joins j h1 h2 _ hi 1 hb)
        simpa only [xDeriv, Function.iterate_one, Internal.eval_atSecond] using h) x).deriv

end GivenShape

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.GivenShape

section

open scoped ContDiff

/-- Assume `JoinedSplineSmooth` (every joined spline of orders `a`, `b` is `C^(min a b)`). If `S`
is a joined spline of orders `a ≥ 1` and `b ≥ 1`, then for all real `t`, `x` the function
`t' ↦ S.evalHalf t' x` has the derivative `(tDerivSpline S).evalHalf t x` at `t`. The spline is
differentiable on `ℝ × ℝ`, and its derivative in `t` is the spline of the derived pieces. -/
theorem spline_hasDerivAt_t (hsm : JoinedSplineSmooth) {a b : ℕ} {S : CellCert.GivenFields.Spline} (hS : IsJoinedSpline a b S)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t x : ℝ) :
    HasDerivAt (fun t' => S.evalHalf t' x) ((tDerivSpline S).evalHalf t x) t := by
  have h1 : DifferentiableAt ℝ (fun t' : ℝ => (t', x)) t := differentiableAt_id.prodMk (differentiableAt_const _)
  have hd : DifferentiableAt ℝ ((fun p : ℝ × ℝ => S.evalHalf p.1 p.2) ∘ (fun t' : ℝ => (t', x))) t :=
    (spline_differentiable hsm hS ha hb (t, x)).comp t h1
  have e : ((fun p : ℝ × ℝ => S.evalHalf p.1 p.2) ∘ (fun t' : ℝ => (t', x))) = fun t' => S.evalHalf t' x := rfl
  have h := hd.hasDerivAt
  rw [e] at h
  rwa [((splineDerivatives_holds a b S hS).1 ha).2 t x] at h

/-- Assume `JoinedSplineSmooth` (every joined spline of orders `a`, `b` is `C^(min a b)`). If `S`
is a joined spline of orders `a ≥ 1` and `b ≥ 1`, then for all real `t`, `x` the function
`x' ↦ S.evalHalf t x'` has the derivative `(xDerivSpline S).evalHalf t x` at `x`. The spline is
differentiable on `ℝ × ℝ`, and its derivative in `x` is the spline of the derived pieces. -/
theorem spline_hasDerivAt_x (hsm : JoinedSplineSmooth) {a b : ℕ} {S : CellCert.GivenFields.Spline} (hS : IsJoinedSpline a b S)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t x : ℝ) :
    HasDerivAt (fun x' => S.evalHalf t x') ((xDerivSpline S).evalHalf t x) x := by
  have h1 : DifferentiableAt ℝ (fun x' : ℝ => (t, x')) x := (differentiableAt_const _).prodMk differentiableAt_id
  have hd : DifferentiableAt ℝ ((fun p : ℝ × ℝ => S.evalHalf p.1 p.2) ∘ (fun x' : ℝ => (t, x'))) x :=
    (spline_differentiable hsm hS ha hb (t, x)).comp x h1
  have e : ((fun p : ℝ × ℝ => S.evalHalf p.1 p.2) ∘ (fun x' : ℝ => (t, x'))) = fun x' => S.evalHalf t x' := rfl
  have h := hd.hasDerivAt
  rw [e] at h
  rwa [((splineDerivatives_holds a b S hS).2 hb).2 t x] at h

end

end Breakdown.CertCell.GivenShape
