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
public import PDE.Analysis.Calculus.Deriv

/-!
# The origin profile is twice continuously differentiable with a Lipschitz second derivative

A valid origin profile `g` (`IsOriginProfile`) is a polynomial `p` up to an edge `t = e ≤ 1` and a
constant after it, and it joins the constant at the edge with `p'(e) = p''(e) = 0` when `e < 1`.
`Breakdown.CertCell.GivenShape.originProfileSmooth` shows that such a `g` is twice continuously
differentiable on `t < 1` and that `g''` is Lipschitz on `[-R, R]` for every `R < 1`.
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` passes it to the regularity of the key fields of
type two away from the origin.

## Motivation

The stream function of a key with angular wavenumber zero contains the term `α g(t) x`, where
`α` is the axis coefficient and `g` is the origin profile: a polynomial up to an edge
`t = e` and a constant after it. The key field needs two derivatives of `g` and a Lipschitz
bound for the second. This module proves them from the join conditions of the profile. It
serves the shape step of the cell layer (question `unforced`).

## The idea

A valid origin profile (`IsOriginProfile`) has `0 < e ≤ 1`, and if `e < 1` the polynomial `p`
joins the constant at the edge: `p(e)` is the constant and `p'(e) = p''(e) = 0`. In that case
`g(t) = p(min t e)`. A function `φ(min t e)` has the derivative `φ'(min t e)` at every `t` as
soon as `φ'(e) = 0`: on the left it is `φ`, on the right it is constant, and at `e` the two
one-sided derivatives agree. Applied to `p` and to `p'` this gives `g' = p'(min t e)` and
`g'' = p''(min t e)`, a continuous function, so `g` is twice continuously differentiable on
the line. The function `p''(min t e)` is a polynomial composed with a map of Lipschitz
constant one, so it is Lipschitz on bounded intervals. If `e = 1`, then `g = p` on `t < 1`,
and both claims hold there for the polynomial.

## Main results

* **all** `Breakdown.CertCell.GivenShape.originProfileSmooth`: the proposition
  `OriginProfileSmooth`. For every origin profile `g` with `IsOriginProfile g`, the function
  `g.eval` is twice continuously differentiable on `t < 1`, and for every `R < 1` its second
  derivative is Lipschitz on `[-R, R]`.

The 14 private lemmas are the derivative of `φ(min t e)`, the three join values, the formulas
for `g`, `g'` and `g''`, and the case `e = 1`.

## Relations

`Breakdown.CertCell.GivenShape.OriginProfileSmooth` is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field `origin_profile`
of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. It is used for the key fields of type
two: in `NavierStokes.Unforced.CertCell.ShapeKeyDivergence`, as a hypothesis of
`Breakdown.CertCell.GivenShape.typeTwoKey_offOrigin_of` in
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOff`, and in
`NavierStokes.Unforced.CellReduction.InstFieldPotentialStream`.

## What stays open

Nothing: the statement is proved for every valid origin profile. The join conditions are the
clause `joins` of `IsOriginProfile`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

private theorem join_value (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    g.poly.eval g.edge = g.tail := by
  simpa using hg.joins h1 0 (by norm_num)

private theorem join_slope (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    g.poly.derivative.eval g.edge = 0 := by
  simpa using hg.joins h1 1 (by norm_num)

private theorem join_curvature (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    g.poly.derivative.derivative.eval g.edge = 0 := by
  simpa using hg.joins h1 2 (by norm_num)

private theorem eval_eq_clamp (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    g.eval = fun t => g.poly.eval (min t g.edge) := by
  funext t
  unfold OriginProfile.eval
  split_ifs with ht
  · rw [min_eq_left ht]
  · rw [min_eq_right (not_le.mp ht).le, join_value g hg h1]

private theorem eval_hasDerivAt (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) (t : ℝ) :
    HasDerivAt g.eval (g.poly.derivative.eval (min t g.edge)) t := by
  rw [eval_eq_clamp g hg h1]
  exact hasDerivAt_comp_min_of_deriv_eq_zero (fun s => g.poly.eval s) (fun s => g.poly.derivative.eval s) g.edge t
    (fun s => g.poly.hasDerivAt s) (join_slope g hg h1)

private theorem deriv_eq_clamp (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    deriv g.eval = fun t => g.poly.derivative.eval (min t g.edge) :=
  funext fun t => (eval_hasDerivAt g hg h1 t).deriv

private theorem deriv_hasDerivAt (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) (t : ℝ) :
    HasDerivAt (deriv g.eval) (g.poly.derivative.derivative.eval (min t g.edge)) t := by
  rw [deriv_eq_clamp g hg h1]
  exact hasDerivAt_comp_min_of_deriv_eq_zero (fun s => g.poly.derivative.eval s)
    (fun s => g.poly.derivative.derivative.eval s) g.edge t
    (fun s => g.poly.derivative.hasDerivAt s) (join_curvature g hg h1)

private theorem second_deriv_eq_clamp (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    deriv (deriv g.eval) = fun t => g.poly.derivative.derivative.eval (min t g.edge) :=
  funext fun t => (deriv_hasDerivAt g hg h1 t).deriv

private theorem eval_contDiff (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1) :
    ContDiff ℝ 2 g.eval := by
  have e : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  rw [e, contDiff_succ_iff_deriv]
  refine ⟨fun t => (eval_hasDerivAt g hg h1 t).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (deriv_hasDerivAt g hg h1 t).differentiableAt, ?_⟩
  rw [second_deriv_eq_clamp g hg h1]
  exact (Polynomial.continuous _).comp (continuous_id.min continuous_const)

private theorem second_deriv_slope (g : OriginProfile) (hg : IsOriginProfile g) (h1 : g.edge < 1)
    (R : ℝ) : ∃ L : NNReal, LipschitzOnWith L (deriv (deriv g.eval)) (Set.Icc (-R) R) := by
  obtain ⟨K, hK⟩ :=
    ((Polynomial.contDiff_aeval g.poly.derivative.derivative 1).contDiffOn
      (s := Set.Icc (-(|R| + 1)) (|R| + 1))).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
      isCompact_Icc
  have hmin : LipschitzWith 1 (fun t : ℝ => min t g.edge) := LipschitzWith.id.min_const _
  refine ⟨K * 1, ?_⟩
  rw [second_deriv_eq_clamp g hg h1]
  refine hK.comp hmin.lipschitzOnWith ?_
  intro t ht
  have e0 := hg.edge_pos
  have r0 := le_abs_self R
  have r1 := abs_nonneg R
  constructor
  · exact le_min (by linarith [ht.1]) (by linarith)
  · exact (min_le_left _ _).trans (by linarith [ht.2])

private theorem eval_eq_poly (g : OriginProfile) (he : g.edge = 1) (t : ℝ) (ht : t < 1) :
    g.eval t = g.poly.eval t := by
  unfold OriginProfile.eval
  rw [ite_eq_left (by rw [he]; exact ht.le)]

private theorem second_deriv_eq_poly (g : OriginProfile) (he : g.edge = 1) (t : ℝ) (ht : t < 1) :
    deriv (deriv g.eval) t = g.poly.derivative.derivative.eval t := by
  have hev : g.eval =ᶠ[nhds t] fun s => g.poly.eval s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact eval_eq_poly g he s hs
  have hd : deriv (fun s => g.poly.eval s) = fun s => g.poly.derivative.eval s :=
    funext fun s => (g.poly.hasDerivAt s).deriv
  rw [hev.deriv.deriv_eq, hd]
  exact (g.poly.derivative.hasDerivAt t).deriv

/-- A valid origin profile is `C²` on `t < 1`, and its second derivative is Lipschitz on `[-R, R]`
for `R < 1`. This is `OriginProfileSmooth`, for every `g` with `IsOriginProfile g`. The proof splits
on the edge `e`: if `e < 1`, then `g(t) = p(min t e)` and the join conditions `p'(e) = p''(e) = 0`
give `g' = p'(min t e)` and `g'' = p''(min t e)` (`eval_contDiff`, `second_deriv_slope`); if
`e = 1`, then `g = p` on `t < 1` and both claims hold for the polynomial `p`. -/
theorem originProfileSmooth : OriginProfileSmooth := by
  intro g hg
  rcases lt_or_eq_of_le hg.edge_le with h1 | h1
  · exact ⟨(eval_contDiff g hg h1).contDiffOn, fun R _ => second_deriv_slope g hg h1 R⟩
  · refine ⟨(Polynomial.contDiff_aeval g.poly 2).contDiffOn.congr
      (fun t ht => eval_eq_poly g h1 t ht), fun R hR => ?_⟩
    obtain ⟨K, hK⟩ :=
      ((Polynomial.contDiff_aeval g.poly.derivative.derivative 1).contDiffOn
        (s := Set.Icc (-R) R)).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    refine ⟨K, ?_⟩
    intro x hx y hy
    rw [second_deriv_eq_poly g h1 x (lt_of_le_of_lt hx.2 hR),
      second_deriv_eq_poly g h1 y (lt_of_le_of_lt hy.2 hR)]
    exact hK hx hy

end GivenShape

end CertCell

end Breakdown
