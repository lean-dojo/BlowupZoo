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
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Topology.Continuity

/-!
# The gradient of a joined spline is Lipschitz on bounded sets

The gradient of a joined spline need not be differentiable at the breaks, but it is Lipschitz on
bounded sets. If `JoinedSplineSmooth` holds,
`Breakdown.CertCell.GivenShape.joinedSplineGradSlopeBound_of_smooth` shows that for a spline `S`
joined to orders `a ≥ 1`, `b ≥ 1` the derivative of `(t, x) ↦ S.evalHalf t x` is Lipschitz on every
closed ball about the origin. The proof bounds the right derivatives of the two partial derivatives,
which are piecewise polynomials (`Breakdown.CertCell.GivenShape.Internal.pieceEval`).
`Breakdown.CertCell.GivenShape.joinedSplineGradSlopeBound_closed` applies it to
`Breakdown.CertCell.GivenShape.joinedSplineSmooth`.

## Motivation

The key fields are asked to be continuously differentiable with a gradient that is Lipschitz
on every ball; this replaces a bounded second derivative, which a spline does not have at its
breaks. The first step is the same property for the amplitude splines as functions of the
chart coordinates. This module proves it. It serves the shape step of the cell layer
(question `unforced`).

## The idea

Let `S` be joined to orders at least one in both variables. Then `S` is continuously
differentiable, and its two partial derivatives are given, cell by cell, by the partial
derivatives of the pieces (`pieceEval` of the differentiated pieces). Such a piecewise
polynomial is bounded on every box, since finitely many polynomials are involved. Along a
line parallel to an axis it has, at every point, a derivative from the right, given by the
piece of the cell: near a point the cell index does not change on the right. A continuous
function with a bounded right derivative is Lipschitz, by the mean value inequality for right
derivatives. Applied to the two partial derivatives of `S`, along both axes, this bounds the
difference of each partial derivative at two points of a box by a constant times the sum of
the coordinate differences. The norm of a linear map on `ℝ²` is at most the sum of the norms
of its values on the two basis vectors, so the gradient is Lipschitz on the box.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.joinedSplineGradSlopeBound_of_smooth`: assume
  `JoinedSplineSmooth`. Then `JoinedSplineGradSlopeBound` holds: for a spline joined to the
  orders `(a, b)` with `1 ≤ a` and `1 ≤ b`, and every `R`, the derivative of
  `(t, x) ↦ S.evalHalf t x` is Lipschitz on the closed ball of radius `R` about the origin.
* **definition** `Breakdown.CertCell.GivenShape.Internal.pieceEval`: the value at `(t, x)` of
  the polynomial `Q i j` of the cell that contains `(t, x)`, for any family of polynomials.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.pieceEval_right_first`,
  `Breakdown.CertCell.GivenShape.Internal.pieceEval_right_second`: `pieceEval` has a
  derivative from the right in each variable, equal to `pieceEval` of the partial derivatives.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.pieceEval_bounded`: `pieceEval` is
  bounded on every box `|t| ≤ R`, `|x| ≤ R`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.pieceEval_box`: a continuous `pieceEval`
  satisfies `‖value at z - value at w‖ ≤ M (|z.1 - w.1| + |z.2 - w.2|)` on every box.
* **general lemma** `PDE.Analysis.hasDerivAt_eval_ofReal_pderiv_zero` (in
  `PDE.Analysis.Calculus.Deriv`), `PDE.Analysis.hasDerivAt_eval_ofReal_pderiv_one` (in
  `PDE.Analysis.Calculus.Deriv`): the derivative of the value of a polynomial in two
  variables with respect to one real argument.

And 4 further lemmas: the cell index is constant on a right neighbourhood and is at most the
number of interior breaks, the map `(t, x) ↦ ![t, x]` into `ℂ²` is continuous, and the bound
for the norm of a linear map on `ℝ²`.

* **general lemma** `Breakdown.CertCell.GivenShape.evalHalf_bound`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The two propositions are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`. The
hypothesis is proved in `NavierStokes.Unforced.CertCell.ShapeSplineSmooth`, and
`Breakdown.CertCell.GivenShape.joinedSplineGradSlopeBound_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` combines the two. The bound is used for
the key fields of both types (`NavierStokes.Unforced.CertCell.ShapeTypeOneOrigin`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOff`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin`). The lemmas on `pieceEval` are used by
modules on potentials and on the pressure, among them
`NavierStokes.Unforced.CellReduction.InstPressureRegular`,
`NavierStokes.Unforced.CellReduction.PotCell` and
`NavierStokes.Unforced.CellReduction.PotPressureDecayProfile`.

The module uses the shared lemmas `PDE.Analysis.norm_sub_le_of_deriv_right_le` of
`PDE.Analysis.Calculus.Deriv`.

## What stays open

`JoinedSplineSmooth` is a hypothesis of the theorem; the library proves it. Nothing else is
assumed.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

open CellCert.GivenFields (Spline cellIndex)

/-- The value at `(t, x)` of the polynomial `Q i j` of the cell that contains `(t, x)`, for any
family `Q` of polynomials. The cell has the indices `i = cellIndex lt t` and `j = cellIndex lx x`,
for the lists of breaks `lt` and `lx`. -/
def pieceEval (lt lx : List ℝ) (Q : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) (t x : ℝ) : ℂ :=
  MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (Q (cellIndex lt t) (cellIndex lx x))

theorem pieceEval_right_first (lt lx : List ℝ) (Q : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) (x t : ℝ) :
    HasDerivWithinAt (fun s => pieceEval lt lx Q s x)
      (pieceEval lt lx (fun i j => MvPolynomial.pderiv 0 (Q i j)) t x) (Ici t) t := by
  have h := (hasDerivAt_eval_ofReal_pderiv_zero (Q (cellIndex lt t) (cellIndex lx x)) x t).hasDerivWithinAt
    (s := Ici t)
  refine h.congr_of_eventuallyEq ?_ rfl
  filter_upwards [CellCert.GivenFields.cellIndex_right lt t] with s hs
  simp only [pieceEval, hs]

theorem pieceEval_right_second (lt lx : List ℝ) (Q : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) (t x : ℝ) :
    HasDerivWithinAt (fun s => pieceEval lt lx Q t s)
      (pieceEval lt lx (fun i j => MvPolynomial.pderiv 1 (Q i j)) t x) (Ici x) x := by
  have h := (hasDerivAt_eval_ofReal_pderiv_one (Q (cellIndex lt t) (cellIndex lx x)) t x).hasDerivWithinAt
    (s := Ici x)
  refine h.congr_of_eventuallyEq ?_ rfl
  filter_upwards [CellCert.GivenFields.cellIndex_right lx x] with s hs
  simp only [pieceEval, hs]

/-- `pieceEval` is bounded on every box `|t| ≤ R`, `|x| ≤ R`. -/
theorem pieceEval_bounded (lt lx : List ℝ) (Q : ℕ → ℕ → MvPolynomial (Fin 2) ℂ) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ t x : ℝ, |t| ≤ R → |x| ≤ R → ‖pieceEval lt lx Q t x‖ ≤ M := by
  set K1 := ((lt.drop 1).dropLast).length
  set K2 := ((lx.drop 1).dropLast).length
  let g : ℝ × ℝ → ℝ := fun z => ∑ i ∈ Finset.range (K1 + 1), ∑ j ∈ Finset.range (K2 + 1),
    ‖MvPolynomial.eval ![((z.1 : ℝ) : ℂ), ((z.2 : ℝ) : ℂ)] (Q i j)‖
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((MvPolynomial.continuous_eval (Q i j)).comp continuous_vec_ofReal_fst_snd).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R)) : IsCompact
    (Icc (-R) R ×ˢ Icc (-R) R)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t x ht hx => ?_⟩
  have hmem : (t, x) ∈ Icc (-R) R ×ˢ Icc (-R) R := ⟨abs_le.mp ht, abs_le.mp hx⟩
  have hgC := hC _ hmem
  rw [Real.norm_of_nonneg (by positivity)] at hgC
  have hi : cellIndex lt t ∈ Finset.range (K1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (CellCert.GivenFields.cellIndex_le lt t))
  have hj : cellIndex lx x ∈ Finset.range (K2 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (CellCert.GivenFields.cellIndex_le lx x))
  have h1 : ‖pieceEval lt lx Q t x‖ ≤ g (t, x) := by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) hi)
    exact Finset.single_le_sum (f := fun j => ‖MvPolynomial.eval ![((t : ℝ) : ℂ), ((x : ℝ) : ℂ)]
      (Q (cellIndex lt t) j)‖) (fun j _ => norm_nonneg _) hj
  exact h1.trans (hgC.trans (le_max_left _ _))

/-- A continuous `pieceEval lt lx Q` is Lipschitz on every box `|t| ≤ R`, `|x| ≤ R`, for the sum of
the coordinate differences. That is, there is `M ≥ 0` with `‖pieceEval lt lx Q z.1 z.2 - pieceEval
lt lx Q w.1 w.2‖ ≤ M * (|z.1 - w.1| + |z.2 - w.2|)` for all `z`, `w` in the box. -/
theorem pieceEval_box (lt lx : List ℝ) (Q : ℕ → ℕ → MvPolynomial (Fin 2) ℂ)
    (hc : Continuous fun z : ℝ × ℝ => pieceEval lt lx Q z.1 z.2) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ z w : ℝ × ℝ, |z.1| ≤ R → |z.2| ≤ R → |w.1| ≤ R → |w.2| ≤ R →
      ‖pieceEval lt lx Q z.1 z.2 - pieceEval lt lx Q w.1 w.2‖ ≤ M * (|z.1 - w.1| + |z.2 - w.2|) := by
  obtain ⟨M1, hStrain, hb1⟩ := pieceEval_bounded lt lx (fun i j => MvPolynomial.pderiv 0 (Q i j)) R
  obtain ⟨M2, hM2, hb2⟩ := pieceEval_bounded lt lx (fun i j => MvPolynomial.pderiv 1 (Q i j)) R
  refine ⟨M1 + M2, by positivity, fun z w hz1 hz2 hw1 hw2 => ?_⟩
  have c1 : Continuous fun s => pieceEval lt lx Q s z.2 :=
    hc.comp (f := fun s : ℝ => (s, z.2)) (continuous_id.prodMk continuous_const)
  have c2 : Continuous fun s => pieceEval lt lx Q w.1 s :=
    hc.comp (f := fun s : ℝ => (w.1, s)) (continuous_const.prodMk continuous_id)
  have e1 : ‖pieceEval lt lx Q z.1 z.2 - pieceEval lt lx Q w.1 z.2‖ ≤ M1 * |z.1 - w.1| :=
    norm_sub_le_of_deriv_right_le c1 (fun s => pieceEval_right_first lt lx Q z.2 s)
      (fun s hs => hb1 s z.2 hs hz2) z.1 w.1 hz1 hw1
  have e2 : ‖pieceEval lt lx Q w.1 z.2 - pieceEval lt lx Q w.1 w.2‖ ≤ M2 * |z.2 - w.2| :=
    norm_sub_le_of_deriv_right_le c2 (fun s => pieceEval_right_second lt lx Q w.1 s)
      (fun s hs => hb2 w.1 s hw1 hs) z.2 w.2 hz2 hw2
  have p1 := mul_nonneg hStrain (abs_nonneg (z.2 - w.2))
  have p2 := mul_nonneg hM2 (abs_nonneg (z.1 - w.1))
  calc ‖pieceEval lt lx Q z.1 z.2 - pieceEval lt lx Q w.1 w.2‖
      ≤ ‖pieceEval lt lx Q z.1 z.2 - pieceEval lt lx Q w.1 z.2‖ +
        ‖pieceEval lt lx Q w.1 z.2 - pieceEval lt lx Q w.1 w.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M1 * |z.1 - w.1| + M2 * |z.2 - w.2| := add_le_add e1 e2
    _ ≤ (M1 + M2) * (|z.1 - w.1| + |z.2 - w.2|) := by linarith [add_mul M1 M2 (|z.1 - w.1| + |z.2 - w.2|), mul_add M1 |z.1 - w.1| |z.2 - w.2|, mul_add M2 |z.1 - w.1| |z.2 - w.2|]

end Internal

open Internal

/-- If `JoinedSplineSmooth` holds, the gradient of a joined spline is Lipschitz on bounded sets
(`JoinedSplineGradSlopeBound`). Precisely, for a spline `S` joined to the orders `(a, b)` with
`1 ≤ a` and `1 ≤ b`, and every `R`, the derivative of `(t, x) ↦ S.evalHalf t x` is Lipschitz on the
closed ball of radius `R` about the origin. `JoinedSplineSmooth` says that a spline joined to the
orders `(a, b)` is `min a b` times continuously differentiable. -/
theorem joinedSplineGradSlopeBound_of_smooth (hS : JoinedSplineSmooth) : JoinedSplineGradSlopeBound := by
  intro a b S hJ ha hb R
  set F : ℝ × ℝ → ℂ := fun z => S.evalHalf z.1 z.2 with hF
  have hC : ContDiff ℝ 1 F := (hS a b S hJ).of_le (le_min (by exact_mod_cast ha) (by exact_mod_cast hb))
  have hdiff : Differentiable ℝ F := hC.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ F) := hC.continuous_fderiv one_ne_zero
  have e1 : ∀ z : ℝ × ℝ, fderiv ℝ F z (1, 0) =
      pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 0 (S.piece i j)) z.1 z.2 := by
    intro z
    have h1 : HasDerivAt (fun s : ℝ => pieceEval S.mesh.tBreaks S.mesh.xBreaks S.piece s z.2)
        (fderiv ℝ F z (1, 0)) z.1 := by
      exact (hdiff z).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact (uniqueDiffWithinAt_Ici z.1).eq_deriv _ h1.hasDerivWithinAt
      (pieceEval_right_first S.mesh.tBreaks S.mesh.xBreaks S.piece z.2 z.1)
  have e2 : ∀ z : ℝ × ℝ, fderiv ℝ F z (0, 1) =
      pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 1 (S.piece i j)) z.1 z.2 := by
    intro z
    have h1 : HasDerivAt (fun s : ℝ => pieceEval S.mesh.tBreaks S.mesh.xBreaks S.piece z.1 s)
        (fderiv ℝ F z (0, 1)) z.2 := by
      exact (hdiff z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact (uniqueDiffWithinAt_Ici z.2).eq_deriv _ h1.hasDerivWithinAt
      (pieceEval_right_second S.mesh.tBreaks S.mesh.xBreaks S.piece z.1 z.2)
  have c1 := (hcont.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ))))).congr e1
  have c2 := (hcont.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).congr e2
  obtain ⟨M1, hStrain, hb1⟩ := pieceEval_box _ _ _ c1 R
  obtain ⟨M2, hM2, hb2⟩ := pieceEval_box _ _ _ c2 R
  refine ⟨Real.toNNReal (2 * (M1 + M2)), LipschitzOnWith.of_dist_le' fun z hz w hw => ?_⟩
  have box : ∀ u : ℝ × ℝ, u ∈ Metric.closedBall (0 : ℝ × ℝ) R → |u.1| ≤ R ∧ |u.2| ≤ R := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    exact ⟨(Real.norm_eq_abs u.1 ▸ norm_fst_le u).trans hu, (Real.norm_eq_abs u.2 ▸ norm_snd_le u).trans hu⟩
  obtain ⟨hz1, hz2⟩ := box z hz
  obtain ⟨hw1, hw2⟩ := box w hw
  have d1 : |z.1 - w.1| ≤ ‖z - w‖ := by
    rw [← Real.norm_eq_abs, ← Prod.fst_sub]; exact norm_fst_le _
  have d2 : |z.2 - w.2| ≤ ‖z - w‖ := by
    rw [← Real.norm_eq_abs, ← Prod.snd_sub]; exact norm_snd_le _
  have f1 := hb1 z w hz1 hz2 hw1 hw2
  have f2 := hb2 z w hz1 hz2 hw1 hw2
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖fderiv ℝ F z - fderiv ℝ F w‖
      ≤ ‖(fderiv ℝ F z - fderiv ℝ F w) (1, 0)‖ + ‖(fderiv ℝ F z - fderiv ℝ F w) (0, 1)‖ :=
        opNorm_real_prod_le_norm_apply_add _
    _ = ‖pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 0 (S.piece i j)) z.1 z.2 -
          pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 0 (S.piece i j)) w.1 w.2‖ +
        ‖pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 1 (S.piece i j)) z.1 z.2 -
          pieceEval S.mesh.tBreaks S.mesh.xBreaks (fun i j => MvPolynomial.pderiv 1 (S.piece i j)) w.1 w.2‖ := by
        rw [FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply, e1, e1, e2, e2]
    _ ≤ M1 * (|z.1 - w.1| + |z.2 - w.2|) + M2 * (|z.1 - w.1| + |z.2 - w.2|) := add_le_add f1 f2
    _ ≤ 2 * (M1 + M2) * ‖z - w‖ := by nlinarith

end GivenShape

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.GivenShape

open MeasureTheory Set Filter in
open scoped ContDiff in
/-- For every jet spline `H` there is a constant `M ≥ 0` such that `‖H.toSpline.evalHalf t x‖ ≤ M`
for all real `t` and `x` with `|t| ≤ 1` and `|x| ≤ 1`. -/
theorem evalHalf_bound (H : JetSpline) : ∃ M, 0 ≤ M ∧ ∀ t x : ℝ, |t| ≤ 1 → |x| ≤ 1 →
    ‖H.toSpline.evalHalf t x‖ ≤ M :=
  Internal.pieceEval_bounded H.tAxis.breaks H.xAxis.breaks H.toSpline.piece 1

end Breakdown.CertCell.GivenShape
