/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Order.MinMax
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Topology.Continuity

/-!
# A chart scalar that is continuous and flat at the origin is Lipschitz

A chart scalar is glued from polynomial pieces in the chart coordinates `(t, x)`, and the height
ratio `x = y₃/|y|` is not continuous at the origin, so it is not clear that the function is
Lipschitz on `ℝ³`. The main result is `Breakdown.CertCell.Instance.scalarSlopeBoundOfJoins`: for
valid chart parameters, if `IsJoinedScalar 0 S` and `IsFlatAtOrigin S` hold then `S.eval P` is
Lipschitz. `NavierStokes.Unforced.CertCell.CellLayerConclusion` uses it, and
`NavierStokes.Unforced.CertCell.InstanceRate` uses the slope bounds of `halfVal`.

## Motivation

The admissible weights `eps` and `mu` must be Lipschitz. In a cell system they are chart
scalars, glued from polynomial pieces in the chart coordinates `(t, x)`, and the height
ratio `x = y₃/|y|` is not continuous at the origin. Under which conditions is the function
Lipschitz on `ℝ³`? The module proves the proposition `ScalarSlopeBoundOfJoins`: continuity
across the grid lines and a constant value at `t = 0` suffice. It serves the instance part
of the cell layer (question `unforced`).

## The idea

Write the scalar as `(1 - t)^d h(t, x)`, where `h = halfVal` is the upper spline for
`x ≥ 0` and the lower spline at `-x` for `x < 0`. A function glued continuously from
polynomial pieces is Lipschitz on the unit square, so `h` is Lipschitz in `t` with a
constant `A`. In `x` its slope is at most `C t`: at `t = 0` all pieces are the same
constant, so the difference in `x` vanishes there and grows at most linearly in `t`. Now
`|t(y) - t(z)| ≤ |y - z|/L₀`, `|z| |x(y) - x(z)| ≤ 2 |y - z|` and `t(z) ≤ |z|/L₀`. So the
variation of `h` in `x` is at most `C t(z) |x(y) - x(z)| ≤ 2C |y - z|/L₀`, and the factor
`t` cancels the singularity of the height ratio. The Lipschitz constant is
`(d B + A + 2C)/L₀`, with `B` a bound of `|h|`.

## Main results

* **all** `Breakdown.CertCell.Instance.scalarSlopeBoundOfJoins`: the proposition
  `ScalarSlopeBoundOfJoins`. For valid chart parameters and a chart scalar `S` with
  `IsJoinedScalar 0 S` and `IsFlatAtOrigin S`, the function `S.eval P` is Lipschitz.
* **definition** `Breakdown.CertCell.Instance.Internal.Slope.halfVal`: the real part of the
  upper spline at `(t, x)` if `x ≥ 0`, of the lower spline at `(t, -x)` otherwise.
* **all** `Breakdown.CertCell.Instance.Internal.Slope.eval_eq`:
  `S.eval P y = (1 - t(y))^d · halfVal S (t(y)) (x(y))`.
* **all** `Breakdown.CertCell.Instance.Internal.Slope.half_t_bound`: if `IsJoinedScalar 0 S`,
  there is `A ≥ 0` with `|halfVal S t x - halfVal S t' x| ≤ A |t - t'|` on
  `[0, 1] × [-1, 1]`.
* **all** `Breakdown.CertCell.Instance.Internal.Slope.half_x_bound`: if moreover all pieces
  at `t = 0` are one constant, there is `C ≥ 0` with
  `|halfVal S t x - halfVal S t x'| ≤ C t |x - x'|`.
* **all** `Breakdown.CertCell.Instance.Internal.Slope.half_bound`: from these two bounds,
  there is `B ≥ 0` with `|halfVal S t x| ≤ B` on `[0, 1] × [-1, 1]`.
* **general lemma** `Breakdown.CertCell.Instance.Internal.Slope.height_slope`:
  `|z| |x(y) - x(z)| ≤ 2 |y - z|` for the height ratio `x`.
* **general lemma** `Breakdown.CertCell.Instance.Internal.Slope.chart_slopeBound`:
  `|t(y) - t(z)| ≤ |y - z|/L₀`.

The other 32 declarations are private: Lipschitz bounds for polynomials and for functions
glued from pieces, the index of a grid cell, and the bounds of a spline in `t` and in `x`.

## Relations

The proposition is defined in `NavierStokes.Unforced.CertCell.InstanceStatements`. The
theorem is used in `NavierStokes.Unforced.CertCell.CellLayerConclusion`, in the field
`slope_bound` of `Breakdown.CertCell.instanceParts_holds`. The auxiliary bounds are used in
`NavierStokes.Unforced.CertCell.InstanceRate`, and `height_slope` also in
`NavierStokes.Unforced.CellReduction.PotPressureDecay`.

## What stays open

Nothing: the proposition is proved for every chart scalar with the two conditions. The
conditions for the weights of a cell system are part of `IsWeightValues`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.GivenFields

namespace Internal.Slope

private theorem flat_slope (Q : MvPolynomial (Fin 2) ℂ) (v : ℂ) (hQ : atFirst 0 Q = MvPolynomial.C v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x x' : ℝ, 0 ≤ t → t ≤ 1 → |x| ≤ 1 → |x'| ≤ 1 →
      |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] Q).re - (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] Q).re| ≤
        K * t * |x - x'| := by
  obtain ⟨R, hR⟩ := CellCert.GivenFields.first_split Q
  rw [hQ] at hR
  obtain ⟨K, B, hK, _, h⟩ := exists_bound_lipschitz_mvPolynomial_eval R
  refine ⟨K, hK, fun t x x' ht0 ht1 hx hx' => ?_⟩
  have htt : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  have hd := (h _ _ (norm_pair_ofReal_apply_le_one htt hx) (norm_pair_ofReal_apply_le_one htt hx')).2
  rw [norm_pair_ofReal_sub_add_eq_abs, sub_self, abs_zero, zero_add] at hd
  have e : ∀ s : ℝ, MvPolynomial.eval ![(t : ℂ), (s : ℂ)] Q =
      v + (t : ℂ) * MvPolynomial.eval ![(t : ℂ), (s : ℂ)] R := by
    intro s
    conv_lhs => rw [hR]
    simp
  rw [e x, e x', ← Complex.sub_re]
  calc _ = |((t : ℂ) * (MvPolynomial.eval ![(t : ℂ), (x : ℂ)] R -
        MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] R)).re| := by
        congr 2
        ring
    _ ≤ ‖(t : ℂ) * (MvPolynomial.eval ![(t : ℂ), (x : ℂ)] R -
        MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] R)‖ := Complex.abs_re_le_norm _
    _ = t * ‖MvPolynomial.eval ![(t : ℂ), (x : ℂ)] R - MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] R‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    _ ≤ t * (K * |x - x'|) := mul_le_mul_of_nonneg_left hd ht0
    _ = K * t * |x - x'| := by ring

private theorem count_pos (l : List ℝ) (h0 : l.head? = some 0) (h1 : l.getLast? = some 1) :
    1 ≤ cellCount l := by
  have h2 := two_le_length_of_head_eq_zero_of_getLast_eq_one l h0 h1
  unfold cellCount
  omega

private theorem index_gap (l : List ℝ) (hs : l.Pairwise (· < ·)) (h0 : l.head? = some 0) :
    ∃ δ, 0 < δ ∧ ∀ u, cellIndex l u ≠ 0 → δ ≤ u := by
  obtain ⟨δ, hδ, hr⟩ := exists_pos_forall_mem_list_le _ (pos_of_mem_dropLast_drop hs h0)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  unfold cellIndex at hu
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hu)
  rw [List.mem_filter, decide_eq_true_eq] at hb
  exact (hr b hb.1).trans hb.2

private theorem t_slopeBound (S : Spline) (hS : SplineJoins 0 S) (K : ℝ)
    (hK : ∀ i < cellCount S.mesh.tBreaks, ∀ j < cellCount S.mesh.xBreaks, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
          (MvPolynomial.eval ![(t' : ℂ), (x : ℂ)] (S.piece i j)).re| ≤ K * |t - t'|) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |(S.evalHalf t x).re - (S.evalHalf t' x).re| ≤ K * |t - t'| := by
  intro x hx t ht t' ht'
  have hm := hS.mesh
  have hj := CellCert.GivenFields.index_lt_count S.mesh.xBreaks hm.x_first hm.x_last x
  have hc := count_pos S.mesh.tBreaks hm.t_first hm.t_last
  exact abs_sub_le_mul_of_piecewise_list 0 1 K ((S.mesh.tBreaks.drop 1).dropLast) (pairwise_lt_dropLast_drop_one _ hm.t_sorted)
    (fun k u => (MvPolynomial.eval ![(u : ℂ), (x : ℂ)] (S.piece k (cellIndex S.mesh.xBreaks x))).re)
    (fun k hk u hu v hv => hK k (by rw [CellCert.GivenFields.inner_length] at hk; omega) _ hj x hx u hu v hv)
    (fun k hk => by
      have hk2 := hk
      rw [CellCert.GivenFields.inner_length] at hk2
      have hJ := hS.t_joins (k + 1) (by omega) (by omega) _ hj 0 le_rfl
      simp only [Nat.add_sub_cancel, tDeriv, Function.iterate_zero, id] at hJ
      have := congrArg (fun Q => (MvPolynomial.eval
        ![((S.mesh.tBreaks.getD (k + 1) 0 : ℝ) : ℂ), (x : ℂ)] Q).re) hJ
      simp only [CellCert.GivenFields.eval_atFirst] at this
      simp only [getElem_dropLast_drop_eq_getD_succ _ k hk]
      simpa using this) t ht t' ht'

private theorem x_slopeBound (S : Spline) (hS : SplineJoins 0 S) (t M : ℝ)
    (hM : ∀ j < cellCount S.mesh.xBreaks, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece (cellIndex S.mesh.tBreaks t) j)).re -
        (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] (S.piece (cellIndex S.mesh.tBreaks t) j)).re| ≤ M * |x - x'|) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(S.evalHalf t x).re - (S.evalHalf t x').re| ≤ M * |x - x'| := by
  intro x hx x' hx'
  have hm := hS.mesh
  have hi := CellCert.GivenFields.index_lt_count S.mesh.tBreaks hm.t_first hm.t_last t
  have hc := count_pos S.mesh.xBreaks hm.x_first hm.x_last
  exact abs_sub_le_mul_of_piecewise_list 0 1 M ((S.mesh.xBreaks.drop 1).dropLast) (pairwise_lt_dropLast_drop_one _ hm.x_sorted)
    (fun k u => (MvPolynomial.eval ![(t : ℂ), (u : ℂ)] (S.piece (cellIndex S.mesh.tBreaks t) k)).re)
    (fun k hk u hu v hv => hM k (by rw [CellCert.GivenFields.inner_length] at hk; omega) u hu v hv)
    (fun k hk => by
      have hk2 := hk
      rw [CellCert.GivenFields.inner_length] at hk2
      have hJ := hS.x_joins (k + 1) (by omega) (by omega) _ hi 0 le_rfl
      simp only [Nat.add_sub_cancel, xDeriv, Function.iterate_zero, id] at hJ
      have := congrArg (fun Q => (MvPolynomial.eval
        ![(t : ℂ), ((S.mesh.xBreaks.getD (k + 1) 0 : ℝ) : ℂ)] Q).re) hJ
      simp only [CellCert.GivenFields.eval_second] at this
      simp only [getElem_dropLast_drop_eq_getD_succ _ k hk]
      simpa using this) x hx x' hx'

private theorem spline_t_bound (S : Spline) (hS : SplineJoins 0 S) : ∃ A, 0 ≤ A ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |(S.evalHalf t x).re - (S.evalHalf t' x).re| ≤ A * |t - t'| := by
  have hpiece : ∀ i j, ∃ K : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
        (MvPolynomial.eval ![(t' : ℂ), (x : ℂ)] (S.piece i j)).re| ≤ K * |t - t'| := by
    intro i j
    obtain ⟨K, _, h⟩ := exists_lipschitz_re_mvPolynomial_eval (S.piece i j)
    refine ⟨K, fun x hx t ht t' ht' => ?_⟩
    have := h t t' x x (abs_le_one_of_mem_Icc ht) (abs_le_one_of_mem_Icc ht') (abs_le_one_of_mem_Icc hx) (abs_le_one_of_mem_Icc hx)
    simpa using this
  obtain ⟨A, hA, hAll⟩ := exists_nonneg_forall_lt_of_mono (cellCount S.mesh.tBreaks)
    (fun i K => ∀ j < cellCount S.mesh.xBreaks, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
        (MvPolynomial.eval ![(t' : ℂ), (x : ℂ)] (S.piece i j)).re| ≤ K * |t - t'|)
    (fun i K K' h hKK j hj x hx t ht t' ht' =>
      (h j hj x hx t ht t' ht').trans (mul_le_mul_of_nonneg_right hKK (abs_nonneg _)))
    (fun i _ => by
      obtain ⟨K, _, hK⟩ := exists_nonneg_forall_lt_of_mono (cellCount S.mesh.xBreaks)
        (fun j K => ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
          |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
            (MvPolynomial.eval ![(t' : ℂ), (x : ℂ)] (S.piece i j)).re| ≤ K * |t - t'|)
        (fun j K K' h hKK x hx t ht t' ht' =>
          (h x hx t ht t' ht').trans (mul_le_mul_of_nonneg_right hKK (abs_nonneg _)))
        (fun j _ => hpiece i j)
      exact ⟨K, hK⟩)
  exact ⟨A, hA, t_slopeBound S hS A hAll⟩

private theorem spline_x_bound (S : Spline) (hS : SplineJoins 0 S) (v : ℂ)
    (hv : ∀ j < cellCount S.mesh.xBreaks, atFirst 0 (S.piece 0 j) = MvPolynomial.C v) : ∃ C, 0 ≤ C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(S.evalHalf t x).re - (S.evalHalf t x').re| ≤ C * t * |x - x'| := by
  obtain ⟨K1, hK1, h1⟩ := exists_nonneg_forall_lt_of_mono (cellCount S.mesh.xBreaks)
    (fun j K => ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece 0 j)).re -
        (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] (S.piece 0 j)).re| ≤ K * t * |x - x'|)
    (fun j K K' h hKK t ht x hx x' hx' => (h t ht x hx x' hx').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK ht.1) (abs_nonneg _)))
    (fun j hj => by
      obtain ⟨K, _, h⟩ := flat_slope _ v (hv j hj)
      exact ⟨K, fun t ht x hx x' hx' => h t x x' ht.1 ht.2 (abs_le_one_of_mem_Icc hx) (abs_le_one_of_mem_Icc hx')⟩)
  have hpiece : ∀ i j, ∃ K : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
        (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] (S.piece i j)).re| ≤ K * |x - x'| := by
    intro i j
    obtain ⟨K, _, h⟩ := exists_lipschitz_re_mvPolynomial_eval (S.piece i j)
    refine ⟨K, fun t ht x hx x' hx' => ?_⟩
    have := h t t x x' (abs_le_one_of_mem_Icc ht) (abs_le_one_of_mem_Icc ht) (abs_le_one_of_mem_Icc hx) (abs_le_one_of_mem_Icc hx')
    simpa using this
  obtain ⟨K2, hK2, h2⟩ := exists_nonneg_forall_lt_of_mono (cellCount S.mesh.tBreaks)
    (fun i K => ∀ j < cellCount S.mesh.xBreaks, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ x' ∈ Set.Icc (0 : ℝ) 1, |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
        (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] (S.piece i j)).re| ≤ K * |x - x'|)
    (fun i K K' h hKK j hj t ht x hx x' hx' =>
      (h j hj t ht x hx x' hx').trans (mul_le_mul_of_nonneg_right hKK (abs_nonneg _)))
    (fun i _ => by
      obtain ⟨K, _, hK⟩ := exists_nonneg_forall_lt_of_mono (cellCount S.mesh.xBreaks)
        (fun j K => ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
          |(MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece i j)).re -
            (MvPolynomial.eval ![(t : ℂ), (x' : ℂ)] (S.piece i j)).re| ≤ K * |x - x'|)
        (fun j K K' h hKK t ht x hx x' hx' =>
          (h t ht x hx x' hx').trans (mul_le_mul_of_nonneg_right hKK (abs_nonneg _)))
        (fun j _ => hpiece i j)
      exact ⟨K, hK⟩)
  obtain ⟨δ, hδ, hgap⟩ := index_gap S.mesh.tBreaks hS.mesh.t_sorted hS.mesh.t_first
  have hq : 0 ≤ K2 / δ := div_nonneg hK2 hδ.le
  refine ⟨K1 + K2 / δ, add_nonneg hK1 hq, fun t ht => ?_⟩
  apply x_slopeBound S hS t ((K1 + K2 / δ) * t)
  intro j hj x hx x' hx'
  by_cases hi : cellIndex S.mesh.tBreaks t = 0
  · rw [hi]
    exact (h1 j hj t ht x hx x' hx').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq) ht.1) (abs_nonneg _))
  · have hδt := hgap t hi
    have hle : K2 ≤ (K1 + K2 / δ) * t := by
      calc K2 = K2 / δ * δ := (div_mul_cancel₀ K2 hδ.ne').symm
        _ ≤ K2 / δ * t := mul_le_mul_of_nonneg_left hδt hq
        _ ≤ (K1 + K2 / δ) * t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1) (hδ.le.trans hδt)
    exact (h2 _ (CellCert.GivenFields.index_lt_count _ hS.mesh.t_first hS.mesh.t_last t) j hj t ht x hx x' hx').trans
      (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- For a chart scalar `S`, the real part of the upper spline of `S` at `(t, x)` if `x ≥ 0`, and of
the lower spline at `(t, -x)` otherwise. -/
def halfVal (S : ChartScalar) (t x : ℝ) : ℝ :=
  if 0 ≤ x then (S.upper.evalHalf t x).re else (S.lower.evalHalf t (-x)).re

/-- If `IsJoinedScalar 0 S`, there is `A ≥ 0` with `|halfVal S t x - halfVal S t' x| ≤ A |t - t'|`
on `[0, 1] × [-1, 1]`. -/
theorem half_t_bound (S : ChartScalar) (hS : IsJoinedScalar 0 S) : ∃ A, 0 ≤ A ∧
    ∀ x, |x| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |halfVal S t x - halfVal S t' x| ≤ A * |t - t'| := by
  obtain ⟨A1, hA1, h1⟩ := spline_t_bound S.upper hS.upper
  obtain ⟨A2, hA2, h2⟩ := spline_t_bound S.lower hS.lower
  refine ⟨A1 + A2, add_nonneg hA1 hA2, fun x hx t ht t' ht' => ?_⟩
  have hx' := abs_le.1 hx
  unfold halfVal
  split_ifs with h
  · exact (h1 x ⟨h, hx'.2⟩ t ht t' ht').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA2) (abs_nonneg _))
  · exact (h2 (-x) ⟨by linarith, by linarith⟩ t ht t' ht').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA1) (abs_nonneg _))

/-- If `IsJoinedScalar 0 S` holds and all pieces of `S` at `t = 0` are one constant, there is
`C ≥ 0` with `|halfVal S t x - halfVal S t x'| ≤ C t |x - x'|`. The bound holds for `t` in `[0, 1]`
and `x`, `x'` in `[-1, 1]`. -/
theorem half_x_bound (S : ChartScalar) (hS : IsJoinedScalar 0 S) (v : ℂ)
    (hvu : ∀ j < cellCount S.upper.mesh.xBreaks, atFirst 0 (S.upper.piece 0 j) = MvPolynomial.C v)
    (hvl : ∀ j < cellCount S.lower.mesh.xBreaks, atFirst 0 (S.lower.piece 0 j) = MvPolynomial.C v) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
      |halfVal S t x - halfVal S t x'| ≤ C * t * |x - x'| := by
  obtain ⟨C1, hC1, h1⟩ := spline_x_bound S.upper hS.upper v hvu
  obtain ⟨C2, hC2, h2⟩ := spline_x_bound S.lower hS.lower v hvl
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun t ht => ?_⟩
  have hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(S.upper.evalHalf t x).re - (S.upper.evalHalf t x').re| ≤ (C1 + C2) * t * |x - x'| :=
    fun x hx x' hx' => (h1 t ht x hx x' hx').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) ht.1) (abs_nonneg _))
  have hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      |(S.lower.evalHalf t x).re - (S.lower.evalHalf t x').re| ≤ (C1 + C2) * t * |x - x'| :=
    fun x hx x' hx' => (h2 t ht x hx x' hx').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) ht.1) (abs_nonneg _))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp : (S.upper.evalHalf t 0).re = (S.lower.evalHalf t 0).re := by rw [plane_eq S hS t]
  have cross : ∀ x x', 0 ≤ x → x ≤ 1 → x' < 0 → -1 ≤ x' →
      |(S.upper.evalHalf t x).re - (S.lower.evalHalf t (-x')).re| ≤ (C1 + C2) * t * |x - x'| := by
    intro x x' hx0 hx1 hx'0 hx'1
    have e1 := hu x ⟨hx0, hx1⟩ 0 h0
    have e2 := hl 0 h0 (-x') ⟨by linarith, by linarith⟩
    rw [← hp] at e2
    calc _ ≤ |(S.upper.evalHalf t x).re - (S.upper.evalHalf t 0).re| +
          |(S.upper.evalHalf t 0).re - (S.lower.evalHalf t (-x')).re| := abs_sub_le _ _ _
      _ ≤ (C1 + C2) * t * |x - 0| + (C1 + C2) * t * |0 - -x'| := add_le_add e1 e2
      _ = (C1 + C2) * t * |x - x'| := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 0), show (0 : ℝ) - -x' = x' by ring, abs_of_neg hx'0,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - x')]
        ring
  intro x x' hx hx'
  have ha := abs_le.1 hx
  have hb := abs_le.1 hx'
  unfold halfVal
  split_ifs with g1 g2 g2
  · exact hu x ⟨g1, ha.2⟩ x' ⟨g2, hb.2⟩
  · exact cross x x' g1 ha.2 (not_le.1 g2) hb.1
  · rw [abs_sub_comm, abs_sub_comm x]
    exact cross x' x g2 hb.2 (not_le.1 g1) ha.1
  · have := hl (-x) ⟨by linarith [not_le.1 g1], by linarith⟩ (-x') ⟨by linarith [not_le.1 g2], by linarith⟩
    rwa [show -x - -x' = -(x - x') by ring, abs_neg] at this

/-- If `halfVal S` is Lipschitz in `t` and has slope at most `C t` in `x`, there is `B ≥ 0` with
`|halfVal S t x| ≤ B` on `[0, 1] × [-1, 1]`. The hypotheses are
`|halfVal S t x - halfVal S t' x| ≤ A |t - t'|` with `A ≥ 0` and
`|halfVal S t x - halfVal S t x'| ≤ C t |x - x'|`, for `t`, `t'` in `[0, 1]` and `x`, `x'` in
`[-1, 1]`. -/
theorem half_bound (S : ChartScalar) (A C : ℝ)
    (hA : ∀ x, |x| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |halfVal S t x - halfVal S t' x| ≤ A * |t - t'|)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
      |halfVal S t x - halfVal S t x'| ≤ C * t * |x - x'|) (hA0 : 0 ≤ A) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |x| ≤ 1 → |halfVal S t x| ≤ B := by
  refine ⟨A + |halfVal S 0 0|, by positivity, fun t ht x hx => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 := hA x hx t ht 0 h0
  have e2 := hC 0 h0 x 0 hx (by simp)
  rw [mul_zero, zero_mul] at e2
  rw [sub_zero, abs_of_nonneg ht.1] at e1
  calc |halfVal S t x| = |(halfVal S t x - halfVal S 0 x) + (halfVal S 0 x - halfVal S 0 0) + halfVal S 0 0| := by
        congr 1
        ring
    _ ≤ |(halfVal S t x - halfVal S 0 x) + (halfVal S 0 x - halfVal S 0 0)| + |halfVal S 0 0| := abs_add_le _ _
    _ ≤ |halfVal S t x - halfVal S 0 x| + |halfVal S 0 x - halfVal S 0 0| + |halfVal S 0 0| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ A * t + 0 + |halfVal S 0 0| := by gcongr
    _ ≤ A + |halfVal S 0 0| := by nlinarith [ht.2]

private theorem sign_iff (y : Space) : 0 ≤ heightRatio y ↔ 0 ≤ y 2 := by
  unfold heightRatio
  rcases eq_or_lt_of_le (norm_nonneg y) with h | h
  · have hy : y = 0 := norm_eq_zero.1 h.symm
    subst hy
    simp
  · constructor
    · intro hh
      by_contra hneg
      have := div_neg_of_neg_of_pos (not_le.1 hneg) h
      linarith
    · intro hh
      exact div_nonneg hh h.le

/-- `|z| |x(y) - x(z)| ≤ 2 |y - z|` for the height ratio `x`. -/
theorem height_slope (y z : Space) : ‖z‖ * |heightRatio y - heightRatio z| ≤ 2 * ‖y - z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp only [norm_zero, zero_mul]
    positivity
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  by_cases hy : y = 0
  · subst hy
    have h0 : heightRatio (0 : Space) = 0 := by simp [heightRatio]
    rw [h0]
    unfold heightRatio
    calc ‖z‖ * |0 - z 2 / ‖z‖| = |z 2| := by
          rw [zero_sub, abs_neg, abs_div, abs_norm]
          field_simp
      _ ≤ ‖z‖ := coord_abs_le z 2
      _ ≤ 2 * ‖0 - z‖ := by
          rw [zero_sub, norm_neg]
          linarith
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : |y 2 - z 2| ≤ ‖y - z‖ := by
    have := coord_abs_le (y - z) 2
    simpa using this
  have h2 : |y 2 / ‖y‖| ≤ 1 := CellCert.GivenFields.height_abs_le y
  have h3 : |‖z‖ - ‖y‖| ≤ ‖y - z‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le z y
  have e : ‖z‖ * (y 2 / ‖y‖ - z 2 / ‖z‖) = (y 2 - z 2) + (y 2 / ‖y‖) * (‖z‖ - ‖y‖) := by
    field_simp
    ring
  unfold heightRatio
  calc ‖z‖ * |y 2 / ‖y‖ - z 2 / ‖z‖| = |‖z‖ * (y 2 / ‖y‖ - z 2 / ‖z‖)| := by
        rw [abs_mul, abs_of_pos hzn]
    _ = |(y 2 - z 2) + (y 2 / ‖y‖) * (‖z‖ - ‖y‖)| := by rw [e]
    _ ≤ |y 2 - z 2| + |y 2 / ‖y‖| * |‖z‖ - ‖y‖| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ ‖y - z‖ + 1 * ‖y - z‖ := add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
    _ = 2 * ‖y - z‖ := by ring

theorem chart_mem (P : ChartParams) (hP : IsChartParams P) (y : Space) :
    chartT P y ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < ‖y‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg y) hP.L0_pos
  unfold chartT
  exact ⟨div_nonneg (norm_nonneg _) hd.le, (div_le_one hd).2 (by linarith [hP.L0_pos])⟩

private theorem chart_le (P : ChartParams) (hP : IsChartParams P) (z : Space) :
    chartT P z ≤ ‖z‖ / P.L0 :=
  div_le_div_of_nonneg_left (norm_nonneg _) hP.L0_pos (le_add_of_nonneg_left (norm_nonneg _))

/-- For valid chart parameters `P`, the chart coordinate `t(y) = chartT P y` satisfies
`|t(y) - t(z)| ≤ |y - z|/L₀` for all `y`, `z`. Here `L₀` is the field `L0` of `P`. -/
theorem chart_slopeBound (P : ChartParams) (hP : IsChartParams P) (y z : Space) :
    |chartT P y - chartT P z| ≤ ‖y - z‖ / P.L0 := by
  have hL := hP.L0_pos
  have hy : 0 < ‖y‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg y) hL
  have hz : 0 < ‖z‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg z) hL
  have e : chartT P y - chartT P z = P.L0 * (‖y‖ - ‖z‖) / ((‖y‖ + P.L0) * (‖z‖ + P.L0)) := by
    unfold chartT
    rw [div_sub_div _ _ hy.ne' hz.ne']
    congr 1
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (mul_pos hy hz), div_le_div_iff₀ (mul_pos hy hz) hL]
  have h1 : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
  have h2 : P.L0 * P.L0 ≤ (‖y‖ + P.L0) * (‖z‖ + P.L0) := by
    nlinarith [norm_nonneg y, norm_nonneg z]
  calc P.L0 * |‖y‖ - ‖z‖| * P.L0 = |‖y‖ - ‖z‖| * (P.L0 * P.L0) := by ring
    _ ≤ ‖y - z‖ * (P.L0 * P.L0) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ‖y - z‖ * ((‖y‖ + P.L0) * (‖z‖ + P.L0)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- `S.eval P y = (1 - t(y))^d · halfVal S (t(y)) (x(y))` for a chart scalar `S`, with
`t = chartT P`, the height ratio `x = heightRatio` and the decay `d` of `S`. -/
theorem eval_eq (P : ChartParams) (S : ChartScalar) :
    S.eval P = fun y => (1 - chartT P y) ^ S.decay * halfVal S (chartT P y) (heightRatio y) := by
  funext y
  unfold ChartScalar.eval halfVal
  simp only [sign_iff]

end Internal.Slope

open Internal.Slope in
/-- For valid chart parameters `P` and a chart scalar `S` with `IsJoinedScalar 0 S` and
`IsFlatAtOrigin S`, the function `S.eval P` is Lipschitz on `ℝ³`. This is the proposition
`ScalarSlopeBoundOfJoins`. -/
theorem scalarSlopeBoundOfJoins : ScalarSlopeBoundOfJoins := by
  intro P S hP hS hF
  obtain ⟨v, hvu, hvl⟩ := hF
  obtain ⟨A, hA0, hA⟩ := half_t_bound S hS
  obtain ⟨C, hC0, hC⟩ := half_x_bound S hS v hvu hvl
  obtain ⟨B, hB0, hB⟩ := half_bound S A C hA hC hA0
  have hL := hP.L0_pos
  have hK0 : 0 ≤ ((S.decay * B + A) + 2 * C) / P.L0 := by positivity
  refine ⟨(((S.decay * B + A) + 2 * C) / P.L0).toNNReal, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [Real.coe_toNNReal _ hK0, Real.dist_eq, dist_eq_norm, eval_eq]
  have ha := chart_mem P hP y
  have hb := chart_mem P hP z
  have hu := CellCert.GivenFields.height_abs_le y
  have hw := CellCert.GivenFields.height_abs_le z
  have e1 : (1 - chartT P y) ^ S.decay * halfVal S (chartT P y) (heightRatio y) -
      (1 - chartT P z) ^ S.decay * halfVal S (chartT P z) (heightRatio z) =
      ((1 - chartT P y) ^ S.decay - (1 - chartT P z) ^ S.decay) * halfVal S (chartT P y) (heightRatio y) +
        (1 - chartT P z) ^ S.decay * (halfVal S (chartT P y) (heightRatio y) -
          halfVal S (chartT P z) (heightRatio z)) := by ring
  have s1 := abs_add_le (((1 - chartT P y) ^ S.decay - (1 - chartT P z) ^ S.decay) *
      halfVal S (chartT P y) (heightRatio y))
    ((1 - chartT P z) ^ S.decay * (halfVal S (chartT P y) (heightRatio y) -
      halfVal S (chartT P z) (heightRatio z)))
  rw [abs_mul, abs_mul] at s1
  have s2 := mul_le_mul (abs_one_sub_pow_sub_pow_le S.decay ha hb) (hB _ ha _ hu) (abs_nonneg _) (by positivity)
  have s3 : |(1 - chartT P z) ^ S.decay| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith [hb.2]) _)]
    exact pow_le_one₀ (by linarith [hb.2]) (by linarith [hb.1])
  have s4 : |halfVal S (chartT P y) (heightRatio y) - halfVal S (chartT P z) (heightRatio z)| ≤
      A * |chartT P y - chartT P z| + C * chartT P z * |heightRatio y - heightRatio z| :=
    (abs_sub_le _ (halfVal S (chartT P z) (heightRatio y)) _).trans
      (add_le_add (hA _ hu _ ha _ hb) (hC _ hb _ _ hu hw))
  have s5 := mul_le_mul s3 s4 (abs_nonneg _) zero_le_one
  have s6 := chart_slopeBound P hP y z
  have s7 : chartT P z * |heightRatio y - heightRatio z| ≤ 2 * ‖y - z‖ / P.L0 := by
    calc chartT P z * |heightRatio y - heightRatio z| ≤ ‖z‖ / P.L0 * |heightRatio y - heightRatio z| :=
          mul_le_mul_of_nonneg_right (chart_le P hP z) (abs_nonneg _)
      _ = (‖z‖ * |heightRatio y - heightRatio z|) / P.L0 := by ring
      _ ≤ (2 * ‖y - z‖) / P.L0 := div_le_div_of_nonneg_right (height_slope y z) hL.le
  have t1 : (S.decay * |chartT P y - chartT P z|) * B ≤ S.decay * B * (‖y - z‖ / P.L0) := by
    calc (S.decay * |chartT P y - chartT P z|) * B = (S.decay * B) * |chartT P y - chartT P z| := by ring
      _ ≤ (S.decay * B) * (‖y - z‖ / P.L0) := mul_le_mul_of_nonneg_left s6 (by positivity)
  have t2 : A * |chartT P y - chartT P z| ≤ A * (‖y - z‖ / P.L0) := mul_le_mul_of_nonneg_left s6 hA0
  have t3 : C * chartT P z * |heightRatio y - heightRatio z| ≤ C * (2 * ‖y - z‖ / P.L0) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left s7 hC0
  have eK : ((S.decay * B + A) + 2 * C) / P.L0 * ‖y - z‖ =
      S.decay * B * (‖y - z‖ / P.L0) + A * (‖y - z‖ / P.L0) + C * (2 * ‖y - z‖ / P.L0) := by ring
  rw [e1, eK]
  linarith

end Instance

end CertCell

end Breakdown
