/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Calculus
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core
public import PDE.Analysis.Complex.NormSq

/-!
# Basic lemmas on the definitions of `FracCell/StatementDefs.lean`: namespace `Breakdown.CellCert.GivenFields`

The given fields of a cell system are defined from piecewise polynomial amplitudes in the chart
coordinates `chartT` and `heightRatio`, and small facts about this chart are proved once here. The
one used most is `Breakdown.CellCert.GivenFields.height_abs_le`: the height ratio
`heightRatio y = y 2 / ‖y‖` has absolute value at most one. Others concern the index of a piece:
`Breakdown.CellCert.GivenFields.index_lt_count` shows `cellIndex l u < cellCount l` for a list `l`
with first element `0` and last element `1`.
`NavierStokes.Unforced.FracCell.GivenAuxDualPartsRestOpen` uses the most of them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCell.StatementDefs`
(Definitions of the fractional cell system: data, cell calculus and the twelve conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespace `Breakdown.CellCert.GivenFields`.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are
`Breakdown.CellCert.GivenFields.cellIndex`, `Breakdown.CellCert.GivenFields.ChartParams`,
`Breakdown.CellCert.GivenFields.heightRatio`, `Breakdown.CellCert.GivenFields.atFirst`,
`Breakdown.CellCert.GivenFields.IsChartParams` and `Breakdown.CellCert.GivenFields.cellCount`.

## Main results

* **general lemma** `Breakdown.CellCert.GivenFields.height_abs_le`: the height ratio
  `heightRatio y = y 2 / ‖y‖` has absolute value at most one for every `y` in `ℝ³` (used in 17
  modules).
* **general lemma** `Breakdown.CellCert.GivenFields.ofComponents_apply`: the vector `ofComponents w`
  of `ℝ³` has the coordinates `w`: `ofComponents w i = w i` for each index `i` (used in 11 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.height2`: the height ratio
  `heightRatio y = y 2 / ‖y‖` is of class `C²` at every nonzero point `v` of `ℝ³`
  (`ContDiffAt ℝ 2 heightRatio v`) (used in 8 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.index_lt_count`: if the list `l` of reals has
  the first element `0` and the last element `1`, then `cellIndex l u < cellCount l` for every real
  `u`, where `cellCount l = l.length - 1` (used in 8 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.cellIndex_le_length`: the cell index
  `cellIndex l u` is at most the length of the list `l`, for every list `l` of reals and every real
  `u` (used in 7 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.cellIndex_off`: if `u` is not an element of
  `(l.drop 1).dropLast` (the list `l` without its first and last element), then the cell index is
  constant near `u`: `cellIndex l s = cellIndex l u` for all `s` in a neighbourhood of `u` (used in
  5 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.cellIndex_right`: for every list `l` of reals
  and every real `u`, the cell index is constant to the right of `u`:
  `cellIndex l s = cellIndex l u` for all `s ≥ u` close enough to `u` (used in 5 modules).
* **general lemma** `Breakdown.CellCert.GivenFields.cellIndex_top`: if every element of
  `(l.drop 1).dropLast` (the list `l` without its first and last element) is at most `u`, then
  `cellIndex l u = cellCount l - 1` (used in 5 modules).

There are 35 further lemmas of the same kind. Each has its own docstring.
* **definition** `Breakdown.CellCert.GivenFields.polarC`, `Breakdown.CellCert.GivenFields.radialC`,
  `Breakdown.CellCert.GivenFields.azimC`, in the last section of the file: definitions that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StatementDefs`,
`NavierStokes.Unforced.Space.Coord`, `NavierStokes.Unforced.Space.Calculus`,
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core` and `PDE.Analysis.Complex.NormSq`. 53 modules of the library use at least
one of its lemmas; those that use the most are
`NavierStokes.Unforced.FracCell.GivenAuxDualPartsRestOpen`,
`NavierStokes.Unforced.FracCell.GivenAuxPressureOpen` and
`NavierStokes.Unforced.FracCell.GivenProfilePowerField`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.GivenFields

/-- Evaluating `atSecond c Q` at `v : Fin 2 → ℂ` gives the value of `Q` at the point `(v 0, c)`:
`eval v (atSecond c Q) = eval ![v 0, c] Q` for every complex polynomial `Q` in two variables.
Evaluation is composed with the substitution of polynomials for the variables. -/
theorem eval_second (c : ℂ) (Q : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (atSecond c Q) = MvPolynomial.eval ![v 0, c] Q := by
  unfold atSecond
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) v _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext k
  fin_cases k <;> simp

/-- Evaluating `atFirst c Q` at `v : Fin 2 → ℂ` gives the value of `Q` at the point `(c, v 1)`:
`eval v (atFirst c Q) = eval ![c, v 1] Q` for every complex polynomial `Q` in two variables.
Evaluation is composed with the substitution of polynomials for the variables. -/
theorem eval_atFirst (c : ℂ) (Q : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (atFirst c Q) = MvPolynomial.eval ![c, v 1] Q := by
  unfold atFirst
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) v _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext k
  fin_cases k <;> simp

open Filter in
open scoped ContDiff Topology in
/-- The height ratio `heightRatio y = y 2 / ‖y‖` is of class `C²` at every nonzero point `v` of `ℝ³`
(`ContDiffAt ℝ 2 heightRatio v`). It is the quotient of a linear coordinate by the norm, which
is smooth and nonzero away from the origin. -/
theorem height2 {v : Space} (hv : v ≠ 0) : ContDiffAt ℝ 2 heightRatio v :=
  ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt (x := v)).div
    (contDiffAt_norm ℝ hv) (norm_ne_zero_iff.2 hv)

section

open Filter Topology

/-- For a complex polynomial `P` in two variables, the derivative of order `o` in the second
variable commutes with the partial derivative in the first:
`xDeriv o (pderiv 0 P) = pderiv 0 (xDeriv o P)`. The two partial derivatives commute, and this
is iterated `o` times. -/
theorem xDeriv_pderiv_zero (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    xDeriv o (MvPolynomial.pderiv 0 P) = MvPolynomial.pderiv 0 (xDeriv o P) := by
  have h : Function.Commute (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2)) (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2)) :=
    fun Q => MvPolynomial.pderiv_comm 0 1 Q
  exact ((h.iterate_right o) P).symm

/-- For a complex polynomial `P` in two variables, the derivative of order `o` in the first variable
commutes with the partial derivative in the second:
`tDeriv o (pderiv 1 P) = pderiv 1 (tDeriv o P)`. The two partial derivatives commute, and this
is iterated `o` times. -/
theorem tDeriv_pderiv_one (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    tDeriv o (MvPolynomial.pderiv 1 P) = MvPolynomial.pderiv 1 (tDeriv o P) := by
  have h : Function.Commute (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2)) (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2)) :=
    fun Q => (MvPolynomial.pderiv_comm 0 1 Q).symm
  exact ((h.iterate_right o) P).symm

end

section

open MeasureTheory

/-- For every real `c`, almost every `y` in `ℝ³` satisfies `heightRatio y ≠ c`, where
`heightRatio y = y 2 / ‖y‖`. Almost every `y` has `y 0 ≠ 0`, and then `heightRatio y = c` would
give `y 2 ^ 2 = c ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / (1 - c ^ 2)`, which fails almost everywhere. -/
theorem ae_heightRatio_ne (c : ℝ) : ∀ᵐ y : Space, heightRatio y ≠ c := by
  filter_upwards [ae_first_ne_zero, heightSq_ne_ae (fun s => c ^ 2 * s / (1 - c ^ 2)) (by fun_prop)]
    with y h0 h2
  intro h
  have hy : y ≠ 0 := fun e => h0 (by simp [e])
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq := coords_sq y
  have hz : y 2 = c * ‖y‖ := by
    unfold heightRatio at h
    rw [div_eq_iff hr.ne'] at h
    exact h
  have hq : 0 < y 0 ^ 2 := by positivity
  have hc : 1 - c ^ 2 ≠ 0 := by
    intro hc
    have : y 2 ^ 2 = ‖y‖ ^ 2 := by rw [hz, mul_pow, show c ^ 2 = 1 by linarith, one_mul]
    nlinarith
  apply h2
  rw [eq_div_iff hc]
  have e1 : y 2 ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by rw [hz]; ring
  have e2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by rw [← hsq]; ring
  linear_combination e1 + c ^ 2 * e2

/-- For every `y` in `ℝ³` with `y 0 ≠ 0`, the height ratio `heightRatio y = y 2 / ‖y‖` satisfies
`|heightRatio y| < 1`. Since `y 0 ^ 2 > 0`, the square of `y 2` is less than `‖y‖ ^ 2`. -/
theorem height_abs_lt {y : Space} (hy : y 0 ≠ 0) : |heightRatio y| < 1 := by
  have hy0 : y ≠ 0 := fun e => hy (by simp [e])
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hsq := coords_sq y
  have hq : 0 < y 0 ^ 2 := by positivity
  unfold heightRatio
  rw [abs_div, abs_norm, div_lt_one hr]
  have h2 : |y 2| ^ 2 < ‖y‖ ^ 2 := by rw [sq_abs]; nlinarith
  exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hr.le (by norm_num)).1 h2

/-- For each index `i`, the component `y ↦ polarVecQ y i` is a measurable function on `ℝ³`. The
three components are `heightRatio y * y 0 / ‖y‖`, `heightRatio y * y 1 / ‖y‖` and
`-(1 - heightRatio y ^ 2)`, and each is built from measurable functions. -/
theorem polarVecQ_measurable (i : Fin 3) : Measurable (fun y : Space => polarVecQ y i) := by
  fin_cases i
  · show Measurable (fun y : Space => heightRatio y * y 0 / ‖y‖)
    exact (heightRatio_measurable.mul (continuous_coord 0).measurable).div measurable_norm
  · show Measurable (fun y : Space => heightRatio y * y 1 / ‖y‖)
    exact (heightRatio_measurable.mul (continuous_coord 1).measurable).div measurable_norm
  · show Measurable (fun y : Space => -(1 - heightRatio y ^ 2))
    exact (measurable_const.sub (heightRatio_measurable.pow_const 2)).neg

end

section

open MeasureTheory
open scoped ContDiff

/-- For all natural numbers `e0`, `e1` and every real `t` with `0 ≤ t ≤ 1`, the complex number
`weightPoly e0 e1 t`, which is the real number `t ^ e0 * (1 - t) ^ e1` cast to `ℂ`, has norm at
most one. Both `t` and `1 - t` lie in `[0, 1]`. -/
theorem weight_norm_le (e0 e1 : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖weightPoly e0 e1 t‖ ≤ 1 := by
  unfold weightPoly
  have h2 : 0 ≤ 1 - t := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h2 _))]
  exact (mul_le_of_le_one_left (pow_nonneg h2 _) (pow_le_one₀ h0 h1)).trans (pow_le_one₀ h2 (by linarith))

/-- Every complex polynomial `p` in two variables is its restriction to `X 0 = 0` plus a multiple of
`X 0`: there is a polynomial `R` with `p = atFirst 0 p + X 0 * R`. By induction on the
polynomial: constants, sums, and products with a variable. -/
theorem first_split (p : MvPolynomial (Fin 2) ℂ) :
    ∃ R : MvPolynomial (Fin 2) ℂ, p = GivenFields.atFirst 0 p + MvPolynomial.X 0 * R := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [GivenFields.atFirst]⟩
  | add p q hp hq =>
    obtain ⟨R1, h1⟩ := hp
    obtain ⟨R2, h2⟩ := hq
    refine ⟨R1 + R2, ?_⟩
    have hm : GivenFields.atFirst 0 (p + q) = GivenFields.atFirst 0 p + GivenFields.atFirst 0 q := map_add _ _ _
    rw [hm]
    linear_combination h1 + h2
  | mul_X p i hp =>
    obtain ⟨R, h⟩ := hp
    fin_cases i
    · refine ⟨p, ?_⟩
      have hm : GivenFields.atFirst 0 (p * MvPolynomial.X 0) = 0 := by simp [GivenFields.atFirst, MvPolynomial.bind₁]
      show p * MvPolynomial.X 0 = GivenFields.atFirst 0 (p * MvPolynomial.X 0) + MvPolynomial.X 0 * p
      rw [hm]
      ring
    · refine ⟨R * MvPolynomial.X 1, ?_⟩
      have hm : GivenFields.atFirst 0 (p * MvPolynomial.X 1) = GivenFields.atFirst 0 p * MvPolynomial.X 1 := by simp [GivenFields.atFirst, MvPolynomial.bind₁]
      show p * MvPolynomial.X 1 = GivenFields.atFirst 0 (p * MvPolynomial.X 1) + MvPolynomial.X 0 * (R * MvPolynomial.X 1)
      rw [hm]
      linear_combination MvPolynomial.X 1 * h

/-- At every nonzero point `y` of `ℝ³` the height ratio `heightRatio` has a Fréchet derivative `L`
with `L w = w 2 / ‖y‖ - y 2 * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖ ^ 3` for every `w`. The
ratio is the product of the coordinate `y 2` and the inverse of the norm. -/
theorem g_X_deriv {y : Breakdown.Space} (hy : y ≠ 0) :
    ∃ L : Breakdown.Space →L[ℝ] ℝ, HasFDerivAt GivenFields.heightRatio L y ∧
      ∀ w, L w = w 2 / ‖y‖ - y 2 * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖ ^ 3 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h2 : HasFDerivAt (fun z : Breakdown.Space => z 2) (EuclideanSpace.proj (2 : Fin 3) : Breakdown.Space →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (2 : Fin 3) : Breakdown.Space →L[ℝ] ℝ).hasFDerivAt
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt y (norm_hasFDerivAt hy)
  have e : GivenFields.heightRatio = fun z : Breakdown.Space => z 2 * ‖z‖⁻¹ := funext fun z => by simp [GivenFields.heightRatio, div_eq_mul_inv]
  rw [e]
  refine ⟨_, h2.mul hi, fun w => ?_⟩
  simp [Fin.sum_univ_three, PiLp.inner_apply]
  field_simp
  ring

/-- For `x ≠ 0`, the components `0` and `2` of `reducedField P D n β t` are even in `x` and the
component `1` is odd: at `-x` they are the components `0` and `2` at `x` and minus the component
`1` at `x`. The spline amplitudes are even or odd in `x`, and a derivative in `x` reverses the
parity. -/
theorem reducedField_neg (P : ChartParams) (D : FieldData)
    (n : ℤ) (β t x : ℝ) (hx : x ≠ 0) :
    reducedField P D n β t (-x) 0 = reducedField P D n β t x 0 ∧
    reducedField P D n β t (-x) 1 = -reducedField P D n β t x 1 ∧
    reducedField P D n β t (-x) 2 = reducedField P D n β t x 2 := by
  unfold reducedField
  split_ifs with hn
  · have hΨ : ∀ t' x', x' ≠ 0 → (D.amp 0).streamAmp.eval true t' (-x') =
        -1 * (D.amp 0).streamAmp.eval true t' x' := fun t' x' h => by
      simpa using spline_eval_neg (D.amp 0).streamAmp true t' x' h
    have hG : ∀ t' x', x' ≠ 0 → (D.amp 0).swirlAmp.eval false t' (-x') =
        (D.amp 0).swirlAmp.eval false t' x' := fun t' x' h => by
      simpa using spline_eval_neg (D.amp 0).swirlAmp false t' x' h
    have h0 : GivenFields.heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * (D.amp 0).streamAmp.eval true t' x') t (-x) =
        GivenFields.heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * (D.amp 0).streamAmp.eval true t' x') t x := by
      rw [heightDeriv_parity (σ := -1) t (fun x' hx' => by rw [hΨ t x' hx', neg_sq]; ring) hx]
      ring
    have h1 : GivenFields.twistedScale P 0 β (fun t' x' => weightPoly 1 D.highOrder t' * (D.amp 0).streamAmp.eval true t' x') t (-x) =
        -1 * GivenFields.twistedScale P 0 β (fun t' x' => weightPoly 1 D.highOrder t' * (D.amp 0).streamAmp.eval true t' x') t x :=
      twistedScale_parity P 0 β (fun t' => by rw [hΨ t' x hx]; ring) t
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨by rw [h0], ?_, by rw [hG t x hx]⟩
    rw [h1, hΨ t x hx]
    ring
  · have hA : ∀ t' x', x' ≠ 0 → (D.amp n).radialAmp.eval false t' (-x') =
        (D.amp n).radialAmp.eval false t' x' := fun t' x' h => by
      simpa using spline_eval_neg (D.amp n).radialAmp false t' x' h
    have hB : ∀ t' x', x' ≠ 0 → (D.amp n).polarAmp.eval true t' (-x') =
        -1 * (D.amp n).polarAmp.eval true t' x' := fun t' x' h => by
      simpa using spline_eval_neg (D.amp n).polarAmp true t' x' h
    have h1 : GivenFields.twistedScale P n β (fun t' x' => weightPoly (D.lowOrder n) D.highOrder t' *
        ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).radialAmp.eval false t' x') t (-x) =
        1 * GivenFields.twistedScale P n β (fun t' x' => weightPoly (D.lowOrder n) D.highOrder t' *
        ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).radialAmp.eval false t' x') t x :=
      twistedScale_parity P n β (fun t' => by rw [hA t' x hx, neg_sq]; ring) t
    have h2 : GivenFields.heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * (weightPoly (D.lowOrder n) D.highOrder t' *
        ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).polarAmp.eval true t' x')) t (-x) =
        GivenFields.heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * (weightPoly (D.lowOrder n) D.highOrder t' *
        ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).polarAmp.eval true t' x')) t x := by
      rw [heightDeriv_parity (σ := -1) t (fun x' hx' => by rw [hB t x' hx', neg_sq]; ring) hx]
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨by rw [hA t x hx, neg_sq], by rw [hB t x hx, neg_sq]; ring, ?_⟩
    rw [h1, h2, hA t x hx, neg_sq, one_mul]

/-- Each component of the azimuthal vector `azimVecQ y = (-(y 1) / ‖y‖, y 0 / ‖y‖, 0)` has absolute
value at most one, for every `y` in `ℝ³`. A coordinate divided by the norm has absolute value at
most one. -/
theorem azim_le (y : Space) (i : Fin 3) : |GivenFields.azimVecQ y i| ≤ 1 := by
  fin_cases i
  · show |GivenFields.azimVecQ y 0| ≤ 1
    have e : GivenFields.azimVecQ y 0 = -(y 1 / ‖y‖) := by simp [GivenFields.azimVecQ, neg_div]
    rw [e, abs_neg]
    exact ratio_le y 1
  · show |GivenFields.azimVecQ y 1| ≤ 1
    have e : GivenFields.azimVecQ y 1 = y 0 / ‖y‖ := by simp [GivenFields.azimVecQ]
    rw [e]
    exact ratio_le y 0
  · simp [GivenFields.azimVecQ]

/-- For every `z` in `ℝ³`, the vector with the components `radialVec z i = z i / ‖z‖` is
`‖z‖⁻¹ • z`: `ofComponents (radialVec z) = ‖z‖⁻¹ • z`. -/
theorem g_rvec_eq (z : Space) : ofComponents (radialVec z) = ‖z‖⁻¹ • z := by
  ext i
  fin_cases i <;> simp [ofComponents, radialVec, div_eq_inv_mul]

/-- If `IsChartParams P` holds, the chart coordinate `chartT P y = ‖y‖ / (‖y‖ + P.L0)` is strictly
less than one for every `y` in `ℝ³`, since `0 < P.L0`. -/
theorem chartT_lt_one (P : ChartParams) (hP : IsChartParams P) (y : Space) : chartT P y < 1 :=
  (div_lt_one (by linarith [norm_nonneg y, hP.L0_pos])).2 (by linarith [hP.L0_pos])

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- The evaluation of a spline `S` with the parity flag `false` is even in its last argument:
`S.eval false t (-x) = S.eval false t x` for all real `t` and `x`. -/
theorem evalEven_neg (S : Spline) (t x : ℝ) : S.eval false t (-x) = S.eval false t x := by
  simp [Spline.eval, abs_neg]

/-- If the list `l` of reals has the first element `0` and the last element `1`, then
`cellIndex l u < cellCount l` for every real `u`, where `cellCount l = l.length - 1`. The list
has at least two elements, and the index is at most `l.length - 2`. -/
theorem index_lt_count (l : List ℝ) (hf : l.head? = some 0) (hl : l.getLast? = some 1) (u : ℝ) :
    cellIndex l u < cellCount l := by
  unfold cellIndex cellCount
  match l, hf, hl with
  | [a], hf, hl => simp at hf hl; linarith
  | a :: b :: rest, _, _ =>
    have := List.length_filter_le (fun c => decide (c ≤ u)) ((List.drop 1 (a :: b :: rest)).dropLast)
    simp only [List.drop_one, List.tail_cons, List.length_dropLast, List.length_cons] at this ⊢
    omega

/-- The vector `ofComponents w` of `ℝ³` has the coordinates `w`: `ofComponents w i = w i` for each
index `i`. -/
theorem ofComponents_apply (w : Fin 3 → ℝ) (i : Fin 3) : ofComponents w i = w i := by
  fin_cases i <;> simp [ofComponents]

/-- If `g t (-x) = -g t x` for all `t` and `x`, then the derivative of `g` in its second variable is
even in `x`: `heightDeriv g t (-x) = heightDeriv g t x` for all `t` and `x`. The function `g t`
equals `x' ↦ -g t (-x')`, whose derivative at `-x` is that of `g t` at `x`. -/
theorem hd_odd (g : ℝ → ℝ → ℂ) (hg : ∀ t x, g t (-x) = -g t x) (t x : ℝ) :
    heightDeriv g t (-x) = heightDeriv g t x := by
  unfold heightDeriv
  have e : (fun x' => g t x') = -(fun x' => g t (-x')) := funext fun x' => by simp [hg]
  conv_lhs => rw [e]
  rw [deriv.neg, deriv_comp_neg (f := g t), neg_neg, neg_neg]

/-- If the list `l` of reals is strictly increasing and its first element is `0`, then
`cellIndex l 0 = 0`. Every later element is greater than `0`, so none is counted. -/
theorem index_zero (l : List ℝ) (hs : l.Pairwise (· < ·)) (hf : l.head? = some 0) : cellIndex l 0 = 0 := by
  unfold cellIndex
  match l, hs, hf with
  | a :: rest, hs, hf =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    rw [List.pairwise_cons] at hs
    simp only [List.drop_one, List.tail_cons, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_le]
    intro c hc
    exact hs.1 c (List.dropLast_subset _ hc)

end

section

open MeasureTheory
open scoped ContDiff ENNReal Topology

/-- For every list `l` of reals and every real `w`, for all `s < w` close enough to `w` the cell
index `cellIndex l s` is the number of elements `b` of `(l.drop 1).dropLast` with `b < w`. For
each element `b` of that list, `b ≤ s` holds if and only if `b < w` when `s < w` is near `w`. -/
theorem cellIndex_left (l : List ℝ) (w : ℝ) :
    ∀ᶠ s in 𝓝[<] w, cellIndex l s = ((l.drop 1).dropLast.filter (fun b => decide (b < w))).length := by
  have h : ∀ b ∈ ((l.drop 1).dropLast).toFinset, ∀ᶠ s in 𝓝[<] w, decide (b ≤ s) = decide (b < w) := by
    intro b _
    rcases lt_or_ge b w with hb | hb
    · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hb)] with s hs
      simp [hb, hs.le]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < w := hs
      simp [not_le.2 (lt_of_lt_of_le hs' hb), not_lt.2 hb]
  filter_upwards [(Filter.eventually_all_finset _).2 h] with s hs
  unfold cellIndex
  congr 1
  exact List.filter_congr fun b hb => hs b (List.mem_toFinset.2 hb)

/-- If `IsChartParams P` holds, then `chartS P z = P.L0 / (‖z‖ + P.L0)` for every `z` in `ℝ³`, where
`chartS P z = 1 - ‖z‖ / (‖z‖ + P.L0)`. The denominator is positive since `0 < P.L0`. -/
theorem chartS_eq (P : ChartParams) (hP : IsChartParams P) (z : Space) :
    chartS P z = P.L0 / (‖z‖ + P.L0) := by
  have h : 0 < ‖z‖ + P.L0 := by have := hP.L0_pos; positivity
  unfold chartS chartT
  field_simp
  ring

/-- If every element of `(l.drop 1).dropLast` (the list `l` without its first and last element) is
at most `u`, then `cellIndex l u = cellCount l - 1`. All these elements are counted, and there
are `cellCount l - 1` of them. -/
theorem cellIndex_top (l : List ℝ) (u : ℝ) (hall : ∀ b ∈ (l.drop 1).dropLast, b ≤ u) :
    cellIndex l u = cellCount l - 1 := by
  unfold cellIndex cellCount
  rw [List.filter_eq_self.2 (by intro b hb; simpa using hall b hb)]
  simp [List.length_dropLast]

end

section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- For every list `l` of reals and every real `u`, the cell index is constant to the right of `u`:
`cellIndex l s = cellIndex l u` for all `s ≥ u` close enough to `u`. For each of the finitely
many elements `b` of `(l.drop 1).dropLast`, `b ≤ s` holds if and only if `b ≤ u` for such `s`. -/
theorem cellIndex_right (l : List ℝ) (u : ℝ) : ∀ᶠ s in 𝓝[≥] u, cellIndex l s = cellIndex l u := by
  have h : ∀ b ∈ ((l.drop 1).dropLast).toFinset, ∀ᶠ s in 𝓝[≥] u, decide (b ≤ s) = decide (b ≤ u) := by
    intro b _
    rcases le_or_gt b u with hb | hb
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : u ≤ s := hs
      simp [hb, hb.trans hs']
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hb)] with s hs
      simp [not_le.2 hb, not_le.2 hs]
  filter_upwards [(Filter.eventually_all_finset _).2 h] with s hs
  unfold cellIndex
  congr 1
  exact List.filter_congr fun b hb => hs b (List.mem_toFinset.2 hb)

/-- If `u` is not an element of `(l.drop 1).dropLast` (the list `l` without its first and last
element), then the cell index is constant near `u`: `cellIndex l s = cellIndex l u` for all `s`
in a neighbourhood of `u`. Each element `b` of that list differs from `u`, so `b ≤ s` if and
only if `b ≤ u` for `s` near `u`. -/
theorem cellIndex_off (l : List ℝ) {u : ℝ} (hu : u ∉ (l.drop 1).dropLast) :
    ∀ᶠ s in 𝓝 u, cellIndex l s = cellIndex l u := by
  have h : ∀ b ∈ ((l.drop 1).dropLast).toFinset, ∀ᶠ s in 𝓝 u, decide (b ≤ s) = decide (b ≤ u) := by
    intro b hb
    have hbu : b ≠ u := fun e => hu (e ▸ List.mem_toFinset.1 hb)
    rcases lt_or_gt_of_ne hbu with hb' | hb'
    · filter_upwards [eventually_gt_nhds hb'] with s hs
      simp [hb'.le, hs.le]
    · filter_upwards [eventually_lt_nhds hb'] with s hs
      simp [not_le.2 hb', not_le.2 hs]
  filter_upwards [(Filter.eventually_all_finset _).2 h] with s hs
  unfold cellIndex
  congr 1
  exact List.filter_congr fun b hb => hs b (List.mem_toFinset.2 hb)

/-- The angle `angleOf y`, the argument of the complex number `⟨y 0, y 1⟩`, does not change when `y`
is multiplied by a positive number: `angleOf (s • y) = angleOf y` for `s > 0` and `y` in `ℝ³`.
The complex number is multiplied by the positive real `s`, which keeps the argument. -/
theorem angle_smul {s : ℝ} (hs : 0 < s) (y : Space) : angleOf (s • y) = angleOf y := by
  unfold angleOf
  have e : (⟨(s • y) 0, (s • y) 1⟩ : ℂ) = (s : ℂ) * ⟨y 0, y 1⟩ := by
    apply Complex.ext <;> simp
  rw [e, Complex.arg_real_mul _ hs]

/-- If `IsChartParams P` holds, the chart coordinate `chartT P y = ‖y‖ / (‖y‖ + P.L0)` satisfies
`0 ≤ chartT P y` and `chartT P y ≤ 1` for every `y` in `ℝ³`, since `0 < P.L0`. -/
theorem chartT_mem (P : ChartParams) (hP : IsChartParams P) (y : Space) : 0 ≤ chartT P y ∧ chartT P y ≤ 1 := by
  have hL := hP.L0_pos
  have hr := norm_nonneg y
  refine ⟨div_nonneg hr (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- For all chart parameters `P` and every real `t`, the ratio
`coreRatioT P t = P.L0 ^ 2 * t ^ 2 / (P.L0 ^ 2 * t ^ 2 + P.rc ^ 2 * (1 - t) ^ 2)` has absolute
value at most one. It is nonnegative, and its numerator is at most its denominator. -/
theorem core_le (P : ChartParams) {t : ℝ} : |coreRatioT P t| ≤ 1 := by
  rw [coreRatioT, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (P.rc * (1 - t))]) (by positivity)

/-- The cell index `cellIndex l u` is at most the length of the list `l`, for every list `l` of
reals and every real `u`. It counts some of the elements of `l` other than the first and the
last. -/
theorem cellIndex_le_length (l : List ℝ) (u : ℝ) : cellIndex l u ≤ l.length := by
  unfold cellIndex
  calc _ ≤ ((l.drop 1).dropLast).length := List.length_filter_le _ _
    _ ≤ l.length := by simp only [List.length_dropLast, List.length_drop]; omega

/-- The vector `ofComponents w` of `ℝ³` with the coordinates `w` has norm at most
`|w 0| + |w 1| + |w 2|`. By the triangle inequality for its three coordinate vectors. -/
theorem ofComponents_norm_le (w : Fin 3 → ℝ) : ‖ofComponents w‖ ≤ |w 0| + |w 1| + |w 2| := by
  unfold ofComponents
  refine norm_add₃_le.trans ?_
  simp only [PiLp.norm_single, Real.norm_eq_abs, le_refl]

/-- Each component `radialVec y i = y i / ‖y‖` has absolute value at most one, for every `y` in `ℝ³`
(at `y = 0` the quotient is zero). For `y ≠ 0`, a coordinate is at most the norm in absolute
value. -/
theorem radial_le (y : Space) (i : Fin 3) : |radialVec y i| ≤ 1 := by
  unfold radialVec
  rcases eq_or_ne y 0 with h | h
  · subst h
    simp
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 h
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    have := PiLp.norm_apply_le y i
    rwa [Real.norm_eq_abs] at this

end

open MeasureTheory Polynomial in
open scoped ContDiff Topology in
/-- For every list `l` of reals, the list `(l.drop 1).dropLast` (the list `l` without its first and
last element) has `cellCount l - 1` elements, where `cellCount l = l.length - 1` and the
subtractions are those of natural numbers. -/
theorem inner_length (l : List ℝ) : ((l.drop 1).dropLast).length = cellCount l - 1 := by
  simp [cellCount, List.length_dropLast]

open Set Filter in
open scoped ContDiff Topology in
/-- The cell index `cellIndex l u`, the number of elements of `(l.drop 1).dropLast` (the list `l`
without its first and last element) that are at most `u`, is at most the length of that list. -/
theorem cellIndex_le (l : List ℝ) (u : ℝ) : cellIndex l u ≤ ((l.drop 1).dropLast).length :=
  List.length_filter_le _ _

section

open scoped ContDiff

/-- The derivative of order `o` in the second variable treats the first variable as a constant:
`xDeriv o (X 0 * q) = X 0 * xDeriv o q` for every complex polynomial `q` in two variables. By
induction on `o`, with the Leibniz rule and `pderiv 1 (X 0) = 0`. -/
theorem xDeriv_X0_mul (o : ℕ) (q : MvPolynomial (Fin 2) ℂ) :
    xDeriv o (MvPolynomial.X 0 * q) = MvPolynomial.X 0 * xDeriv o q := by
  induction o generalizing q with
  | zero => rfl
  | succ o ih =>
    simp only [xDeriv, Function.iterate_succ_apply] at ih ⊢
    have : MvPolynomial.pderiv 1 (MvPolynomial.X 0 * q) = MvPolynomial.X 0 * MvPolynomial.pderiv 1 q := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide)]
      simp
    rw [this, ih]

/-- The substitution `atFirst c` of the constant `c` for the first variable satisfies
`atFirst c (p * X i) = atFirst c p * (if i = 0 then C c else X 1)` for every complex polynomial
`p` in two variables and each variable `X i`. -/
theorem atFirst_mul_X (c : ℂ) (p : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    atFirst c (p * MvPolynomial.X i) =
      atFirst c p * (if i = 0 then MvPolynomial.C c else MvPolynomial.X 1) := by
  simp [atFirst, MvPolynomial.bind₁]

/-- The substitution `atSecond c` of the constant `c` for the second variable keeps a factor `X 0`:
`atSecond c (X 0 * q) = X 0 * atSecond c q` for every complex polynomial `q` in two variables. -/
theorem atSecond_X0_mul (c : ℂ) (q : MvPolynomial (Fin 2) ℂ) :
    atSecond c (MvPolynomial.X 0 * q) = MvPolynomial.X 0 * atSecond c q := by
  simp [atSecond, MvPolynomial.bind₁]

/-- The height ratio `heightRatio y = y 2 / ‖y‖` does not change when `y` is multiplied by a
positive number: `heightRatio (s • y) = heightRatio y` for `s > 0` and `y` in `ℝ³`. -/
theorem heightRatio_smul (s : ℝ) (hs : 0 < s) (y : Space) : heightRatio (s • y) = heightRatio y := by
  simp only [heightRatio, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_div_mul_left _ _ hs.ne'

/-- The height ratio `heightRatio y = y 2 / ‖y‖` has absolute value at most one for every `y` in
`ℝ³`. The coordinate `y 2` is at most `‖y‖` in absolute value. -/
theorem height_abs_le (y : Space) : |heightRatio y| ≤ 1 := by
  rw [heightRatio, abs_div, abs_norm]
  exact div_le_one_of_le₀ (by simpa using PiLp.norm_apply_le y 2) (norm_nonneg _)

/-- The azimuthal vector `azimVecQ y = (-(y 1) / ‖y‖, y 0 / ‖y‖, 0)` does not change when `y` is
multiplied by a positive number: `azimVecQ (s • y) = azimVecQ y` for `s > 0` and `y` in `ℝ³`.
Each ratio `y k / ‖y‖` is unchanged. -/
theorem azimVecQ_smul (s : ℝ) (hs : 0 < s) (y : Space) : azimVecQ (s • y) = azimVecQ y := by
  funext i
  have e1 : -((s • y) 1) / ‖s • y‖ = -(y 1) / ‖y‖ := by
    rw [neg_div, neg_div, coord_div_smul s hs y 1]
  -- the two entries are rewritten before the index is used: a proof by `rfl` at the index `2` would make
  -- the kernel compare the other two entries first, which are equal by `e1` only
  simp only [azimVecQ, e1, coord_div_smul s hs y 0]

/-- If `IsChartParams P` holds, the chart coordinate `chartT P y = ‖y‖ / (‖y‖ + P.L0)` is
nonnegative for every `y` in `ℝ³`. -/
theorem chartT_nonneg (P : ChartParams) (hP : IsChartParams P) (y : Space) : 0 ≤ chartT P y :=
  div_nonneg (norm_nonneg y) (add_nonneg (norm_nonneg y) hP.L0_pos.le)

end

section

open MeasureTheory
open scoped ContDiff

/-- For every complex polynomial `R` in two variables, `X 0` divides `R - atFirst 0 R`, the
difference of `R` and its restriction to `X 0 = 0`. By induction on the polynomial: constants,
sums, and products with a variable. -/
theorem sub_atFirst_dvd (R : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.X 0 ∣ R - GivenFields.atFirst 0 R := by
  induction R using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [GivenFields.atFirst]⟩
  | add p r hp hr =>
    have e : p + r - GivenFields.atFirst 0 (p + r) = (p - GivenFields.atFirst 0 p) + (r - GivenFields.atFirst 0 r) := by
      simp only [GivenFields.atFirst, map_add]
      ring
    rw [e]
    exact dvd_add hp hr
  | mul_X p i hp =>
    obtain ⟨q, hq⟩ := hp
    rw [atFirst_mul_X]
    fin_cases i
    · exact ⟨p, by simp; ring⟩
    · refine ⟨q * MvPolynomial.X 1, ?_⟩
      have e : p * MvPolynomial.X 1 - GivenFields.atFirst 0 p * MvPolynomial.X 1 = (p - GivenFields.atFirst 0 p) * MvPolynomial.X 1 := by ring
      simp only [Fin.mk_one, one_ne_zero, ite_false]
      rw [e, hq]
      ring

/-- Each component of the polar vector `polarVecQ y` has absolute value at most one, for every `y`
in `ℝ³`. The first two are `heightRatio y * (y k / ‖y‖)`, a product of two numbers of absolute
value at most one, and the third is `-(1 - heightRatio y ^ 2)`. -/
theorem polar_le (y : Space) (i : Fin 3) : |GivenFields.polarVecQ y i| ≤ 1 := by
  have h2 := height_abs_le y
  have hsq : GivenFields.heightRatio y ^ 2 ≤ 1 := by nlinarith [abs_nonneg (GivenFields.heightRatio y), sq_abs (GivenFields.heightRatio y)]
  fin_cases i
  · show |GivenFields.polarVecQ y 0| ≤ 1
    have e : GivenFields.polarVecQ y 0 = GivenFields.heightRatio y * (y 0 / ‖y‖) := by simp [GivenFields.polarVecQ, mul_div_assoc]
    rw [e, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (ratio_le y 0)
  · show |GivenFields.polarVecQ y 1| ≤ 1
    have e : GivenFields.polarVecQ y 1 = GivenFields.heightRatio y * (y 1 / ‖y‖) := by simp [GivenFields.polarVecQ, mul_div_assoc]
    rw [e, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (ratio_le y 1)
  · show |GivenFields.polarVecQ y 2| ≤ 1
    have e : GivenFields.polarVecQ y 2 = -(1 - GivenFields.heightRatio y ^ 2) := by simp [GivenFields.polarVecQ, qOf]
    rw [e, abs_neg, abs_le]
    constructor <;> nlinarith [sq_nonneg (GivenFields.heightRatio y)]

end

open scoped ContDiff in
/-- The polar vector `polarVecQ y` does not change when `y` is multiplied by a positive number:
`polarVecQ (s • y) = polarVecQ y` for `s > 0` and `y` in `ℝ³`. Its components are built from
`heightRatio y` and the ratios `y k / ‖y‖`, which have this property. -/
theorem polarVecQ_smul (s : ℝ) (hs : 0 < s) (y : Space) : polarVecQ (s • y) = polarVecQ y := by
  funext i
  have h2 := heightRatio_smul s hs y
  have hq : GivenFields.qOf (s • y) = GivenFields.qOf y := by simp only [GivenFields.qOf, h2]
  have e : ∀ k : Fin 3, GivenFields.heightRatio (s • y) * (s • y) k / ‖s • y‖ = GivenFields.heightRatio y * y k / ‖y‖ := by
    intro k
    rw [mul_div_assoc, mul_div_assoc, coord_div_smul s hs y k, h2]
  -- all three entries are rewritten before the index is used (see `azimVecQ_smul`)
  simp only [polarVecQ, e, hq]

end Breakdown.CellCert.GivenFields

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.GivenFields

section

open Filter
open scoped ContDiff Topology

/-- The vector `polarVecQ y` with its coordinates read as complex numbers. -/
def polarC (y : Space) : Fin 3 → ℂ := fun i => ((polarVecQ y i : ℝ) : ℂ)

/-- The vector `radialVec y` with its coordinates read as complex numbers. -/
def radialC (y : Space) : Fin 3 → ℂ := fun i => ((radialVec y i : ℝ) : ℂ)

/-- The vector `azimVecQ y` with its coordinates read as complex numbers. -/
def azimC (y : Space) : Fin 3 → ℂ := fun i => ((azimVecQ y i : ℝ) : ℂ)

end

end Breakdown.CellCert.GivenFields
