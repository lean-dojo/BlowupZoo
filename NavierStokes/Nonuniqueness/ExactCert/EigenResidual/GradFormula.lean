/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars
public import NavierStokes.Nonuniqueness.Exact.Odd.GradientSup

/-!
# The gradient tables of a stored odd field at the exact node variables

## Motivation

(4.69) of arXiv:2509.25116v3 (p. 42) bounds the gradient of the normalized eigenfunction away
from the origin. A node test of the nine gradient tables needs their values at a node as
polynomials in numbers that the row program of (4.66) computes. Which polynomials in the 53
exact node variables are the values of the nine gradient tables, and of the nine differences of
their two parts, which the test forms for the points `-β`?

## The idea

The gradient tables of a stored odd field are the sum of two matrices of tables: level 8's
`originGradient` of the first column and level 8's `gradient` of the later columns. Each entry
is `1/s` times `cos² β` times a combination of values of tables, with `s` the scale.

For the later columns the combination has the tables, their `β` derivatives and their quotients
by `sin β`. The quotients of the polar and swirl tables by `sin β` are not node variables. They
are `sin θ` times the quotients by `sin β sin θ`, which are node variables, and their `θ`
derivatives follow by the product rule.

The first column has one angular mode: its tables are `f(β) cos θ`, `g(β) sin θ` and `0`. The
combinations that level 8 divides by `sin β` are `-(f + g) sin θ`, `(f + g) cos θ` and
`(f + g) sin θ cos θ`, and `(f + g) / sin β` is the sum `q_f + q_g` of the two origin quotients
among the node variables. A quotient table is found where `sin β ≠ 0` and then at every point,
because both sides are continuous in `β`. The last one is divided by `sin θ` in the same way.
So no node is excluded: the rows `β = 0` and `β = π/2` and the nodes `θ = 0` are covered.

## Main results

All for every stored odd field `B`, every profile `A` and every `(β, θ)` (scope: all). The
profile enters the node variables only through variables that the formulas do not read. No sign
of the scale is assumed.

* `firstGradFormula`, `laterGradFormula`: the two matrices of polynomials in the node variables.
* `eval_originGradient_firstColumn`: for all degrees `Nβ ≥ 2M + 6`, `Nθ ≥ 2L + 1`, entry
  `(i, j)` of `originGradient` of the first column at `(β, θ)` is `1/s` times
  `firstGradFormula` at the exact node variables.
* `eval_gradient_laterVelocityTrig`: for the same degrees, entry `(i, j)` of `gradient` of the
  later columns at `(β, θ)` is `1/s` times `laterGradFormula` at the exact node variables.
* `eval_gradientTrig_eq_formula`: `gradientTrig i j` at `(β, θ)` is `1/s` times the sum of the
  two formulas.
* `eval_sub_eq_formula`: at the degrees of `gradientTrig`, the table of the first part minus the
  table of the later part at `(β, θ)` is `1/s` times the difference of the two formulas.
* `eval_eq_firstOriginQuotient_mul`: a table `q` with `q sin β = (f + g) c` on the line of a
  fixed `θ` is `(q_f + q_g) c` there, for every `β`.
* `eval_divSinβOfCos_firstRadialDθ_sub`, `eval_divSinβOfCos_firstPolarDθ_add`,
  `eval_divSinβOfCos_firstPolarFluxNumerator`,
  `eval_divSinθ_divSinβOfCos_firstPolarFluxNumerator`, `eval_divSinβOfCos_firstSwirl`,
  `eval_divSinβOfCos_firstSwirlDθ`, `eval_divSinθ_divSinβOfCos_firstSwirl`: the values of the
  seven quotient tables of the first column at every point.

## Relations

The node variables are `eigenExactVars` of `EigenResidual.ExactVars`, with `firstColumnSum` and
`originQuotientMode`. The first column is `f cos θ`, `g sin θ`, `0` by
`eval_firstVelocityTrig_zero`, `_one`, `_two` and their derivative lemmas, and
`(q_f + q_g) sin β = f + g` is `firstColumn_originQuotient_mul_sin`, all of that module. The
quotient identities of level 8 are
`CompactifiedTrig.OriginSupported.eval_divSinβOfCos_radialDθ_sub`, `eval_divSinβOfCos_swirl`,
`eval_divSinβOfCos_polarDθ_add`, `eval_divSinβOfCos_swirlDθ`,
`eval_divSinβOfCos_polarFluxNumerator` and `coeff_cos_θ_divSinβOfCos`
(`Profile/CompactifiedTrigOrigin.lean`), with
`FiniteRank.OddCoefficients.eval_polarFluxNumerator_velocityTrig`
(`Profile/FiniteRank/Odd/NodeFormulas.lean`), for the first column, and
`CompactifiedTrig.Supported.eval_polarDivSinβθ_mul_sin`, `eval_swirlDivSinβθ_mul_sin` with
`TrigPoly2.eval_dθ_mul_sin_θ` for the later columns
(`Eigenpair.CandidateCoefficients.laterVelocityTrig_supported`). The passage from an identity
times `sin β` to every `β` is the staged `TrigPoly2.eval_eq_of_mul_eq_mul`; in `θ` it is level
8's `CompactifiedTrig.eval_eq_of_mul_sin_θ` for a constant quotient and Mathlib's
`Continuous.ext_on` with `PDE.Analysis.dense_sin_ne_zero` otherwise. The entries are unfolded as in
level 8's `CompactifiedTrig.eval_weightedOriginGradient`. These identities are the twins, for the
derivative, of `eval_firstResidualTrig` and `eval_laterResidualTrig` for the residual. The
tables are `Eigenpair.CandidateCoefficients.gradientTrig` of `Exact/Odd/GradientSup.lean`.

The nine entries of `±firstGradFormula + laterGradFormula` are the polynomials that `gradSq` of
`EigenResidual.GradProgram` forms on pairs of natural numbers, up to the sign of the entries
`(0, 2)` and `(1, 2)`, which `gradSq` squares. `EigenResidual.GradNode` uses the identities for
the soundness of that test.

## What stays open

* Only the identities are proved here. That the integer `gradSq` is the sum of the squares of
  these formulas at the program values, and the perturbation bound from the program values to
  the exact node variables, are in `EigenResidual.GradNode`; the kernel computation at the nodes
  is in the modules `GradRows*`.
* That the difference of the two parts gives the values of `gradientTrig` at `-β` is
  `Eigenpair.CandidateCoefficients.eval_gradientTrig_neg` of `Exact/Odd/GradientParity.lean`,
  from the parities of the two parts about `β = 0`.
* No value lemma for the entries of `gradient s U` and `originGradient s U` of general tables
  is stated. The seven quotient lemmas are for the first column of a stored odd field only.
* `eval_divSinβOfCos_firstNumerator_zero` and `_one` of `EigenResidual.ExactVars` are cases of
  `eval_eq_firstOriginQuotient_mul`, with `c = -4 cos θ` and `c = -2 sin θ`. They were written
  before it and are not restated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.SpectralProfile.CompactifiedTrig
open NavierStokes.Nonuniqueness.FiniteRank (cosMode)

variable {M L N K Nβ Nθ : ℕ}

/-! ### The two matrices of polynomials -/

/-- **The gradient of the first column in the node variables**, without the factor `1/s`. For
numbers `y v`, in the numbering of `eigenExactVars` (`y 0` to `y 3` are `sin β`, `cos β`,
`sin θ`, `cos θ`; `y 40`, `y 41` are `f`, `f'`; `y 43`, `y 44` are `g`, `g'`; `y 46`, `y 47` are
the origin quotients `q_f`, `q_g`), entry `(i, j)` is the polynomial for the frame entry
`⟪e_i, (Dv) e_j⟫` of the first column: `cos² β (cos β f' - sin β f) cos θ` and
`cos² β (cos β g' - sin β g) sin θ` in the radial direction, `-cos² β (q_f + q_g) sin θ` at
`(0, 1)`, `cos² β (q_f + q_g) cos θ` at `(1, 1)` and `(2, 2)`, and `0` at the four entries with
the swirl. -/
def firstGradFormula (y : ℕ → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![y 1 ^ 2 * (y 1 * y 41 - y 0 * y 40) * y 3, -(y 1 ^ 2 * (y 46 + y 47) * y 2), 0],
    ![y 1 ^ 2 * (y 1 * y 44 - y 0 * y 43) * y 2, y 1 ^ 2 * (y 46 + y 47) * y 3, 0],
    ![0, 0, y 1 ^ 2 * (y 46 + y 47) * y 3]]

/-- **The gradient of the later columns in the node variables**, without the factor `1/s`. For
numbers `y v`, in the numbering of `eigenExactVars` (with `V` the tables of the later columns:
`y 14`, `y 15` are `V 0` and its `β` derivative, `y 18`, `y 19` are `V 0 / sin β` and its `θ`
derivative, `y 22`, `y 23` and `y 29`, `y 30` are `V 1`, `V 2` and their `β` derivatives,
`y 26`, `y 27` are `V 1 / (sin β sin θ)` and its `θ` derivative, `y 34`, `y 35` the same for
`V 2`), entry `(i, j)` is the polynomial for the frame entry `⟪e_i, (Dv) e_j⟫` of the later
columns. The quotients `V 1 / sin β` and `V 2 / sin β` are written as `y 26 * y 2` and
`y 34 * y 2`, and their `θ` derivatives as `y 27 * y 2 + y 26 * y 3` and
`y 35 * y 2 + y 34 * y 3`. -/
def laterGradFormula (y : ℕ → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![y 1 ^ 2 * (y 1 * y 15 - y 0 * y 14), y 1 ^ 2 * (y 19 - y 26 * y 2),
      -(y 1 ^ 2 * y 34 * y 2)],
    ![y 1 ^ 2 * (y 1 * y 23 - y 0 * y 22), y 1 ^ 2 * (y 27 * y 2 + y 26 * y 3 + y 18),
      -(y 1 ^ 2 * y 3 * y 34)],
    ![y 1 ^ 2 * (y 1 * y 30 - y 0 * y 29), y 1 ^ 2 * (y 35 * y 2 + y 34 * y 3),
      y 1 ^ 2 * (y 18 + y 3 * y 26)]]

variable (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The quotient tables of the first column -/

/-- **A quotient of column 0 by `sin β` on a line.** Let `f` and `g` be the sums of column 0 of
the radial array and of the overwritten polar array of a stored odd field with the cosines
`cos ((2m+1)β)`, and `q_f`, `q_g` the sums with the origin quotients. If a real table `q` has
`q(b, θ) sin b = (f(b) + g(b)) c` for every `b`, on the line of a fixed `θ` and with a number
`c`, then `q(β, θ) = (q_f(β) + q_g(β)) c` for every `β`, also where `sin β = 0`:
`(q_f + q_g) sin β = f + g` (`firstColumn_originQuotient_mul_sin`) and both sides are continuous
in `β`. -/
theorem eval_eq_firstOriginQuotient_mul {Mβ Mθ : ℕ} {q : TrigPoly2 Mβ Mθ ℝ} {θ c : ℝ}
    (h : ∀ b, q.eval b θ * Real.sin b =
      (firstColumnSum B.radial cosMode b + firstColumnSum B.overwrittenPolar cosMode b) * c)
    (β : ℝ) :
    q.eval β θ = (firstColumnSum B.radial (originQuotientMode M) β +
      firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * c := by
  have hc : Continuous fun b ↦ (firstColumnSum B.radial (originQuotientMode M) b +
      firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * c :=
    ((continuous_firstColumnSum B.radial (continuous_originQuotientMode M)).add
      (continuous_firstColumnSum B.overwrittenPolar (continuous_originQuotientMode M))).mul
      continuous_const
  have h' : ∀ b, q.eval b θ * Real.sin b =
      (firstColumnSum B.radial (originQuotientMode M) b +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * c * Real.sin b :=
    fun b ↦ by
      rw [h b]
      linear_combination (-c) * firstColumn_originQuotient_mul_sin B b
  exact eval_eq_of_mul_eq_mul dense_sin_ne_zero hc h' β

/-- **The quotient of `∂_θ U₀ - U₁` of the first column by `sin β`** is
`(q_f + q_g) · (-sin θ)` at every point, also where `sin β = 0`, for every stored odd field. The
combination is `-(f + g) sin θ`, and level 8's quotient table times `sin β` is the combination
(`CompactifiedTrig.OriginSupported.eval_divSinβOfCos_radialDθ_sub`); then
`eval_eq_firstOriginQuotient_mul`. -/
theorem eval_divSinβOfCos_firstRadialDθ_sub (β θ : ℝ) :
    (divSinβOfCos ((B.firstColumn.velocityTrig 0).dθ - B.firstColumn.velocityTrig 1)).eval β θ =
      (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * -Real.sin θ := by
  refine eval_eq_firstOriginQuotient_mul B (fun b ↦ ?_) β
  rw [B.firstColumn.velocityTrig_originSupported.eval_divSinβOfCos_radialDθ_sub b θ, eval_sub,
    eval_dθ_firstVelocityTrig_zero B, eval_firstVelocityTrig_one B]
  ring

/-- **The quotient of `∂_θ U₁ + U₀` of the first column by `sin β`** is `(q_f + q_g) cos θ` at
every point, also where `sin β = 0`, for every stored odd field. The combination is
`(f + g) cos θ`, and the quotient identity is
`CompactifiedTrig.OriginSupported.eval_divSinβOfCos_polarDθ_add`; then
`eval_eq_firstOriginQuotient_mul`. -/
theorem eval_divSinβOfCos_firstPolarDθ_add (β θ : ℝ) :
    (divSinβOfCos ((B.firstColumn.velocityTrig 1).dθ + B.firstColumn.velocityTrig 0)).eval β θ =
      (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos θ := by
  refine eval_eq_firstOriginQuotient_mul B (fun b ↦ ?_) β
  rw [B.firstColumn.velocityTrig_originSupported.eval_divSinβOfCos_polarDθ_add b θ, eval_add,
    eval_dθ_firstVelocityTrig_one B, eval_firstVelocityTrig_zero B]
  ring

/-- **The quotient of `sin θ U₀ + cos θ U₁` of the first column by `sin β`** is
`(q_f + q_g) (cos θ sin θ)` at every point, also where `sin β = 0`, for every stored odd field.
The combination, level 8's `polarFluxNumerator`, is `(f + g) sin θ cos θ`
(`FiniteRank.OddCoefficients.eval_polarFluxNumerator_velocityTrig`), and the quotient identity
is `CompactifiedTrig.OriginSupported.eval_divSinβOfCos_polarFluxNumerator`; then
`eval_eq_firstOriginQuotient_mul`. -/
theorem eval_divSinβOfCos_firstPolarFluxNumerator (β θ : ℝ) :
    (divSinβOfCos (polarFluxNumerator B.firstColumn.velocityTrig)).eval β θ =
      (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) *
        (Real.cos θ * Real.sin θ) := by
  refine eval_eq_firstOriginQuotient_mul B (fun b ↦ ?_) β
  rw [B.firstColumn.velocityTrig_originSupported.eval_divSinβOfCos_polarFluxNumerator b θ,
    B.firstColumn.eval_polarFluxNumerator_velocityTrig b θ, eval_firstVelocityTrig_zero B,
    eval_firstVelocityTrig_one B]
  ring

/-- **The quotient of `sin θ U₀ + cos θ U₁` of the first column by `sin β sin θ`** is
`(q_f + q_g) cos θ` at every point, also where `sin β = 0` or `sin θ = 0`, for every stored odd
field. The quotient by `sin θ` times `sin θ` is the quotient by `sin β`
(`TrigPoly2.eval_divSinθ_mul_sin`), which is `(q_f + q_g) (cos θ sin θ)`
(`eval_divSinβOfCos_firstPolarFluxNumerator`), and both sides are continuous in `θ`. -/
theorem eval_divSinθ_divSinβOfCos_firstPolarFluxNumerator (β θ : ℝ) :
    (TrigPoly2.divSinθ
        (divSinβOfCos (polarFluxNumerator B.firstColumn.velocityTrig))).eval β θ =
      (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos θ := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have h : ∀ t,
      (TrigPoly2.divSinθ
          (divSinβOfCos (polarFluxNumerator B.firstColumn.velocityTrig))).eval β t *
          Real.sin t =
        (firstColumnSum B.radial (originQuotientMode M) β +
          firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos t *
          Real.sin t := fun t ↦ by
    rw [eval_divSinθ_mul_sin _
        (OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator) β t,
      eval_divSinβOfCos_firstPolarFluxNumerator B β t]
    ring
  have key : (TrigPoly2.divSinθ
      (divSinβOfCos (polarFluxNumerator B.firstColumn.velocityTrig))).eval β =
      fun t ↦ (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos t :=
    Continuous.ext_on dense_sin_ne_zero
      ((TrigPoly2.divSinθ
        (divSinβOfCos (polarFluxNumerator B.firstColumn.velocityTrig))).continuous_eval_θ β)
      (continuous_const.mul Real.continuous_cos)
      fun t (ht : Real.sin t ≠ 0) ↦ mul_right_cancel₀ ht (h t)
  exact congrFun key θ

/-- The swirl table of the first column divided by `sin β` is zero at every point, also where
`sin β = 0`: the first column has no swirl. -/
theorem eval_divSinβOfCos_firstSwirl (β θ : ℝ) :
    (divSinβOfCos (B.firstColumn.velocityTrig 2)).eval β θ = 0 := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have h : ∀ b, (divSinβOfCos (B.firstColumn.velocityTrig 2)).eval b θ * Real.sin b =
      0 * Real.sin b := fun b ↦ by
    rw [hU.eval_divSinβOfCos_swirl b θ, eval_firstVelocityTrig_two B, zero_mul]
  exact eval_eq_of_mul_eq_mul (F := fun _ ↦ (0 : ℝ)) dense_sin_ne_zero continuous_const h β

/-- The `θ` derivative of the swirl table of the first column divided by `sin β` is zero at
every point, also where `sin β = 0`. -/
theorem eval_divSinβOfCos_firstSwirlDθ (β θ : ℝ) :
    (divSinβOfCos (B.firstColumn.velocityTrig 2).dθ).eval β θ = 0 := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have h : ∀ b, (divSinβOfCos (B.firstColumn.velocityTrig 2).dθ).eval b θ * Real.sin b =
      0 * Real.sin b := fun b ↦ by
    rw [hU.eval_divSinβOfCos_swirlDθ b θ, eval_dθ_firstVelocityTrig_two B, zero_mul]
  exact eval_eq_of_mul_eq_mul (F := fun _ ↦ (0 : ℝ)) dense_sin_ne_zero continuous_const h β

/-- The swirl table of the first column divided by `sin β sin θ` is zero at every point, also
where `sin β = 0` or `sin θ = 0`. -/
theorem eval_divSinθ_divSinβOfCos_firstSwirl (β θ : ℝ) :
    (TrigPoly2.divSinθ (divSinβOfCos (B.firstColumn.velocityTrig 2))).eval β θ = 0 := by
  have hU := B.firstColumn.velocityTrig_originSupported
  exact eval_eq_of_mul_sin_θ
    (fun b t ↦ eval_divSinθ_mul_sin _
      (OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ) b t)
    (fun t ↦ by rw [eval_divSinβOfCos_firstSwirl B, zero_mul]) θ

/-! ### The two parts at the exact node variables -/

/-- **The gradient tables of the first column are `firstGradFormula` at the exact node
variables.** For every stored odd field `B` of scale `s`, every profile `A`, every `(β, θ)`,
all `i`, `j` and all degrees `Nβ ≥ 2M + 6`, `Nθ ≥ 2L + 1`: entry `(i, j)` of level 8's
`originGradient` of the tables of the first column has the value
`1/s · firstGradFormula (exact variables) i j` at `(β, θ)`. The degrees are used to evaluate the
resized tables. Nothing is assumed about `sin β`, `cos β`, `sin θ` or the scale. The profile
enters only through node variables that the formula does not read. -/
theorem eval_originGradient_firstColumn (h₁ : 2 * M + 6 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ) (β θ : ℝ)
    (i j : Fin 3) :
    (CompactifiedTrig.originGradient B.scale B.firstColumn.velocityTrig i j :
        TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / B.scale * firstGradFormula (eigenExactVars B A β θ) i j := by
  -- the nine goals come in the order (0,0), (0,1), (0,2), (1,0), ..., (2,2)
  fin_cases i <;> fin_cases j <;>
    simp only [CompactifiedTrig.originGradient, CompactifiedTrig.gradient, firstGradFormula,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_sub, eval_resize, eval_mul, eval_sinβ,
      eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply]
  -- entry (0, 0)
  · rw [eval_firstVelocityTrig_zero B, eval_dβ_firstVelocityTrig_zero B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  -- entry (0, 1)
  · rw [eval_divSinβOfCos_firstRadialDθ_sub B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  -- entry (0, 2)
  · rw [eval_divSinβOfCos_firstSwirl B]
    ring
  -- entry (1, 0)
  · rw [eval_firstVelocityTrig_one B, eval_dβ_firstVelocityTrig_one B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  -- entry (1, 1)
  · rw [eval_divSinβOfCos_firstPolarDθ_add B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  -- entry (1, 2)
  · rw [eval_divSinθ_divSinβOfCos_firstSwirl B]
    ring
  -- entry (2, 0)
  · rw [eval_firstVelocityTrig_two B, eval_dβ_firstVelocityTrig_two B]
    ring
  -- entry (2, 1)
  · rw [eval_divSinβOfCos_firstSwirlDθ B]
    ring
  -- entry (2, 2)
  · rw [eval_divSinθ_divSinβOfCos_firstPolarFluxNumerator B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- **The gradient tables of the later columns are `laterGradFormula` at the exact node
variables.** For every stored odd field `B` of scale `s`, every profile `A`, every `(β, θ)`,
all `i`, `j` and all degrees `Nβ ≥ 2M + 6`, `Nθ ≥ 2L + 1`: entry `(i, j)` of level 8's
`gradient` of the tables of the later columns has the value
`1/s · laterGradFormula (exact variables) i j` at `(β, θ)`. Four entries use that the quotient
of the polar or swirl table by `sin β` is `sin θ` times its quotient by `sin β sin θ`, at every
point, and the `θ` derivative of this identity. Nothing is assumed about `sin β`, `cos β`,
`sin θ` or the scale. -/
theorem eval_gradient_laterVelocityTrig (h₁ : 2 * M + 6 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ) (β θ : ℝ)
    (i j : Fin 3) :
    (CompactifiedTrig.gradient B.scale B.laterVelocityTrig i j : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / B.scale * laterGradFormula (eigenExactVars B A β θ) i j := by
  have hU := B.laterVelocityTrig_supported
  have hW1 := hU.eval_polarDivSinβθ_mul_sin β θ
  have hW1θ := eval_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have hW2 := hU.eval_swirlDivSinβθ_mul_sin β θ
  have hW2θ := eval_dθ_mul_sin_θ hU.eval_swirlDivSinβθ_mul_sin β θ
  -- after the chain the left side of each goal is `±1 / s * (cos β * (cos β * …))` in values of
  -- tables and the right side `1 / s * (cos β ^ 2 * …)`
  fin_cases i <;> fin_cases j <;>
    simp only [CompactifiedTrig.gradient, laterGradFormula, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_add, eval_sub, eval_resize, eval_mul, eval_sinβ,
      eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply] <;>
    unfold eigenExactVars <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  -- entry (0, 0)
  · ring
  -- entry (0, 1): `V 1 / sin β = sin θ · V 1 / (sin β sin θ)`
  · linear_combination (1 / B.scale * Real.cos β ^ 2) * hW1
  -- entry (0, 2): `V 2 / sin β = sin θ · V 2 / (sin β sin θ)`
  · linear_combination (1 / B.scale * Real.cos β ^ 2) * hW2
  -- entry (1, 0)
  · ring
  -- entry (1, 1): the `θ` derivative of `V 1 / sin β`
  · linear_combination (-(1 / B.scale * Real.cos β ^ 2)) * hW1θ
  -- entry (1, 2)
  · ring
  -- entry (2, 0)
  · ring
  -- entry (2, 1): the `θ` derivative of `V 2 / sin β`
  · linear_combination (-(1 / B.scale * Real.cos β ^ 2)) * hW2θ
  -- entry (2, 2)
  · ring

/-! ### The two combinations -/

/-- **The gradient tables of a stored odd field at the exact node variables.** For every stored
odd field `B` of scale `s`, every profile `A`, every `(β, θ)` and all `i`, `j`:
`(B.gradientTrig i j)(β, θ) = 1/s · (firstGradFormula y i j + laterGradFormula y i j)` with `y`
the exact node variables at `(β, θ)`. This is the sum of `eval_originGradient_firstColumn` and
`eval_gradient_laterVelocityTrig` at the degrees `(2M + 6, 2L + 1)` of `gradientTrig`. -/
theorem eval_gradientTrig_eq_formula (β θ : ℝ) (i j : Fin 3) :
    (B.gradientTrig i j).eval β θ = 1 / B.scale *
      (firstGradFormula (eigenExactVars B A β θ) i j +
        laterGradFormula (eigenExactVars B A β θ) i j) := by
  rw [Eigenpair.CandidateCoefficients.gradientTrig, eval_add,
    eval_originGradient_firstColumn B A (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) le_rfl le_rfl β θ i j,
    eval_gradient_laterVelocityTrig B A (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) le_rfl le_rfl β θ i j]
  ring

/-- **The difference of the two parts at the exact node variables.** For every stored odd field
`B` of scale `s`, every profile `A`, every `(β, θ)` and all `i`, `j`: the table `originGradient`
of the first column minus `gradient` of the later columns, entry `(i, j)`, at the degrees
`(2M + 6, 2L + 1)` of `gradientTrig`, has the value
`1/s · (firstGradFormula y i j - laterGradFormula y i j)` at `(β, θ)`, with `y` the exact node
variables. Nothing is said here about the values of `gradientTrig` at `-β`. -/
theorem eval_sub_eq_formula (β θ : ℝ) (i j : Fin 3) :
    ((CompactifiedTrig.originGradient B.scale B.firstColumn.velocityTrig i j :
          TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ) -
        (CompactifiedTrig.gradient B.scale B.laterVelocityTrig i j :
          TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ)).eval β θ =
      1 / B.scale * (firstGradFormula (eigenExactVars B A β θ) i j -
        laterGradFormula (eigenExactVars B A β θ) i j) := by
  rw [eval_sub,
    eval_originGradient_firstColumn B A (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) le_rfl le_rfl β θ i j,
    eval_gradient_laterVelocityTrig B A (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) le_rfl le_rfl β θ i j]
  ring

/-! ### The older quotients of column 0 are cases of the general lemma -/

/-- The radial origin quotient of the angular Laplacian of column 0
(`eval_divSinβOfCos_firstNumerator_zero` of `EigenResidual.ExactVars`) is
`eval_eq_firstOriginQuotient_mul` with `c = -4 cos θ`. -/
example : type_of% @eval_divSinβOfCos_firstNumerator_zero := by
  intro M L B β θ
  rw [eval_eq_firstOriginQuotient_mul B (c := -4 * Real.cos θ) (fun b ↦ ?_) β]
  · ring
  · rw [B.firstColumn.velocityTrig_originSupported.eval_divSinβOfCos_angularLaplacianNumerator
        0 b θ, (eval_angularLaplacianNumerator_firstVelocityTrig B b θ).1]
    ring

/-- The polar origin quotient of the angular Laplacian of column 0
(`eval_divSinβOfCos_firstNumerator_one` of `EigenResidual.ExactVars`) is
`eval_eq_firstOriginQuotient_mul` with `c = -2 sin θ`. -/
example : type_of% @eval_divSinβOfCos_firstNumerator_one := by
  intro M L B β θ
  rw [eval_eq_firstOriginQuotient_mul B (c := -2 * Real.sin θ) (fun b ↦ ?_) β]
  · ring
  · rw [B.firstColumn.velocityTrig_originSupported.eval_divSinβOfCos_angularLaplacianNumerator
        1 b θ, (eval_angularLaplacianNumerator_firstVelocityTrig B b θ).2.1]
    ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
