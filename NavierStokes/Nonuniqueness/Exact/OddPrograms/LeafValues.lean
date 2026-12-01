/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactLeaves
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.AngularColumns

/-!
# The values of the ten series of a stored odd field

## Motivation

The exact leaves `3` to `12` of the row expressions of the residual of a stored odd field of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) are rows of coefficients in
`θ`, built from first-stage values and fixed angular rows (`fieldValueRow`, `fieldWeightedRow`,
`fieldDθRow`, `fieldQuotRow`). Which functions of `θ` are their series, in terms of the tables
of the field?

## The idea

A stored odd field has two parts. Column `0` is `f(β) cos θ`, `g(β) sin θ`, `0`, with `f` and
`g` sums of `cos ((2m+1)β)`. The columns `l ≥ 1` and the swirl are the tables
`B.laterVelocityTrig`, sums of `sin ((2m+2)β)` times the angular functions. A first-stage value
uses the modes of column `0` for `l = 0` and the modes of the later columns otherwise. So a sum
over the columns of stage values times numbers `G_l` is the sum over column `0` times `G_0`
plus the same sum for the arrays with column `0` set to zero (`sum_columnSum_ite_mul`, with
its cases `sum_stageValue_zero_mul`, `sum_stageValue_one_mul`). The second sum is the value
of a table of the later columns: the
table itself, its derivative in `β` (a derivative is unique), its derivative in `θ`, or a
quotient, which is found where the divisor is not zero and then everywhere by continuity
(`eval_dβ_eq_sum_columnSum`, `eval_eq_sum_columnSum_of_mul`). The series of a leaf is then one
of these sums, because the fixed angular rows are the Laurent rows of the angular functions.

## Main results

All for every stored odd field `B`, every `β` and every `θ`; no condition on `sin β`, `cos β`
or `sin θ` (scope: all).

* `hasDerivAt_columnSum`, `continuous_columnSum`, `mul_columnSum`, `columnSum_ite_zero` (all
  arrays, all mode families): the calculus of a column sum.
* `eval_dβ_eq_sum_columnSum`, `eval_eq_sum_columnSum_of_mul` (all real tables with a value
  `∑_l columnSum a κ l β · g_l(θ)`): the `β` derivative, and any quotient table.
* `eval_laterVelocityTrig_zero_eq_sum`, `_one_eq_sum`, `_two_eq_sum`: the tables of the later
  columns as sums of column sums.
* `sum_columnSum_ite_mul` (all arrays, all pairs of mode families, all numbers `G_l`): the
  split of a sum of column sums into column `0` and the later columns;
  `sum_stageValue_zero_mul`, `sum_stageValue_one_mul` (all kinds, all numbers `G_l`): its cases
  for the radial and for the overwritten polar array.
* `sum_stageValue_zero_value` to `sum_stageValue_two_swirlQuot` (sixteen statements): the sums
  of stage values against the angular functions are column `0` in closed form plus values of
  the tables of the later columns.
* `laurentCos_fieldValueRow_zero` to `laurentCos_fieldQuotRow` (ten statements): the series of
  the leaves `3` to `12`.
* `isLaurentSymm_fieldValueRow_zero` to `isLaurentSymm_twoCosRow` (twenty statements): the
  symmetry of every row that a leaf is built from.

## Relations

The closed form of column `0` is `EigenResidual.firstColumnSum`, and
`EigenResidual.eval_firstVelocityTrig_zero`, `_one`, `_two` with their derivatives
(`ExactCert/EigenResidual/ExactVars.lean`) say that the first terms of the statements here are
the values of the tables `B.firstColumn.velocityTrig` and of their derivatives. The right
sides are the node variables `14` to `49` of `EigenResidual.eigenExactVars`. The tables of the
later columns are `Eigenpair.CandidateCoefficients.laterVelocityTrig` with
`SineTrig.eval_radialTable`, `eval_polarTable`, `eval_swirlTable` (`Exact/Odd/SineTables.lean`).
Level 8 has the same ten statements for its own odd layout (`Determinant.laurentCos_fieldU_zero`
to `laurentCos_fieldQ`, `Determinant/ResidualLaurent.lean`) and for the even layout
(`EvenResidual.laurentCos_evFieldU_zero` and its companions). The angular rows and their series
are `FiniteRank.laurentCos_scalarLaurent` and its companions
(`Profile/FiniteRank/Odd/AngularLaurent.lean`), `Determinant.laurentCos_swirlDivLaurent`.
`FiniteRank.OddCoefficients.eval_dβ_of_eq_sum`, `eval_dθ_of_eq_sum` and
`TrigPoly2.eval_eq_of_mul_eq_mul` carry the derivatives and the quotients;
`Determinant.eval_eq_sum_swirlQuot_of_mul_sin` (`AngularColumns.lean`) the quotient by `sin θ`.
The statements here are used by `FieldOnlyValues.lean` and `ExactValues.lean` of this folder.

## What stays open

The field-only leaves `0, 1, 2` and the leaves `24, 25, 26` are in `FieldOnlyValues.lean`. The
value of the whole expression is in `ExactValues.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis
  firstScalarAngularBasis firstPolarAngularBasis hasDerivAt_scalarAngularBasis)
open NavierStokes.SpectralProfile.CompactifiedTrig (swirlDivSinθ)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination laurentCos_rowCombination
  laurentSin_rowCombination cosMode cosModeDeriv scalarLaurent polarLaurent polarDerivLaurent
  swirlLaurent swirlDerivLaurent pressureLaurent laurentCos_scalarLaurent
  laurentSin_polarLaurent laurentSin_swirlLaurent laurentCos_swirlDerivLaurent)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 swirlQuot swirlDivLaurent
  swirlLapLaurent pressModeQuot pressureDerivLaurent)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (firstColumnSum originQuotientMode)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (twoCosRow)
open CAS.Analysis (oddCosineQuotient)

/-! ### The calculus of a column sum -/

/-- A column sum has the derivative that is the column sum with the derivatives of the
functions, at every `β`. For all arrays and all functions `κ_m` with derivatives `κ'_m`. -/
theorem hasDerivAt_columnSum {n L : ℕ} (a : Fin n → Fin L → ℝ) {κ κ' : ℕ → ℝ → ℝ}
    (h : ∀ m β, HasDerivAt (κ m) (κ' m β) β) (l : Fin L) (β : ℝ) :
    HasDerivAt (columnSum a κ l) (columnSum a κ' l β) β := by
  unfold columnSum
  exact HasDerivAt.fun_sum fun m _ ↦ (h m β).const_mul _

/-- A column sum with continuous functions is continuous in `β`. For all arrays. -/
theorem continuous_columnSum {n L : ℕ} (a : Fin n → Fin L → ℝ) {κ : ℕ → ℝ → ℝ}
    (h : ∀ m, Continuous (κ m)) (l : Fin L) : Continuous (columnSum a κ l) := by
  unfold columnSum
  exact continuous_finsetSum _ fun m _ ↦ continuous_const.mul (h m)

/-- A number `x` times a column sum is the column sum with the functions `ψ`, if
`x κ_m(β) = ψ_m(β)` for every `m`. For all arrays. -/
theorem mul_columnSum {n L : ℕ} (a : Fin n → Fin L → ℝ) {κ ψ : ℕ → ℝ → ℝ} {β x : ℝ}
    (h : ∀ m, x * κ m β = ψ m β) (l : Fin L) : x * columnSum a κ l β = columnSum a ψ l β := by
  unfold columnSum
  rw [mul_sum]
  exact sum_congr rfl fun m _ ↦ by rw [mul_left_comm, h m]

/-- The column sums of an array with column `0` set to zero: zero in column `0`, the column
sum of the array in every other column. For all arrays and all functions. -/
theorem columnSum_ite_zero {n L : ℕ} (a : Fin n → Fin L → ℝ) (κ : ℕ → ℝ → ℝ) (l : Fin L)
    (β : ℝ) :
    columnSum (fun m l ↦ if l.val = 0 then 0 else a m l) κ l β =
      if l.val = 0 then 0 else columnSum a κ l β := by
  unfold columnSum
  by_cases hl : l.val = 0
  · rw [ite_eq_left hl]
    exact sum_eq_zero fun m _ ↦ by simp only [hl, ↓reduceIte, zero_mul]
  · rw [ite_eq_right hl]
    exact sum_congr rfl fun m _ ↦ by simp only [hl, ↓reduceIte]

/-- The derivative `(2m+2) cos ((2m+2)β)` of `sin ((2m+2)β)` has the derivative
`-(2m+2)² sin ((2m+2)β)`, at every `β`. The first derivative is level 8's
`Determinant.hasDerivAt_pressMode`. -/
theorem hasDerivAt_evenModeDeriv (m : ℕ) (β : ℝ) :
    HasDerivAt (evenModeDeriv m) (evenModeDeriv2 m β) β := by
  have h := (((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 2)).cos).const_mul
    (2 * (m : ℝ) + 2)
  rw [show evenModeDeriv m = fun x ↦ (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * id x)
    from rfl]
  convert h using 1
  simp only [evenModeDeriv2, id_eq]
  ring

/-- The quotient `sin ((2m+2)β) / cos β`, a sine polynomial, is continuous. -/
theorem continuous_pressModeQuot (m : ℕ) : Continuous (pressModeQuot m) := by
  unfold pressModeQuot
  fun_prop

/-! ### Tables whose values are sums of column sums -/

section Separable

variable {Mβ Mθ Nβ Nθ n L : ℕ} {p : TrigPoly2 Mβ Mθ ℝ} {a : Fin n → Fin L → ℝ}
  {κ : ℕ → ℝ → ℝ} {g : Fin L → ℝ → ℝ}

/-- **The `β` derivative of a table that is a sum of column sums.** If a real table has the
value `∑_l columnSum a κ l β · g_l(θ)` at every point and each `κ_m` has the derivative `κ'_m`,
then its `β` derivative has the value `∑_l columnSum a κ' l β · g_l(θ)` at every point. For all
tables, arrays, mode families and functions `g_l`. It is
`FiniteRank.OddCoefficients.eval_dβ_of_eq_sum` with `hasDerivAt_columnSum`. -/
theorem eval_dβ_eq_sum_columnSum (hp : ∀ β θ, p.eval β θ = ∑ l, columnSum a κ l β * g l θ)
    {κ' : ℕ → ℝ → ℝ} (hκ : ∀ m β, HasDerivAt (κ m) (κ' m β) β) (β θ : ℝ) :
    p.dβ.eval β θ = ∑ l, columnSum a κ' l β * g l θ :=
  FiniteRank.OddCoefficients.eval_dβ_of_eq_sum _ _ _ _ _ hp
    (fun l β ↦ hasDerivAt_columnSum a hκ l β) β θ

/-- **A quotient table of a table that is a sum of column sums.** Let `w` be a function that
is not zero on a dense set and `q` a real table with `q(β, θ) w(β) = p(β, θ)` at every point.
If `p` has the value `∑_l columnSum a κ l β · g_l(θ)` at every point and `κq_m` are continuous
functions with `w(β) κq_m(β) = κ_m(β)`, then `q` has the value
`∑_l columnSum a κq l β · g_l(θ)` at every point, also where `w` vanishes. For all tables,
arrays and mode families; `w` is `sin` or `cos` in the uses. -/
theorem eval_eq_sum_columnSum_of_mul {q : TrigPoly2 Nβ Nθ ℝ} {w : ℝ → ℝ}
    (hw : Dense {x : ℝ | w x ≠ 0}) (hq : ∀ β θ, q.eval β θ * w β = p.eval β θ)
    (hp : ∀ β θ, p.eval β θ = ∑ l, columnSum a κ l β * g l θ) {κq : ℕ → ℝ → ℝ}
    (hκ : ∀ m β, w β * κq m β = κ m β) (hc : ∀ m, Continuous (κq m)) (β θ : ℝ) :
    q.eval β θ = ∑ l, columnSum a κq l β * g l θ := by
  have hcont : Continuous fun b ↦ ∑ l, columnSum a κq l b * g l θ :=
    continuous_finsetSum _ fun l _ ↦ (continuous_columnSum a hc l).mul continuous_const
  refine eval_eq_of_mul_eq_mul hw hcont (fun b ↦ ?_) β
  rw [hq, hp, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_right_comm, mul_comm (columnSum a κq l b),
    mul_columnSum a (κ := κq) (ψ := κ) (β := b) (x := w b) (fun m ↦ hκ m b)]

end Separable

variable {M L : ℕ} (B : SpectralProfile.Eigenpair.CandidateCoefficients M L)

/-! ### The tables of the later columns as sums of column sums -/

/-- The radial table of the later columns is `∑_l columnSum laterRadial evenMode l β · S_l(θ)`,
with the zonal harmonics `S_l` (`scalarAngularBasis`), at every point. This is
`SineTrig.eval_radialTable` with the column sums named. -/
theorem eval_laterVelocityTrig_zero_eq_sum (β θ : ℝ) :
    (B.laterVelocityTrig 0).eval β θ =
      ∑ l, columnSum B.laterRadial evenMode l β * scalarAngularBasis L l θ := by
  rw [SpectralProfile.Eigenpair.CandidateCoefficients.laterVelocityTrig, Matrix.cons_val_zero]
  exact SpectralProfile.Eigenpair.SineTrig.eval_radialTable B.laterRadial β θ

/-- The polar table of the later columns is `∑_l columnSum laterPolar evenMode l β · Π_l(θ)`,
with the polar angular functions `Π_l = -S_l'` (`polarAngularBasis`), at every point. -/
theorem eval_laterVelocityTrig_one_eq_sum (β θ : ℝ) :
    (B.laterVelocityTrig 1).eval β θ =
      ∑ l, columnSum B.laterPolar evenMode l β * polarAngularBasis L l θ := by
  rw [SpectralProfile.Eigenpair.CandidateCoefficients.laterVelocityTrig, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  exact SpectralProfile.Eigenpair.SineTrig.eval_polarTable B.laterPolar β θ

/-- The swirl table is `∑_l columnSum swirl evenMode l β · sin ((2l+2)θ)`, at every point. -/
theorem eval_laterVelocityTrig_two_eq_sum (β θ : ℝ) :
    (B.laterVelocityTrig 2).eval β θ =
      ∑ l : Fin L, columnSum B.swirl evenMode l β * Real.sin ((2 * (l : ℝ) + 2) * θ) := by
  rw [SpectralProfile.Eigenpair.CandidateCoefficients.laterVelocityTrig]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [SpectralProfile.Eigenpair.SineTrig.eval_swirlTable, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [columnSum, sum_mul]
  rfl

/-! ### The first-stage values by column -/

/-- A sum over column `0` is the sum over the columns of the column sums of column `0`. -/
theorem firstColumnSum_eq_sum {n : ℕ} (a : Fin n → Fin L → ℝ) (κ : ℕ → ℝ → ℝ) (β : ℝ) :
    firstColumnSum a κ β = ∑ l : Fin L, if l.val = 0 then columnSum a κ l β else 0 :=
  rfl

/-- **A sum of column sums with other functions in column `0` splits into column `0` and the
later columns.** For all arrays `a`, all functions `κ₀` (read in column `0`) and `κ` (read in
the other columns), every `β` and all numbers `G_l` whose value in column `0` is `x`: the sum
over the columns of the column sum times `G_l` is the sum over column `0` against `κ₀`, times
`x`, plus the sum over the columns of the array with column `0` set to zero against `κ`. -/
theorem sum_columnSum_ite_mul {n : ℕ} (a : Fin n → Fin L → ℝ) (κ₀ κ : ℕ → ℝ → ℝ) (β : ℝ)
    {G : Fin L → ℝ} {x : ℝ} (hG : ∀ l : Fin L, l.val = 0 → G l = x) :
    ∑ l : Fin L, columnSum a (if (l : ℕ) = 0 then κ₀ else κ) l β * G l =
      firstColumnSum a κ₀ β * x +
        ∑ l, columnSum (fun m l ↦ if l.val = 0 then 0 else a m l) κ l β * G l := by
  rw [firstColumnSum_eq_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [columnSum_ite_zero]
  by_cases hl : l.val = 0
  · simp only [hl, ↓reduceIte]
    rw [zero_mul, add_zero, hG l hl]
  · simp only [hl, ↓reduceIte]
    rw [zero_mul, zero_add]

/-- **A sum of radial stage values splits into column `0` and the later columns.** For every
kind `t`, every `β` and all numbers `G_l` whose value in column `0` is `x`:
`∑_l stageValue 0 t l β · G_l` is the sum over column `0` of the radial array against the
modes of column `0`, times `x`, plus the sum over the columns of the radial array without
column `0` against the modes of the later columns. The case of `sum_columnSum_ite_mul` for
the radial array. -/
theorem sum_stageValue_zero_mul (t : StageKind) (β : ℝ) {G : Fin L → ℝ} {x : ℝ}
    (hG : ∀ l : Fin L, l.val = 0 → G l = x) :
    ∑ l, stageValue B 0 t l β * G l =
      firstColumnSum B.radial (firstMode M t) β * x +
        ∑ l, columnSum B.laterRadial (laterMode t) l β * G l :=
  sum_columnSum_ite_mul B.radial (firstMode M t) (laterMode t) β hG

/-- **A sum of polar stage values splits into column `0` and the later columns.** The case of
`sum_columnSum_ite_mul` for the overwritten polar array. -/
theorem sum_stageValue_one_mul (t : StageKind) (β : ℝ) {G : Fin L → ℝ} {x : ℝ}
    (hG : ∀ l : Fin L, l.val = 0 → G l = x) :
    ∑ l, stageValue B 1 t l β * G l =
      firstColumnSum B.overwrittenPolar (firstMode M t) β * x +
        ∑ l, columnSum B.laterPolar (laterMode t) l β * G l :=
  sum_columnSum_ite_mul B.overwrittenPolar (firstMode M t) (laterMode t) β hG

/-- The derivative of the polar angular function of column `0` is `cos θ`: the function is
`sin θ` there, and a derivative is unique. -/
theorem laurentCos_polarDerivLaurent_of_val_eq_zero (l : Fin L) (hl : l.val = 0) (θ : ℝ) :
    laurentCos (2 * L) (polarDerivLaurent L l) θ = Real.cos θ := by
  have h := FiniteRank.hasDerivAt_polarAngularBasis l θ
  rw [show polarAngularBasis L l = Real.sin from funext (firstPolarAngularBasis l hl)] at h
  exact h.unique (Real.hasDerivAt_sin θ)

/-! ### The sums of radial stage values against the angular functions -/

/-- The radial values: `∑_l stageValue 0 value l β · S_l(θ) = f(β) cos θ + V_0(β, θ)`, column
`0` in closed form plus the radial table of the later columns. -/
theorem sum_stageValue_zero_value (β θ : ℝ) :
    ∑ l, stageValue B 0 .value l β * scalarAngularBasis L l θ =
      firstColumnSum B.radial cosMode β * Real.cos θ + (B.laterVelocityTrig 0).eval β θ := by
  rw [eval_laterVelocityTrig_zero_eq_sum]
  exact sum_stageValue_zero_mul B .value β (G := fun l ↦ scalarAngularBasis L l θ)
    fun l hl ↦ firstScalarAngularBasis l hl θ

/-- The radial `β` derivatives: `∑_l stageValue 0 deriv l β · S_l(θ) = f'(β) cos θ + ∂_β V_0`. -/
theorem sum_stageValue_zero_deriv (β θ : ℝ) :
    ∑ l, stageValue B 0 .deriv l β * scalarAngularBasis L l θ =
      firstColumnSum B.radial cosModeDeriv β * Real.cos θ +
        (B.laterVelocityTrig 0).dβ.eval β θ := by
  rw [eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_zero_eq_sum B) (κ' := evenModeDeriv)
    (fun m b ↦ Determinant.hasDerivAt_pressMode m b) β θ]
  exact sum_stageValue_zero_mul B .deriv β (G := fun l ↦ scalarAngularBasis L l θ)
    fun l hl ↦ firstScalarAngularBasis l hl θ

/-- The radial second `β` derivatives:
`∑_l stageValue 0 deriv2 l β · S_l(θ) = f''(β) cos θ + ∂_β² V_0`. -/
theorem sum_stageValue_zero_deriv2 (β θ : ℝ) :
    ∑ l, stageValue B 0 .deriv2 l β * scalarAngularBasis L l θ =
      firstColumnSum B.radial cosModeDeriv2 β * Real.cos θ +
        (B.laterVelocityTrig 0).dβ.dβ.eval β θ := by
  rw [eval_dβ_eq_sum_columnSum (eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_zero_eq_sum B)
    (κ' := evenModeDeriv) fun m b ↦ Determinant.hasDerivAt_pressMode m b)
    (κ' := evenModeDeriv2) (fun m b ↦ hasDerivAt_evenModeDeriv m b) β θ]
  exact sum_stageValue_zero_mul B .deriv2 β (G := fun l ↦ scalarAngularBasis L l θ)
    fun l hl ↦ firstScalarAngularBasis l hl θ

/-- The radial quotients by `cos β`:
`∑_l stageValue 0 divCos l β · S_l(θ) = (f / cos β)(β) cos θ + V_0 / cos β`, with the quotient
table `divCosβ` of the radial table of the later columns. -/
theorem sum_stageValue_zero_divCos (β θ : ℝ) :
    ∑ l, stageValue B 0 .divCos l β * scalarAngularBasis L l θ =
      firstColumnSum B.radial oddCosineQuotient β * Real.cos θ +
        (divCosβ (B.laterVelocityTrig 0)).eval β θ := by
  rw [eval_eq_sum_columnSum_of_mul dense_cos_ne_zero
    (fun b t ↦ eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even 0) b t)
    (eval_laterVelocityTrig_zero_eq_sum B) (κq := pressModeQuot)
    (fun m b ↦ Determinant.cos_mul_pressModeQuot m b) continuous_pressModeQuot β θ]
  exact sum_stageValue_zero_mul B .divCos β (G := fun l ↦ scalarAngularBasis L l θ)
    fun l hl ↦ firstScalarAngularBasis l hl θ

/-- The radial `θ` derivatives:
`∑_l stageValue 0 value l β · (-Π_l(θ)) = -f(β) sin θ + ∂_θ V_0`. -/
theorem sum_stageValue_zero_dθ (β θ : ℝ) :
    ∑ l, stageValue B 0 .value l β * -polarAngularBasis L l θ =
      firstColumnSum B.radial cosMode β * -Real.sin θ +
        (B.laterVelocityTrig 0).dθ.eval β θ := by
  rw [FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ _ _
    (eval_laterVelocityTrig_zero_eq_sum B) (fun l t ↦ hasDerivAt_scalarAngularBasis L l t) β θ]
  exact sum_stageValue_zero_mul B .value β (G := fun l ↦ -polarAngularBasis L l θ)
    fun l hl ↦ congrArg Neg.neg (firstPolarAngularBasis l hl θ)

/-! ### The sums of polar stage values against the angular functions -/

/-- The polar values: `∑_l stageValue 1 value l β · Π_l(θ) = g(β) sin θ + V_1(β, θ)`. -/
theorem sum_stageValue_one_value (β θ : ℝ) :
    ∑ l, stageValue B 1 .value l β * polarAngularBasis L l θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ +
        (B.laterVelocityTrig 1).eval β θ := by
  rw [eval_laterVelocityTrig_one_eq_sum]
  exact sum_stageValue_one_mul B .value β (G := fun l ↦ polarAngularBasis L l θ)
    fun l hl ↦ firstPolarAngularBasis l hl θ

/-- The polar `β` derivatives: `∑_l stageValue 1 deriv l β · Π_l(θ) = g'(β) sin θ + ∂_β V_1`. -/
theorem sum_stageValue_one_deriv (β θ : ℝ) :
    ∑ l, stageValue B 1 .deriv l β * polarAngularBasis L l θ =
      firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ +
        (B.laterVelocityTrig 1).dβ.eval β θ := by
  rw [eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_one_eq_sum B) (κ' := evenModeDeriv)
    (fun m b ↦ Determinant.hasDerivAt_pressMode m b) β θ]
  exact sum_stageValue_one_mul B .deriv β (G := fun l ↦ polarAngularBasis L l θ)
    fun l hl ↦ firstPolarAngularBasis l hl θ

/-- The polar second `β` derivatives:
`∑_l stageValue 1 deriv2 l β · Π_l(θ) = g''(β) sin θ + ∂_β² V_1`. -/
theorem sum_stageValue_one_deriv2 (β θ : ℝ) :
    ∑ l, stageValue B 1 .deriv2 l β * polarAngularBasis L l θ =
      firstColumnSum B.overwrittenPolar cosModeDeriv2 β * Real.sin θ +
        (B.laterVelocityTrig 1).dβ.dβ.eval β θ := by
  rw [eval_dβ_eq_sum_columnSum (eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_one_eq_sum B)
    (κ' := evenModeDeriv) fun m b ↦ Determinant.hasDerivAt_pressMode m b)
    (κ' := evenModeDeriv2) (fun m b ↦ hasDerivAt_evenModeDeriv m b) β θ]
  exact sum_stageValue_one_mul B .deriv2 β (G := fun l ↦ polarAngularBasis L l θ)
    fun l hl ↦ firstPolarAngularBasis l hl θ

/-- The polar quotients by `cos β`:
`∑_l stageValue 1 divCos l β · Π_l(θ) = (g / cos β)(β) sin θ + V_1 / cos β`. -/
theorem sum_stageValue_one_divCos (β θ : ℝ) :
    ∑ l, stageValue B 1 .divCos l β * polarAngularBasis L l θ =
      firstColumnSum B.overwrittenPolar oddCosineQuotient β * Real.sin θ +
        (divCosβ (B.laterVelocityTrig 1)).eval β θ := by
  rw [eval_eq_sum_columnSum_of_mul dense_cos_ne_zero
    (fun b t ↦ eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even 1) b t)
    (eval_laterVelocityTrig_one_eq_sum B) (κq := pressModeQuot)
    (fun m b ↦ Determinant.cos_mul_pressModeQuot m b) continuous_pressModeQuot β θ]
  exact sum_stageValue_one_mul B .divCos β (G := fun l ↦ polarAngularBasis L l θ)
    fun l hl ↦ firstPolarAngularBasis l hl θ

/-- The polar `θ` derivatives:
`∑_l stageValue 1 value l β · Π_l'(θ) = g(β) cos θ + ∂_θ V_1`, with the Laurent series of
`Π_l'` (`polarDerivLaurent`). -/
theorem sum_stageValue_one_dθ (β θ : ℝ) :
    ∑ l, stageValue B 1 .value l β * laurentCos (2 * L) (polarDerivLaurent L l) θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.cos θ +
        (B.laterVelocityTrig 1).dθ.eval β θ := by
  rw [FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ _ _
    (eval_laterVelocityTrig_one_eq_sum B)
    (fun l t ↦ FiniteRank.hasDerivAt_polarAngularBasis l t) β θ]
  exact sum_stageValue_one_mul B .value β
    (G := fun l ↦ laurentCos (2 * L) (polarDerivLaurent L l) θ)
    fun l hl ↦ laurentCos_polarDerivLaurent_of_val_eq_zero l hl θ

/-! ### The sums of swirl stage values against the angular functions -/

/-- The swirl values: `∑_l stageValue 2 value l β · sin ((2l+2)θ) = V_2(β, θ)`. Column `0`
has no swirl. -/
theorem sum_stageValue_two_value (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .value l β * Real.sin ((2 * (l : ℝ) + 2) * θ) =
      (B.laterVelocityTrig 2).eval β θ :=
  (eval_laterVelocityTrig_two_eq_sum B β θ).symm

/-- The swirl `β` derivatives: `∑_l stageValue 2 deriv l β · sin ((2l+2)θ) = ∂_β V_2`. -/
theorem sum_stageValue_two_deriv (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .deriv l β * Real.sin ((2 * (l : ℝ) + 2) * θ) =
      (B.laterVelocityTrig 2).dβ.eval β θ :=
  (eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_two_eq_sum B) (κ' := evenModeDeriv)
    (fun m b ↦ Determinant.hasDerivAt_pressMode m b) β θ).symm

/-- The swirl second `β` derivatives:
`∑_l stageValue 2 deriv2 l β · sin ((2l+2)θ) = ∂_β² V_2`. -/
theorem sum_stageValue_two_deriv2 (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .deriv2 l β * Real.sin ((2 * (l : ℝ) + 2) * θ) =
      (B.laterVelocityTrig 2).dβ.dβ.eval β θ :=
  (eval_dβ_eq_sum_columnSum (eval_dβ_eq_sum_columnSum (eval_laterVelocityTrig_two_eq_sum B)
    (κ' := evenModeDeriv) fun m b ↦ Determinant.hasDerivAt_pressMode m b)
    (κ' := evenModeDeriv2) (fun m b ↦ hasDerivAt_evenModeDeriv m b) β θ).symm

/-- The swirl quotients by `cos β`:
`∑_l stageValue 2 divCos l β · sin ((2l+2)θ) = V_2 / cos β`. -/
theorem sum_stageValue_two_divCos (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .divCos l β * Real.sin ((2 * (l : ℝ) + 2) * θ) =
      (divCosβ (B.laterVelocityTrig 2)).eval β θ :=
  (eval_eq_sum_columnSum_of_mul dense_cos_ne_zero
    (fun b t ↦ eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even 2) b t)
    (eval_laterVelocityTrig_two_eq_sum B) (κq := pressModeQuot)
    (fun m b ↦ Determinant.cos_mul_pressModeQuot m b) continuous_pressModeQuot β θ).symm

/-- The swirl `θ` derivatives:
`∑_l stageValue 2 value l β · (2l+2) cos ((2l+2)θ) = ∂_θ V_2`. -/
theorem sum_stageValue_two_dθ (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .value l β *
        ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) =
      (B.laterVelocityTrig 2).dθ.eval β θ :=
  (FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ _ _
    (eval_laterVelocityTrig_two_eq_sum B)
    (fun (l : Fin L) t ↦ Determinant.hasDerivAt_pressMode l t) β θ).symm

/-- The swirl quotient by `sin θ`: `∑_l stageValue 2 value l β · D_l(θ) = V_2 / sin θ`, with
`D_l = 2 ∑_{k ≤ l} cos ((2k+1)θ)` (`swirlQuot`) and the quotient table `swirlDivSinθ`, at every
`θ`. -/
theorem sum_stageValue_two_swirlQuot (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .value l β * swirlQuot l θ =
      (swirlDivSinθ B.laterVelocityTrig).eval β θ :=
  (Determinant.eval_eq_sum_swirlQuot_of_mul_sin
    B.laterVelocityTrig_supported.eval_swirlDivSinθ_mul_sin
    (eval_laterVelocityTrig_two_eq_sum B β) θ).symm

/-! ### The series of the leaves `3` to `12` -/

/-- **Leaf `3`**: the cosine series of `fieldValueRow B 0 β` is the radial table of the field,
`f(β) cos θ` of column `0` plus the radial table of the later columns. -/
theorem laurentCos_fieldValueRow_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldValueRow B 0 β) θ =
      firstColumnSum B.radial cosMode β * Real.cos θ + (B.laterVelocityTrig 0).eval β θ := by
  change laurentCos (2 * L)
    (rowCombination (fun l ↦ stageValue B 0 .value l β) (scalarLaurent L)) θ = _
  rw [← sum_stageValue_zero_value, laurentCos_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]

/-- **Leaf `4`**: the sine series of `fieldValueRow B 1 β` is the polar table of the field,
`g(β) sin θ` of column `0` plus the polar table of the later columns. -/
theorem laurentSin_fieldValueRow_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldValueRow B 1 β) θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ +
        (B.laterVelocityTrig 1).eval β θ := by
  change laurentSin (2 * L)
    (rowCombination (fun l ↦ stageValue B 1 .value l β) (polarLaurent L)) θ = _
  rw [← sum_stageValue_one_value, laurentSin_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]

/-- **Leaf `5`**: the sine series of `fieldValueRow B 2 β` is the swirl table. -/
theorem laurentSin_fieldValueRow_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldValueRow B 2 β) θ = (B.laterVelocityTrig 2).eval β θ := by
  change laurentSin (2 * L)
    (rowCombination (fun l ↦ stageValue B 2 .value l β) (swirlLaurent L)) θ = _
  rw [← sum_stageValue_two_value, laurentSin_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]

/-- **Leaf `6`**: the cosine series of `fieldWeightedRow B 0 β` is `cos β ∂_β U_0 - sin β U_0`
for the radial table `U_0` of the field, column `0` plus the later columns. -/
theorem laurentCos_fieldWeightedRow_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldWeightedRow B 0 β) θ =
      Real.cos β * (firstColumnSum B.radial cosModeDeriv β * Real.cos θ +
          (B.laterVelocityTrig 0).dβ.eval β θ) -
        Real.sin β * (firstColumnSum B.radial cosMode β * Real.cos θ +
          (B.laterVelocityTrig 0).eval β θ) := by
  change laurentCos (2 * L) (rowCombination (fun l ↦ Real.cos β * stageValue B 0 .deriv l β -
    Real.sin β * stageValue B 0 .value l β) (scalarLaurent L)) θ = _
  rw [← sum_stageValue_zero_deriv, ← sum_stageValue_zero_value, laurentCos_rowCombination,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]; ring

/-- **Leaf `7`**: the sine series of `fieldWeightedRow B 1 β` is `cos β ∂_β U_1 - sin β U_1`
for the polar table `U_1` of the field. -/
theorem laurentSin_fieldWeightedRow_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldWeightedRow B 1 β) θ =
      Real.cos β * (firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ +
          (B.laterVelocityTrig 1).dβ.eval β θ) -
        Real.sin β * (firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ +
          (B.laterVelocityTrig 1).eval β θ) := by
  change laurentSin (2 * L) (rowCombination (fun l ↦ Real.cos β * stageValue B 1 .deriv l β -
    Real.sin β * stageValue B 1 .value l β) (polarLaurent L)) θ = _
  rw [← sum_stageValue_one_deriv, ← sum_stageValue_one_value, laurentSin_rowCombination,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- **Leaf `8`**: the sine series of `fieldWeightedRow B 2 β` is `cos β ∂_β U_2 - sin β U_2`
for the swirl table `U_2`. -/
theorem laurentSin_fieldWeightedRow_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldWeightedRow B 2 β) θ =
      Real.cos β * (B.laterVelocityTrig 2).dβ.eval β θ -
        Real.sin β * (B.laterVelocityTrig 2).eval β θ := by
  change laurentSin (2 * L) (rowCombination (fun l ↦ Real.cos β * stageValue B 2 .deriv l β -
    Real.sin β * stageValue B 2 .value l β) (swirlLaurent L)) θ = _
  rw [← sum_stageValue_two_deriv, ← sum_stageValue_two_value, laurentSin_rowCombination,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]; ring

/-- **Leaf `9`**: the sine series of `fieldDθRow B 0 β` is the `θ` derivative of the radial
table of the field, `-f(β) sin θ` of column `0` plus the derivative of the later columns. -/
theorem laurentSin_fieldDθRow_zero (β θ : ℝ) :
    laurentSin (2 * L) (fieldDθRow B 0 β) θ =
      firstColumnSum B.radial cosMode β * -Real.sin θ +
        (B.laterVelocityTrig 0).dθ.eval β θ := by
  change laurentSin (2 * L)
    (rowCombination (fun l ↦ -stageValue B 0 .value l β) (polarLaurent L)) θ = _
  rw [← sum_stageValue_zero_dθ, laurentSin_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- **Leaf `10`**: the cosine series of `fieldDθRow B 1 β` is the `θ` derivative of the polar
table of the field, `g(β) cos θ` of column `0` plus the derivative of the later columns. -/
theorem laurentCos_fieldDθRow_one (β θ : ℝ) :
    laurentCos (2 * L) (fieldDθRow B 1 β) θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.cos θ +
        (B.laterVelocityTrig 1).dθ.eval β θ := by
  change laurentCos (2 * L)
    (rowCombination (fun l ↦ stageValue B 1 .value l β) (polarDerivLaurent L)) θ = _
  rw [← sum_stageValue_one_dθ, laurentCos_rowCombination]

/-- **Leaf `11`**: the cosine series of `fieldDθRow B 2 β` is the `θ` derivative of the swirl
table. -/
theorem laurentCos_fieldDθRow_two (β θ : ℝ) :
    laurentCos (2 * L) (fieldDθRow B 2 β) θ = (B.laterVelocityTrig 2).dθ.eval β θ := by
  change laurentCos (2 * L)
    (rowCombination (fun l ↦ stageValue B 2 .value l β) (swirlDerivLaurent L)) θ = _
  rw [← sum_stageValue_two_dθ, laurentCos_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_swirlDerivLaurent]

/-- **Leaf `12`**: the cosine series of `fieldQuotRow B β` is the swirl table divided by
`sin θ`, the value of the quotient table `swirlDivSinθ`, at every `θ`. -/
theorem laurentCos_fieldQuotRow (β θ : ℝ) :
    laurentCos (2 * L) (fieldQuotRow B β) θ = (swirlDivSinθ B.laterVelocityTrig).eval β θ := by
  rw [← sum_stageValue_two_swirlQuot, fieldQuotRow, laurentCos_rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [Determinant.laurentCos_swirlDivLaurent]

/-! ### The symmetry of the rows -/


/-- The row of the radial values is symmetric: a cosine series. -/
theorem isLaurentSymm_fieldValueRow_zero (β : ℝ) :
    IsLaurentSymm (2 * L) (fieldValueRow B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ FiniteRank.isLaurentSymm_scalarLaurent l) _

/-- The row of the polar values is antisymmetric: a sine series. -/
theorem isLaurentAnti_fieldValueRow_one (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldValueRow B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _

/-- The row of the swirl values is antisymmetric. -/
theorem isLaurentAnti_fieldValueRow_two (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldValueRow B 2 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_swirlLaurent l) _

/-- The row of the weighted radial derivative is symmetric. -/
theorem isLaurentSymm_fieldWeightedRow_zero (β : ℝ) :
    IsLaurentSymm (2 * L) (fieldWeightedRow B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ FiniteRank.isLaurentSymm_scalarLaurent l) _

/-- The row of the weighted polar derivative is antisymmetric. -/
theorem isLaurentAnti_fieldWeightedRow_one (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldWeightedRow B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _

/-- The row of the weighted swirl derivative is antisymmetric. -/
theorem isLaurentAnti_fieldWeightedRow_two (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldWeightedRow B 2 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_swirlLaurent l) _

/-- The row of the `θ` derivative of the radial values is antisymmetric. -/
theorem isLaurentAnti_fieldDθRow_zero (β : ℝ) : IsLaurentAnti (2 * L) (fieldDθRow B 0 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _

/-- The row of the `θ` derivative of the polar values is symmetric. -/
theorem isLaurentSymm_fieldDθRow_one (β : ℝ) : IsLaurentSymm (2 * L) (fieldDθRow B 1 β) :=
  FiniteRank.IsLaurentSymm.rowCombination
    (fun l ↦ FiniteRank.isLaurentSymm_polarDerivLaurent l) _

/-- The row of the `θ` derivative of the swirl values is symmetric. -/
theorem isLaurentSymm_fieldDθRow_two (β : ℝ) : IsLaurentSymm (2 * L) (fieldDθRow B 2 β) :=
  FiniteRank.IsLaurentSymm.rowCombination
    (fun l ↦ FiniteRank.isLaurentSymm_swirlDerivLaurent l) _

/-- The row of the swirl quotient is symmetric. -/
theorem isLaurentSymm_fieldQuotRow (β : ℝ) : IsLaurentSymm (2 * L) (fieldQuotRow B β) :=
  FiniteRank.IsLaurentSymm.rowCombination
    (fun l ↦ Determinant.isLaurentSymm_swirlDivLaurent l) _

/-- The radial field-only row is symmetric. -/
theorem isLaurentSymm_fieldOnlyRow_zero (β : ℝ) : IsLaurentSymm (2 * L) (fieldOnlyRow B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ FiniteRank.isLaurentSymm_scalarLaurent l) _

/-- The polar field-only row is antisymmetric. -/
theorem isLaurentAnti_fieldOnlyRow_one (β : ℝ) : IsLaurentAnti (2 * L) (fieldOnlyRow B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _

/-- The azimuthal field-only row, with its angular Laplacian row, is antisymmetric. -/
theorem isLaurentAnti_fieldOnlyRow_two (β : ℝ) : IsLaurentAnti (2 * L) (fieldOnlyRow B 2 β) :=
  (FiniteRank.IsLaurentAnti.rowCombination
      (fun l ↦ FiniteRank.isLaurentAnti_swirlLaurent l) _).add
    (IsLaurentAnti.smul (FiniteRank.IsLaurentAnti.rowCombination
      (fun l ↦ Determinant.isLaurentAnti_swirlLapLaurent l) _) _)

/-- The row of the weighted radial velocity is symmetric. -/
theorem isLaurentSymm_massRow_zero (β : ℝ) : IsLaurentSymm (2 * L) (massRow B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ FiniteRank.isLaurentSymm_scalarLaurent l) _

/-- The row of the weighted polar velocity is antisymmetric. -/
theorem isLaurentAnti_massRow_one (β : ℝ) : IsLaurentAnti (2 * L) (massRow B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _

/-- The row of the weighted swirl is antisymmetric. -/
theorem isLaurentAnti_massRow_two (β : ℝ) : IsLaurentAnti (2 * L) (massRow B 2 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ FiniteRank.isLaurentAnti_swirlLaurent l) _

/-- The row of the radial pressure gradient is symmetric. -/
theorem isLaurentSymm_pressureGradientRow_zero (β : ℝ) :
    IsLaurentSymm (2 * L) (pressureGradientRow B 0 β) :=
  IsLaurentSymm.smul (FiniteRank.IsLaurentSymm.rowCombination
    (fun l ↦ FiniteRank.isLaurentSymm_pressureLaurent l) _) _

/-- The row of the polar pressure gradient is antisymmetric. -/
theorem isLaurentAnti_pressureGradientRow_one (β : ℝ) :
    IsLaurentAnti (2 * L) (pressureGradientRow B 1 β) :=
  IsLaurentAnti.smul (FiniteRank.IsLaurentAnti.rowCombination
    (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _) _

/-- The row of the azimuthal pressure gradient is the zero row, which is antisymmetric. -/
theorem isLaurentAnti_pressureGradientRow_two (β : ℝ) :
    IsLaurentAnti (2 * L) (pressureGradientRow B 2 β) :=
  fun _ _ ↦ (neg_zero : -(0 : ℝ) = 0).symm

/-- The row `(1, 0, 1)` of `2 cos θ` is symmetric on the window `1`. -/
theorem isLaurentSymm_twoCosRow : IsLaurentSymm 1 twoCosRow := by
  rw [InverseResidual.twoCosRow_eq]
  exact Determinant.isLaurentSymm_cosRow.smul 2

end NavierStokes.Nonuniqueness.Exact.OddPrograms
