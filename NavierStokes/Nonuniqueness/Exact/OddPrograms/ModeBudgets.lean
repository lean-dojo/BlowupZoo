/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BudgetPrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeavesCleared
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.PolarTransposed
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.FrequencyBudgetBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mode families of a stored odd field as trigonometric sums

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
bounds a derivative of high order in `r` of a row of the residual table of a stored odd field
by the frequencies in `β = arctan (r / 22)`. A row is made of sums of stored coefficients
against families of functions of `β`: the modes of the field and of the profile under five
transforms, three-term stencils of them, and fifteen coefficient functions of the vectors.
Which degree does each of these functions have as a trigonometric sum in `β`, and is the sum
of the absolute values of its coefficients at most the natural weight that the kernel checks
of the data already use for it?

## The idea

A trigonometric sum of degree at most `d` whose coefficients add up to at most `A` in absolute
value (`PDE.Analysis.IsTrigSumLE`) is the unit of a frequency budget. Sums, multiples and
products of such functions are such functions again: the bounds add, are multiplied by the
absolute value of the factor, and are multiplied, and the degrees of a product add.

A value or a derivative of a mode is one term. `sin ((2m+2)β)`, `(2m+2) cos ((2m+2)β)` and
`-(2m+2)² sin ((2m+2)β)` have the degree `2m + 2` and the coefficients `1`, `2m + 2` and
`(2m+2)²`, and likewise `cos ((2m+1)β)` and `sin ((2m+1)β)` with `2m + 1`. The quotients are
finite sums. `sin ((2m+2)β) / sin β = 2 ∑_{i ≤ m} cos ((2i+1)β)` and
`sin ((2m+2)β) / cos β = 2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)` have the degree `2m + 1` and
`m + 1` coefficients of absolute value `2`.
`(cos ((2m+1)β) - cos ((2M+3)β)) / sin β = 2 ∑_{m < i ≤ M+1} sin (2iβ)` has the degree
`2M + 2` and `M + 1 - m` coefficients `2`. `cos ((2m+1)β) / cos β` satisfies `Q_0 = 1`,
`Q_(m+1) = 2 cos ((2m+2)β) - Q_m`, so by induction it has the degree `2m` and a coefficient
sum of at most `2m + 1`. These are the degrees `laterDegree`, `firstDegree` and the weights
`laterWeight 1`, `firstWeight M 1` of the two families of a field.

A stencil `w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` with natural weights has the largest of the
three degrees, and its bound is the same stencil of the bounds with all signs `+`. A merged
family has the degree and the bound of the family of its index. So the family of the polar
first stage has the degrees `polarDegree` and the weights `polarStageWeight`.

The coefficient functions are constants, multiples of `sin β` and of `cos β`, `22 sin β cos β`,
`-22 sin² β` and three polynomials of degree `4` in `sin β` and `cos β`. With
`sin β cos β = sin 2β / 2`, `sin² β = (1 - cos 2β) / 2`, `cos² β = (1 + cos 2β) / 2`, products
of these, and `sin β cos³ β = sin 2β / 4 + sin 4β / 8`, the three polynomials have the bounds
`σ²/4 + 9/8`, `σ²/2 + 5/2` and `3/8`, term by term.

## Main results

* `isTrigSumLE_evenMode`, `isTrigSumLE_evenModeDeriv`, `isTrigSumLE_evenModeDeriv2`,
  `isTrigSumLE_evenModeQuot`, `isTrigSumLE_pressModeQuot`, `isTrigSumLE_cosMode`,
  `isTrigSumLE_cosModeDeriv`, `isTrigSumLE_cosModeDeriv2`, `isTrigSumLE_originQuotientMode`,
  `isTrigSumLE_oddCosineQuotient` (all `m`, all `M`): the ten functions of the two families of
  a field, each with its degree and its natural weight.
* `isTrigSumLE_laterMode`, `isTrigSumLE_firstMode` (all transforms `t`, all `m`; the family of
  column `0` for `m ≤ M`): the two families with the degrees `laterDegree t`, `firstDegree M t`
  and the weights `laterWeight 1 t`, `firstWeight M 1 t`.
* `isTrigSumLE_mergedMode`, `isTrigSumLE_stencilMode`, `isTrigSumLE_polarMode` (all families
  with degrees and natural bounds, all natural weights of a stencil): the merged family, the
  stencil of a family, and the family of the polar first stage.
* `coefFun`, `coefNorm` (definitions), `isTrigSumLE_coefFun` (the scale `22`, every `lam` with
  `|lam| ≤ Λ`, all codes), `coefNorm_eq_coefNorm8_div` (all codes); with `isTrigSumLE_nodeU`,
  `isTrigSumLE_nodeD1` (all scales `σ`) and `isTrigSumLE_nodeD2`.
* `isTrigSumLE_sinMode`, `isTrigSumLE_sinModeDeriv`, `isTrigSumLE_profTransposed` (all families
  with degrees and natural bounds), `isTrigSumLE_profTransposed_sinMode`,
  `isTrigSumLE_profTransposed_sinModeDeriv` (all indices): the families of the profile.

## Relations

`IsTrigSumLE` with `mono`, `add`, `sum`, `const_mul`, `mul`, `congr`, `abs_apply_le`,
`isTrigSumLE_cos`, `isTrigSumLE_sin`, `isTrigSumLE_const`, `isTrigSumLE_zero`,
`isTrigSumLE_cos_sq`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/FrequencyBudget.lean`), and
`isTrigSumLE_real_sin`, `isTrigSumLE_real_cos`, `isTrigSumLE_sin_sq`,
`isTrigSumLE_sin_mul_cos`, `isTrigSumLE_sin_mul_cos_pow_three`, `IsTrigSumLE.neg`, and the two
statements about one term whose frequency is written as a real number,
`isTrigSumLE_const_mul_cos`, `isTrigSumLE_const_mul_sin` (`FrequencyBudgetBands.lean`), carry
the proofs.

The functions are `EvenResidual.evenMode`, `evenModeDeriv`, `evenModeDeriv2`, `evenModeQuot`
(`EvenResidual/FieldRows.lean`), `Determinant.pressModeQuot`
(`Determinant/ResidualPressure.lean`), `FiniteRank.cosMode`, `cosModeDeriv`
(`Profile/FiniteRank/Odd/RowForms.lean`), `Determinant.cosModeDeriv2`
(`Determinant/FieldLaurent.lean`), `EigenResidual.originQuotientMode`
(`ExactCert/EigenResidual/ExactVars.lean`), SymLean's `CAS.Analysis.oddCosineQuotient`,
`Determinant.sinMode`, `sinModeDeriv` (`Determinant/ProfileLaurent.lean`) and
`InverseResidual.profTransposed` (`Exact/InverseResidual/PolarTransposed.lean`). The families
are `firstMode`, `laterMode` (`ExactLeaves.lean`) at `stageKind` (`StageNear.lean`),
`mergedMode`, `stencilMode` with `cast_stencilWeight`, `profTransposed_eq_stencilMode`
(`StageModes.lean`) and `polarMode` (`StageExact.lean`). The degrees `laterDegree`,
`firstDegree`, `stencilDegree`, `polarDegree`, `coefDegree` and the numbers `coefNorm8` are
programs of `BudgetPrograms.lean`; the weights are `laterWeight`, `firstWeight`,
`stencilWeight`, `polarStageWeight` (`StageWeights.lean`) and `InverseResidual.stageWOne` to
`stageWPolarDeriv` (`Exact/InverseResidual/OperatorStageChecks.lean`), those of the records
`ModesNear` of `NodeRecords.lean` and of the kernel checks of the caps. The node polynomials
are `InverseResidual.nodeU`, `nodeD1`, `nodeD2`
(`Exact/InverseResidual/OperatorLeavesCleared.lean`).

The sizes of the same functions at one `β`, `InverseResidual.abs_evenMode_le` to
`abs_profTransposed_sinModeDeriv_le` (`Exact/InverseResidual/OperatorStageEntries.lean`) and
`Determinant.abs_pressModeQuot_le` (`Determinant/ResidualStageBounds.lean`), are cases: an
`example` derives each from the trigonometric sum by `IsTrigSumLE.abs_apply_le`. The sizes
`abs_cosModeDeriv2_le`, `abs_originQuotientMode_le`, `abs_oddCosineQuotient_le` of
`NodeRecords.lean` follow in the same way; this module does not import `NodeRecords.lean`, so
no `example` is given for them.

`StageBudgets.lean` uses the families of the sources and the coefficient functions for the
budgets of the exact vectors of a field.

## What stays open

No budget of a first stage, of a vector or of a leaf is stated here. The bounds are sums of
absolute values, term by term, and are not the smallest ones: the weight `2M + 4` of the
quotient by `sin β` of column `0` stands for the coefficient sum `2 (M + 1 - m)`, and the two
terms in `sin 2β` of the node polynomial of the velocity are bounded one by one.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis Finset
open CAS.Analysis (oddCosineQuotient)
open NavierStokes.SpectralProfile.Eigenpair (evenSineMode)
open NavierStokes.Nonuniqueness.FiniteRank (cosMode cosModeDeriv)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 pressModeQuot sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (originQuotientMode)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (profTransposed nodeU nodeD1 nodeD2
  stageWOne stageWDeriv stageWDeriv2 stageWOdd stageWPolar stageWPolarDeriv cast_stageWOne
  cast_stageWDeriv cast_stageWDeriv2 cast_stageWOdd cast_stageWPolar cast_stageWPolarDeriv)

/-! ### The family of the columns `l ≥ 1`, of the swirl and of the pressure -/

/-- `sin ((2m+2)β)` is a trigonometric sum of degree `2m + 2` with the bound `1`, the weight
`stageWOne m`, for every `m`. -/
theorem isTrigSumLE_evenMode (m : ℕ) : IsTrigSumLE (evenMode m) (2 * m + 2) (stageWOne m) := by
  have hb : |(1 : ℝ)| = ((stageWOne m : ℕ) : ℝ) := by rw [abs_one, cast_stageWOne]
  exact ((isTrigSumLE_const_mul_sin 1 (2 * m + 2) (ω := 2 * (m : ℝ) + 2) (by push_cast; ring)
    le_rfl).mono le_rfl (le_of_eq hb)).congr fun _ ↦ (one_mul _).symm

/-- `(2m+2) cos ((2m+2)β)` is a trigonometric sum of degree `2m + 2` with the bound `2m + 2`,
the weight `stageWDeriv m`, for every `m`. -/
theorem isTrigSumLE_evenModeDeriv (m : ℕ) :
    IsTrigSumLE (evenModeDeriv m) (2 * m + 2) (stageWDeriv m) := by
  have hb : |2 * (m : ℝ) + 2| = ((stageWDeriv m : ℕ) : ℝ) := by
    rw [cast_stageWDeriv]
    exact abs_of_nonneg (by positivity)
  exact (isTrigSumLE_const_mul_cos (2 * (m : ℝ) + 2) (2 * m + 2) (ω := 2 * (m : ℝ) + 2)
    (by push_cast; ring) le_rfl).mono le_rfl (le_of_eq hb)

/-- `-(2m+2)² sin ((2m+2)β)` is a trigonometric sum of degree `2m + 2` with the bound
`(2m+2)²`, the weight `stageWDeriv2 m`, for every `m`. -/
theorem isTrigSumLE_evenModeDeriv2 (m : ℕ) :
    IsTrigSumLE (evenModeDeriv2 m) (2 * m + 2) (stageWDeriv2 m) := by
  have hb : |-(2 * (m : ℝ) + 2) ^ 2| = ((stageWDeriv2 m : ℕ) : ℝ) := by
    rw [cast_stageWDeriv2, abs_neg]
    exact abs_of_nonneg (by positivity)
  exact (isTrigSumLE_const_mul_sin (-(2 * (m : ℝ) + 2) ^ 2) (2 * m + 2)
    (ω := 2 * (m : ℝ) + 2) (by push_cast; ring) le_rfl).mono le_rfl (le_of_eq hb)

/-- The quotient `sin ((2m+2)β) / sin β`, the sum `2 ∑_{i ≤ m} cos ((2i+1)β)`, is a
trigonometric sum of degree `2m + 1` with the bound `2m + 2`, the weight `stageWDeriv m`, for
every `m`. -/
theorem isTrigSumLE_evenModeQuot (m : ℕ) :
    IsTrigSumLE (evenModeQuot m) (2 * m + 1) (stageWDeriv m) := by
  have h : IsTrigSumLE (fun β ↦ ∑ i ∈ range (m + 1), 2 * Real.cos ((2 * (i : ℝ) + 1) * β))
      (2 * m + 1) (∑ _i ∈ range (m + 1), |(2 : ℝ)|) :=
    IsTrigSumLE.sum fun i hi ↦ isTrigSumLE_const_mul_cos 2 (2 * i + 1)
      (ω := 2 * (i : ℝ) + 1) (by push_cast; ring) (by have := mem_range.mp hi; omega)
  have hb : ∑ _i ∈ range (m + 1), |(2 : ℝ)| = ((stageWDeriv m : ℕ) : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul, abs_two, cast_stageWDeriv]
    push_cast
    ring
  exact h.mono le_rfl (le_of_eq hb)

/-- The quotient `sin ((2m+2)β) / cos β`, the sum `2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)`, is a
trigonometric sum of degree `2m + 1` with the bound `2m + 2`, the weight `stageWDeriv m`, for
every `m`. -/
theorem isTrigSumLE_pressModeQuot (m : ℕ) :
    IsTrigSumLE (pressModeQuot m) (2 * m + 1) (stageWDeriv m) := by
  have h : IsTrigSumLE
      (fun β ↦ ∑ k ∈ range (m + 1), 2 * (-1) ^ (m - k) * Real.sin ((2 * (k : ℝ) + 1) * β))
      (2 * m + 1) (∑ k ∈ range (m + 1), |2 * (-1 : ℝ) ^ (m - k)|) :=
    IsTrigSumLE.sum fun k hk ↦ isTrigSumLE_const_mul_sin (2 * (-1) ^ (m - k)) (2 * k + 1)
      (ω := 2 * (k : ℝ) + 1) (by push_cast; ring) (by have := mem_range.mp hk; omega)
  have h2 : ∀ k ∈ range (m + 1), |2 * (-1 : ℝ) ^ (m - k)| = 2 := fun _ _ ↦ by
    rw [abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hb : ∑ k ∈ range (m + 1), |2 * (-1 : ℝ) ^ (m - k)| = ((stageWDeriv m : ℕ) : ℝ) := by
    rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul, cast_stageWDeriv]
    push_cast
    ring
  exact h.mono le_rfl (le_of_eq hb)

/-! ### The family of column `0` -/

/-- `cos ((2m+1)β)` is a trigonometric sum of degree `2m + 1` with the bound `1`, the weight
`stageWOne m`, for every `m`. -/
theorem isTrigSumLE_cosMode (m : ℕ) : IsTrigSumLE (cosMode m) (2 * m + 1) (stageWOne m) := by
  have hb : |(1 : ℝ)| = ((stageWOne m : ℕ) : ℝ) := by rw [abs_one, cast_stageWOne]
  exact ((isTrigSumLE_const_mul_cos 1 (2 * m + 1) (ω := 2 * (m : ℝ) + 1) (by push_cast; ring)
    le_rfl).mono le_rfl (le_of_eq hb)).congr fun _ ↦ (one_mul _).symm

/-- `-(2m+1) sin ((2m+1)β)` is a trigonometric sum of degree `2m + 1` with the bound `2m + 1`,
the weight `stageWOdd m`, for every `m`. -/
theorem isTrigSumLE_cosModeDeriv (m : ℕ) :
    IsTrigSumLE (cosModeDeriv m) (2 * m + 1) (stageWOdd m) := by
  have hb : |-(2 * (m : ℝ) + 1)| = ((stageWOdd m : ℕ) : ℝ) := by
    rw [cast_stageWOdd, abs_neg]
    exact abs_of_nonneg (by positivity)
  exact (isTrigSumLE_const_mul_sin (-(2 * (m : ℝ) + 1)) (2 * m + 1) (ω := 2 * (m : ℝ) + 1)
    (by push_cast; ring) le_rfl).mono le_rfl (le_of_eq hb)

/-- `-(2m+1)² cos ((2m+1)β)` is a trigonometric sum of degree `2m + 1` with the bound
`(2m+1)²`, the square of the weight `stageWOdd m`, for every `m`. -/
theorem isTrigSumLE_cosModeDeriv2 (m : ℕ) :
    IsTrigSumLE (cosModeDeriv2 m) (2 * m + 1) ((stageWOdd m ^ 2 : ℕ) : ℝ) := by
  have hb : |-(2 * (m : ℝ) + 1) ^ 2| = ((stageWOdd m ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, cast_stageWOdd, abs_neg]
    exact abs_of_nonneg (by positivity)
  exact (isTrigSumLE_const_mul_cos (-(2 * (m : ℝ) + 1) ^ 2) (2 * m + 1)
    (ω := 2 * (m : ℝ) + 1) (by push_cast; ring) le_rfl).mono le_rfl (le_of_eq hb)

/-- The quotient `(cos ((2m+1)β) - cos ((2M+3)β)) / sin β`, the sum
`2 ∑_{m < i ≤ M+1} sin (2iβ)` of `M + 1 - m` terms, is a trigonometric sum of degree `2M + 2`
with the bound `2 (M + 1 - m)`, for every `M` and `m`. The subtraction is that of natural
numbers: for `m > M` the sum is empty. -/
theorem isTrigSumLE_originQuotientMode (M m : ℕ) :
    IsTrigSumLE (originQuotientMode M m) (2 * M + 2) (((M + 1 - m : ℕ) : ℝ) * 2) := by
  have h : IsTrigSumLE (fun β ↦ ∑ i ∈ range (M + 1 - m), 2 * evenSineMode (m + i) β)
      (2 * M + 2) (∑ _i ∈ range (M + 1 - m), |(2 : ℝ)|) :=
    IsTrigSumLE.sum fun i hi ↦ isTrigSumLE_const_mul_sin 2 (2 * (m + i) + 2)
      (ω := 2 * ((m + i : ℕ) : ℝ) + 2) (by push_cast; ring)
      (by have := mem_range.mp hi; omega)
  have hb : ∑ _i ∈ range (M + 1 - m), |(2 : ℝ)| = ((M + 1 - m : ℕ) : ℝ) * 2 := by
    rw [sum_const, card_range, abs_two]
    exact nsmul_eq_mul _ _
  exact h.mono le_rfl (le_of_eq hb)

/-- The quotient `cos ((2m+1)β) / cos β`, SymLean's `oddCosineQuotient m`, is a trigonometric
sum of degree `2m` with the bound `2m + 1`, the weight `stageWOdd m`, for every `m`. By
induction along `Q_0 = 1`, `Q_(m+1) = 2 cos ((2m+2)β) - Q_m`. -/
theorem isTrigSumLE_oddCosineQuotient (m : ℕ) :
    IsTrigSumLE (oddCosineQuotient m) (2 * m) (stageWOdd m) := by
  induction m with
  | zero =>
    have hb : |(1 : ℝ)| = ((stageWOdd 0 : ℕ) : ℝ) := by
      rw [abs_one, cast_stageWOdd]
      norm_num
    exact ((isTrigSumLE_const 1 (2 * 0)).mono le_rfl (le_of_eq hb)).congr fun _ ↦ rfl
  | succ m ih =>
    have hfun : ∀ β : ℝ, oddCosineQuotient (m + 1) β =
        2 * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β) + -oddCosineQuotient m β := fun β ↦ by
      rw [show oddCosineQuotient (m + 1) β =
        2 * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β) - oddCosineQuotient m β from rfl,
        sub_eq_add_neg]
    have hb : |(2 : ℝ)| + ((stageWOdd m : ℕ) : ℝ) = ((stageWOdd (m + 1) : ℕ) : ℝ) := by
      rw [abs_two, cast_stageWOdd, cast_stageWOdd]
      push_cast
      ring
    exact (((isTrigSumLE_const_mul_cos 2 (2 * (m + 1)) (ω := 2 * ((m + 1 : ℕ) : ℝ))
      (by push_cast; ring) le_rfl).add (ih.neg.mono (by omega) le_rfl)).mono le_rfl
      (le_of_eq hb)).congr hfun

/-! ### The two families of a field under a transform -/

/-- At the tolerance `1` the weight of the family of the later columns is the weight of the
transform without a factor: `stageWOne m` for `t = 0`, `stageWDeriv2 m` for `t = 2` and
`stageWDeriv m` for every other `t`. For all `t` and `m`. -/
theorem laterWeight_one (t m : ℕ) : laterWeight 1 t m =
    cond (Nat.beq t 0) (stageWOne m) (cond (Nat.beq t 2) (stageWDeriv2 m) (stageWDeriv m)) :=
  Nat.one_mul _

/-- At the tolerance `1` the weight of the family of column `0` is the weight of the transform
without a factor: `stageWOne m` for `t = 0`, `(stageWOdd m)²` for `t = 2`, `2M + 4` for
`t = 3` and `stageWOdd m` for every other `t`. For all `M`, `t` and `m`. -/
theorem firstWeight_one (M t m : ℕ) : firstWeight M 1 t m =
    cond (Nat.beq t 0) (stageWOne m) (cond (Nat.beq t 2) (Nat.pow (stageWOdd m) 2)
      (cond (Nat.beq t 3) (Nat.add (Nat.mul 2 M) 4) (stageWOdd m))) :=
  Nat.one_mul _

/-- **The family of the columns `l ≥ 1`, of the swirl and of the pressure under a transform.**
For every index `t` of a transform and every `m`: the mode `laterMode (stageKind t) m` is a
trigonometric sum of degree at most `laterDegree t m` whose coefficients add up to at most the
natural weight `laterWeight 1 t m`. The degree is `2m + 2` for the value and the two
derivatives and `2m + 1` for the two quotients. -/
theorem isTrigSumLE_laterMode (t m : ℕ) :
    IsTrigSumLE (laterMode (stageKind t) m) (laterDegree t m) (laterWeight 1 t m) := by
  rw [laterWeight_one]
  match t with
  | 0 => exact isTrigSumLE_evenMode m
  | 1 => exact isTrigSumLE_evenModeDeriv m
  | 2 => exact isTrigSumLE_evenModeDeriv2 m
  | 3 => exact isTrigSumLE_evenModeQuot m
  | _ + 4 => exact isTrigSumLE_pressModeQuot m

/-- **The family of column `0` under a transform.** For a field with `M` radial modes, every
index `t` of a transform and every `m ≤ M`: the mode `firstMode M (stageKind t) m` is a
trigonometric sum of degree at most `firstDegree M t m` whose coefficients add up to at most
the natural weight `firstWeight M 1 t m`. The degree is `2m + 1` for the value and the two
derivatives, `2M + 2` for the quotient by `sin β` and `2m` for the quotient by `cos β`. -/
theorem isTrigSumLE_firstMode {M m : ℕ} (hm : m ≤ M) (t : ℕ) :
    IsTrigSumLE (firstMode M (stageKind t) m) (firstDegree M t m) (firstWeight M 1 t m) := by
  rw [firstWeight_one]
  match t with
  | 0 => exact isTrigSumLE_cosMode m
  | 1 => exact isTrigSumLE_cosModeDeriv m
  | 2 => exact isTrigSumLE_cosModeDeriv2 m
  | 3 =>
    have hW : ((M + 1 - m : ℕ) : ℝ) * 2 ≤ ((2 * M + 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_add_right_of_le hm : m ≤ M + 1)]
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact (isTrigSumLE_originQuotientMode M m).mono le_rfl hW
  | _ + 4 => exact isTrigSumLE_oddCosineQuotient m

/-! ### The merged family, the stencil of a family and the family of the polar stage -/

/-- **The merged family of two families of trigonometric sums.** If `κE m` and `κO m` are
trigonometric sums of degrees at most `dE m`, `dO m` with the natural bounds `WE m`, `WO m` for
`m < M`, then for `k < 2M` the merged family at `k` is a trigonometric sum of degree at most
`mergedCoef M dE dO k` with the bound `mergedCoef M WE WO k`. For all pairs of families. -/
theorem isTrigSumLE_mergedMode {M : ℕ} {κE κO : ℕ → ℝ → ℝ} {dE dO WE WO : ℕ → ℕ}
    (hE : ∀ m < M, IsTrigSumLE (κE m) (dE m) (WE m))
    (hO : ∀ m < M, IsTrigSumLE (κO m) (dO m) (WO m)) {k : ℕ} (hk : k < 2 * M) :
    IsTrigSumLE (mergedMode M κE κO k) (mergedCoef M dE dO k) (mergedCoef M WE WO k) := by
  by_cases h : k < M
  · rw [mergedCoef_of_lt h, mergedCoef_of_lt h]
    exact (hE k h).congr fun _ ↦ by rw [mergedMode, ite_eq_left h]
  · rw [mergedCoef_of_le (Nat.not_lt.mp h), mergedCoef_of_le (Nat.not_lt.mp h)]
    exact (hO (k - M) (by omega)).congr fun _ ↦ by rw [mergedMode, ite_eq_right h]

/-- The degree of a stencil is at least the degree at its index, for all degrees. -/
theorem le_stencilDegree (d : ℕ → ℕ) (i : ℕ) : d i ≤ stencilDegree d i :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-- The degree of a stencil is at least the degree at the next index, for all degrees. -/
theorem succ_le_stencilDegree (d : ℕ → ℕ) (i : ℕ) : d (i + 1) ≤ stencilDegree d i :=
  Nat.le_max_left _ _

/-- The degree of a stencil is at least the degree at the index before, for all degrees. -/
theorem pred_le_stencilDegree (d : ℕ → ℕ) (i : ℕ) : d (i - 1) ≤ stencilDegree d i :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- A bound of the degrees at the indices `i`, `i + 1` and `i - 1` bounds the degree of the
stencil at `i`, for all degrees. -/
theorem stencilDegree_le {d : ℕ → ℕ} {i e : ℕ} (h0 : d i ≤ e) (h1 : d (i + 1) ≤ e)
    (h2 : d (i - 1) ≤ e) : stencilDegree d i ≤ e :=
  Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h0, h2⟩⟩

/-- **The stencil of a family of trigonometric sums.** If `κ m` is a trigonometric sum of
degree at most `d m` with the natural bound `W m` for `m ≤ M`, then for `i < M` the stencil
`w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` is a trigonometric sum of degree at most
`stencilDegree d i`, the largest of the three degrees, with the bound
`stencilWeight w₀ wp wm W i`, the stencil of the bounds with all signs `+`. The term of the
index `i - 1` is absent at `i = 0`. For all natural weights and all families. -/
theorem isTrigSumLE_stencilMode (w₀ : ℕ) (wp wm : ℕ → ℕ) {κ : ℕ → ℝ → ℝ} {d W : ℕ → ℕ} {M : ℕ}
    (h : ∀ m ≤ M, IsTrigSumLE (κ m) (d m) (W m)) {i : ℕ} (hi : i < M) :
    IsTrigSumLE (stencilMode w₀ wp wm κ i) (stencilDegree d i) (stencilWeight w₀ wp wm W i) := by
  have h0 := (h i hi.le).mono (le_stencilDegree d i) le_rfl
  have h1 := (h (i + 1) (Nat.succ_le_of_lt hi)).mono (succ_le_stencilDegree d i) le_rfl
  have h2 : IsTrigSumLE (fun β ↦ if i = 0 then 0 else κ (i - 1) β) (stencilDegree d i)
      (if i = 0 then 0 else (W (i - 1) : ℝ)) := by
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]
      exact (isTrigSumLE_zero _).congr fun _ ↦ ite_eq_left hi0
    · rw [ite_eq_right hi0]
      exact ((h (i - 1) (by omega)).mono (pred_le_stencilDegree d i) le_rfl).congr
        fun _ ↦ ite_eq_right hi0
  have hb : |(w₀ : ℝ)| * (W i : ℝ) + |(wp i : ℝ)| * (W (i + 1) : ℝ) +
      |(wm i : ℝ)| * (if i = 0 then 0 else (W (i - 1) : ℝ)) =
      ((stencilWeight w₀ wp wm W i : ℕ) : ℝ) := by
    rw [Nat.abs_cast, Nat.abs_cast, Nat.abs_cast]
    exact (cast_stencilWeight w₀ wp wm W i).symm
  have hfun : ∀ β : ℝ, stencilMode w₀ wp wm κ i β = (w₀ : ℝ) * κ i β +
      (wp i : ℝ) * κ (i + 1) β + -((wm i : ℝ) * (if i = 0 then 0 else κ (i - 1) β)) :=
    fun _ ↦ by rw [stencilMode, sub_eq_add_neg]
  exact ((((h0.const_mul (w₀ : ℝ)).add (h1.const_mul (wp i : ℝ))).add
    (h2.const_mul (wm i : ℝ)).neg).mono le_rfl (le_of_eq hb)).congr hfun

/-- **The family of the polar first stage.** If `κE m` and `κO m` are trigonometric sums of
degrees at most `dE m`, `dO m` with the natural bounds `WE m`, `WO m` for `m ≤ M`, then for
`k < 2M` the term `k` of the family `polarMode M κE κO` of the polar first stage is a
trigonometric sum of degree at most `polarDegree M dE dO k` with the bound
`polarStageWeight M WE WO k`. For all pairs of families. -/
theorem isTrigSumLE_polarMode {M : ℕ} {κE κO : ℕ → ℝ → ℝ} {dE dO WE WO : ℕ → ℕ}
    (hE : ∀ m ≤ M, IsTrigSumLE (κE m) (dE m) (WE m))
    (hO : ∀ m ≤ M, IsTrigSumLE (κO m) (dO m) (WO m)) {k : ℕ} (hk : k < 2 * M) :
    IsTrigSumLE (polarMode M κE κO k) (polarDegree M dE dO k) (polarStageWeight M WE WO k) := by
  rw [polarMode, polarDegree, polarStageWeight]
  exact isTrigSumLE_mergedMode
    (fun _ hm ↦ isTrigSumLE_stencilMode 6 (fun i ↦ 2 * i + 3) (fun i ↦ 2 * i + 1) hE hm)
    (fun _ hm ↦ isTrigSumLE_stencilMode 6 (fun i ↦ 2 * i + 2) (fun i ↦ 2 * i) hO hm) hk

/-! ### The coefficient functions of the vectors -/

/-- The coefficient functions of the terms of the exact vectors of a field of the scale `σ`
for the number `lam`, by code: `0` the constant `1`; `1`, `2` the factors `cos β`, `-sin β` of
the weighted derivative; `3`, `4`, `5` the node polynomials of the value and of the two
derivatives; `6` to `9` multiples of `cos β`; `10` the factor `484 lam sin β` of the
eigenvalue term; `11`, `12`, `13` the factors `22 sin β cos β`, `-22 sin² β`, `22` of the
pressure gradient; `14` the factor `sin β` of the weighted velocity. Zero past the code
`14`. -/
def coefFun (σ lam : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun β ↦ Real.cos β
  | 2 => fun β ↦ -Real.sin β
  | 3 => fun β ↦ nodeU σ (Real.sin β) (Real.cos β)
  | 4 => fun β ↦ nodeD1 σ (Real.sin β) (Real.cos β)
  | 5 => fun β ↦ nodeD2 (Real.sin β) (Real.cos β)
  | 6 => fun β ↦ 2 * Real.cos β
  | 7 => fun β ↦ Real.cos β / 2
  | 8 => fun β ↦ 8 * Real.cos β
  | 9 => fun β ↦ -Real.cos β
  | 10 => fun β ↦ 484 * lam * Real.sin β
  | 11 => fun β ↦ 22 * (Real.sin β * Real.cos β)
  | 12 => fun β ↦ -(22 * Real.sin β ^ 2)
  | 13 => fun _ ↦ 22
  | 14 => fun β ↦ Real.sin β
  | _ => fun _ ↦ 0

/-- Bounds of the coefficient sums of the coefficient functions at the scale `22`, for
`|lam| ≤ Λ`, by code: `977/8 = 22²/4 + 9/8`, `489/2 = 22²/2 + 5/2` and `3/8` for the three node
polynomials, `484 Λ` for the factor of the eigenvalue term. Zero past the code `14`. -/
def coefNorm (Λ : ℚ) (a : ℕ) : ℚ :=
  List.getD [1, 1, 1, 977 / 8, 489 / 2, 3 / 8, 2, 1 / 2, 8, 1, 484 * Λ, 11, 22, 22, 1] a 0

/-- **The node polynomial of the value.** For every scale `σ`:
`nodeU σ (sin β) (cos β) = -(σ²/2) sin β cos β + 3 sin β cos³ β` is a trigonometric sum of
degree `4` with the bound `σ²/4 + 9/8`. -/
theorem isTrigSumLE_nodeU (σ : ℝ) :
    IsTrigSumLE (fun β ↦ nodeU σ (Real.sin β) (Real.cos β)) 4 (σ ^ 2 / 4 + 9 / 8) := by
  have hfun : ∀ β : ℝ, nodeU σ (Real.sin β) (Real.cos β) =
      -(σ ^ 2 / 2) * (Real.sin β * Real.cos β) + 3 * (Real.sin β * Real.cos β ^ 3) :=
    fun _ ↦ by
      rw [nodeU]
      ring
  have hb : |-(σ ^ 2 / 2)| * (1 / 2) + |(3 : ℝ)| * (3 / 8) ≤ σ ^ 2 / 4 + 9 / 8 := by
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact le_of_eq (by ring)
  exact ((((isTrigSumLE_sin_mul_cos.mono (by norm_num : (2 : ℕ) ≤ 4) le_rfl).const_mul
    (-(σ ^ 2 / 2))).add (isTrigSumLE_sin_mul_cos_pow_three.const_mul 3)).mono le_rfl
    hb).congr hfun

/-- **The node polynomial of the derivative.** For every scale `σ`:
`nodeD1 σ (sin β) (cos β) = -(σ²/2) sin² β - 2 cos⁴ β + 2 sin² β cos² β` is a trigonometric sum
of degree `4` with the bound `σ²/2 + 5/2`. -/
theorem isTrigSumLE_nodeD1 (σ : ℝ) :
    IsTrigSumLE (fun β ↦ nodeD1 σ (Real.sin β) (Real.cos β)) 4 (σ ^ 2 / 2 + 5 / 2) := by
  have hfun : ∀ β : ℝ, nodeD1 σ (Real.sin β) (Real.cos β) =
      -(σ ^ 2 / 2) * Real.sin β ^ 2 + -2 * (Real.cos β ^ 2 * Real.cos β ^ 2) +
        2 * (Real.sin β * Real.cos β * (Real.sin β * Real.cos β)) := fun _ ↦ by
    rw [nodeD1]
    ring
  have hb : |-(σ ^ 2 / 2)| * 1 + |(-2 : ℝ)| * (1 * 1) + |(2 : ℝ)| * (1 / 2 * (1 / 2)) ≤
      σ ^ 2 / 2 + 5 / 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2), abs_neg, abs_two]
    exact le_of_eq (by ring)
  exact (((((isTrigSumLE_sin_sq.mono (by norm_num : (2 : ℕ) ≤ 4) le_rfl).const_mul
    (-(σ ^ 2 / 2))).add ((isTrigSumLE_cos_sq.mul isTrigSumLE_cos_sq).const_mul (-2))).add
    ((isTrigSumLE_sin_mul_cos.mul isTrigSumLE_sin_mul_cos).const_mul 2)).mono le_rfl
    hb).congr hfun

/-- **The node polynomial of the second derivative.** `nodeD2 (sin β) (cos β) = -sin β cos³ β`
is a trigonometric sum of degree `4` with the bound `3/8`. -/
theorem isTrigSumLE_nodeD2 :
    IsTrigSumLE (fun β ↦ nodeD2 (Real.sin β) (Real.cos β)) 4 (3 / 8) :=
  isTrigSumLE_sin_mul_cos_pow_three.neg

/-- **The coefficient functions as trigonometric sums.** At the scale `22`, for every real
`lam` and rational `Λ` with `|lam| ≤ Λ` and every code `a`: the coefficient function
`coefFun 22 lam a` is a trigonometric sum of degree at most `coefDegree a` whose coefficients
add up to at most `coefNorm Λ a`. Past the code `14` the function is zero. -/
theorem isTrigSumLE_coefFun {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) (a : ℕ) :
    IsTrigSumLE (coefFun 22 lam a) (coefDegree a) (coefNorm Λ a) := by
  have h7 : IsTrigSumLE (fun β ↦ Real.cos β / 2) 1 ((1 / 2 : ℚ) : ℝ) :=
    ((isTrigSumLE_real_cos.const_mul 2⁻¹).mono le_rfl (by norm_num)).congr
      fun _ ↦ div_eq_inv_mul _ _
  have h10 : |484 * lam| * 1 ≤ ((484 * Λ : ℚ) : ℝ) := by
    rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 484)]
    push_cast
    linarith [hΛ]
  match a with
  | 0 => exact (isTrigSumLE_const 1 0).mono le_rfl (by norm_num : |(1 : ℝ)| ≤ ((1 : ℚ) : ℝ))
  | 1 => exact isTrigSumLE_real_cos.mono le_rfl (by norm_num : (1 : ℝ) ≤ ((1 : ℚ) : ℝ))
  | 2 => exact isTrigSumLE_real_sin.neg.mono le_rfl (by norm_num : (1 : ℝ) ≤ ((1 : ℚ) : ℝ))
  | 3 =>
    exact (isTrigSumLE_nodeU 22).mono le_rfl
      (by norm_num : (22 : ℝ) ^ 2 / 4 + 9 / 8 ≤ ((977 / 8 : ℚ) : ℝ))
  | 4 =>
    exact (isTrigSumLE_nodeD1 22).mono le_rfl
      (by norm_num : (22 : ℝ) ^ 2 / 2 + 5 / 2 ≤ ((489 / 2 : ℚ) : ℝ))
  | 5 => exact isTrigSumLE_nodeD2.mono le_rfl (by norm_num : (3 / 8 : ℝ) ≤ ((3 / 8 : ℚ) : ℝ))
  | 6 =>
    exact (isTrigSumLE_real_cos.const_mul 2).mono le_rfl
      (by norm_num : |(2 : ℝ)| * 1 ≤ ((2 : ℚ) : ℝ))
  | 7 => exact h7
  | 8 =>
    exact (isTrigSumLE_real_cos.const_mul 8).mono le_rfl
      (by norm_num : |(8 : ℝ)| * 1 ≤ ((8 : ℚ) : ℝ))
  | 9 => exact isTrigSumLE_real_cos.neg.mono le_rfl (by norm_num : (1 : ℝ) ≤ ((1 : ℚ) : ℝ))
  | 10 => exact (isTrigSumLE_real_sin.const_mul (484 * lam)).mono le_rfl h10
  | 11 =>
    exact (isTrigSumLE_sin_mul_cos.const_mul 22).mono le_rfl
      (by norm_num : |(22 : ℝ)| * (1 / 2) ≤ ((11 : ℚ) : ℝ))
  | 12 =>
    exact (isTrigSumLE_sin_sq.const_mul 22).neg.mono le_rfl
      (by norm_num : |(22 : ℝ)| * 1 ≤ ((22 : ℚ) : ℝ))
  | 13 =>
    exact (isTrigSumLE_const 22 0).mono le_rfl
      (by norm_num : |(22 : ℝ)| ≤ ((22 : ℚ) : ℝ))
  | 14 => exact isTrigSumLE_real_sin.mono le_rfl (by norm_num : (1 : ℝ) ≤ ((1 : ℚ) : ℝ))
  | _ + 15 => exact (isTrigSumLE_zero _).mono le_rfl (by norm_num : (0 : ℝ) ≤ ((0 : ℚ) : ℝ))

/-- **The rational bounds are the natural numbers of the kernel over `8`.** For every natural
number `Λ₈` and every code `a`: `coefNorm (Λ₈ / 3872) a = coefNorm8 Λ₈ a / 8`, where
`3872 = 8 · 484`, so `Λ₈` stands for `8 · 484` times the bound of `|lam|`. -/
theorem coefNorm_eq_coefNorm8_div (Λ₈ a : ℕ) :
    coefNorm ((Λ₈ : ℚ) / 3872) a = (coefNorm8 Λ₈ a : ℚ) / 8 :=
  match a with
  | 0 | 1 | 2 | 9 | 14 => (by norm_num : (1 : ℚ) = ((8 : ℕ) : ℚ) / 8)
  | 3 => (by norm_num : (977 / 8 : ℚ) = ((977 : ℕ) : ℚ) / 8)
  | 4 => (by norm_num : (489 / 2 : ℚ) = ((1956 : ℕ) : ℚ) / 8)
  | 5 => (by norm_num : (3 / 8 : ℚ) = ((3 : ℕ) : ℚ) / 8)
  | 6 => (by norm_num : (2 : ℚ) = ((16 : ℕ) : ℚ) / 8)
  | 7 => (by norm_num : (1 / 2 : ℚ) = ((4 : ℕ) : ℚ) / 8)
  | 8 => (by norm_num : (8 : ℚ) = ((64 : ℕ) : ℚ) / 8)
  | 10 => (by ring : 484 * ((Λ₈ : ℚ) / 3872) = (Λ₈ : ℚ) / 8)
  | 11 => (by norm_num : (11 : ℚ) = ((88 : ℕ) : ℚ) / 8)
  | 12 | 13 => (by norm_num : (22 : ℚ) = ((176 : ℕ) : ℚ) / 8)
  | _ + 15 => (by norm_num : (0 : ℚ) = ((0 : ℕ) : ℚ) / 8)

/-! ### The families of the profile -/

/-- `sin ((2m+1)β)` is a trigonometric sum of degree `2m + 1` with the bound `1`, the weight
`stageWOne m`, for every `m`. -/
theorem isTrigSumLE_sinMode (m : ℕ) : IsTrigSumLE (sinMode m) (2 * m + 1) (stageWOne m) := by
  have hb : |(1 : ℝ)| = ((stageWOne m : ℕ) : ℝ) := by rw [abs_one, cast_stageWOne]
  exact ((isTrigSumLE_const_mul_sin 1 (2 * m + 1) (ω := 2 * (m : ℝ) + 1) (by push_cast; ring)
    le_rfl).mono le_rfl (le_of_eq hb)).congr fun _ ↦ (one_mul _).symm

/-- `(2m+1) cos ((2m+1)β)` is a trigonometric sum of degree `2m + 1` with the bound `2m + 1`,
the weight `stageWOdd m`, for every `m`. -/
theorem isTrigSumLE_sinModeDeriv (m : ℕ) :
    IsTrigSumLE (sinModeDeriv m) (2 * m + 1) (stageWOdd m) := by
  have hb : |2 * (m : ℝ) + 1| = ((stageWOdd m : ℕ) : ℝ) := by
    rw [cast_stageWOdd]
    exact abs_of_nonneg (by positivity)
  exact (isTrigSumLE_const_mul_cos (2 * (m : ℝ) + 1) (2 * m + 1) (ω := 2 * (m : ℝ) + 1)
    (by push_cast; ring) le_rfl).mono le_rfl (le_of_eq hb)

/-- The weight of the transposed stencil of a profile as a real number:
`3 W_i + (i+1) W_(i+1) + i W_(i-1)`, for all natural weights `W` and every index. The lower
weight `i` vanishes at `i = 0`, so the case `i = 0` of `stencilWeight` needs no mention. -/
theorem cast_stencilWeight_three (W : ℕ → ℕ) (i : ℕ) :
    ((stencilWeight 3 (fun i ↦ i + 1) (fun i ↦ i) W i : ℕ) : ℝ) =
      3 * (W i : ℝ) + ((i : ℝ) + 1) * (W (i + 1) : ℝ) + (i : ℝ) * (W (i - 1) : ℝ) := by
  rw [cast_stencilWeight, natCast_mul_ite_eq_mul (fun i ↦ i) rfl]
  push_cast
  ring

/-- **The transposed stencil of a profile on a family of trigonometric sums.** If `κ m` is a
trigonometric sum of degree at most `d m` with the natural bound `W m` for `m ≤ M`, then for
`i < M` the transposed mode `3 κ_i + (i+1) κ_(i+1) - i κ_(i-1)` is a trigonometric sum of
degree at most `stencilDegree d i` with the bound `stencilWeight 3 (i + 1) i W` at `i`. The
case `w₀ = 3`, `wp i = i + 1`, `wm i = i` of `isTrigSumLE_stencilMode`. -/
theorem isTrigSumLE_profTransposed {κ : ℕ → ℝ → ℝ} {d W : ℕ → ℕ} {M : ℕ}
    (h : ∀ m ≤ M, IsTrigSumLE (κ m) (d m) (W m)) {i : ℕ} (hi : i < M) :
    IsTrigSumLE (profTransposed κ i) (stencilDegree d i)
      (stencilWeight 3 (fun i ↦ i + 1) (fun i ↦ i) W i) :=
  (isTrigSumLE_stencilMode 3 (fun i ↦ i + 1) (fun i ↦ i) h hi).congr
    (profTransposed_eq_stencilMode κ i)

/-- The transposed mode `3 κ_i + (i+1) κ_(i+1) - i κ_(i-1)` of the family `sin ((2m+1)β)` is a
trigonometric sum of degree at most `2i + 3` with the bound `2i + 4`, the weight
`stageWPolar i`, for every `i`. -/
theorem isTrigSumLE_profTransposed_sinMode (i : ℕ) :
    IsTrigSumLE (profTransposed sinMode i) (2 * i + 3) (stageWPolar i) := by
  have hW : ((stencilWeight 3 (fun i ↦ i + 1) (fun i ↦ i) stageWOne i : ℕ) : ℝ) =
      ((stageWPolar i : ℕ) : ℝ) := by
    rw [cast_stencilWeight_three, cast_stageWPolar, cast_stageWOne, cast_stageWOne,
      cast_stageWOne]
    ring
  exact (isTrigSumLE_profTransposed (M := i + 1) (d := fun m ↦ 2 * m + 1) (W := stageWOne)
    (fun m _ ↦ isTrigSumLE_sinMode m) (Nat.lt_add_one i)).mono
    (stencilDegree_le (d := fun m ↦ 2 * m + 1) (i := i) (show 2 * i + 1 ≤ 2 * i + 3 by omega)
      (show 2 * (i + 1) + 1 ≤ 2 * i + 3 by omega) (show 2 * (i - 1) + 1 ≤ 2 * i + 3 by omega))
    (le_of_eq hW)

/-- The transposed mode `3 κ_i + (i+1) κ_(i+1) - i κ_(i-1)` of the family
`(2m+1) cos ((2m+1)β)` is a trigonometric sum of degree at most `2i + 3` with the bound
`3 (2i+1) + (i+1) (2i+3) + i (2(i-1)+1)`, the weight `stageWPolarDeriv i`, for every `i`. -/
theorem isTrigSumLE_profTransposed_sinModeDeriv (i : ℕ) :
    IsTrigSumLE (profTransposed sinModeDeriv i) (2 * i + 3) (stageWPolarDeriv i) := by
  have hW : ((stencilWeight 3 (fun i ↦ i + 1) (fun i ↦ i) stageWOdd i : ℕ) : ℝ) =
      ((stageWPolarDeriv i : ℕ) : ℝ) := by
    rw [cast_stencilWeight_three, cast_stageWOdd, cast_stageWOdd, cast_stageWOdd]
    exact (cast_stageWPolarDeriv i).symm
  exact (isTrigSumLE_profTransposed (M := i + 1) (d := fun m ↦ 2 * m + 1) (W := stageWOdd)
    (fun m _ ↦ isTrigSumLE_sinModeDeriv m) (Nat.lt_add_one i)).mono
    (stencilDegree_le (d := fun m ↦ 2 * m + 1) (i := i) (show 2 * i + 1 ≤ 2 * i + 3 by omega)
      (show 2 * (i + 1) + 1 ≤ 2 * i + 3 by omega) (show 2 * (i - 1) + 1 ≤ 2 * i + 3 by omega))
    (le_of_eq hW)

/-! ### The sizes at a point as cases -/

/-- `InverseResidual.abs_evenMode_le` from the trigonometric sum: a value is at most the bound
of the coefficient sum. -/
example : type_of% @InverseResidual.abs_evenMode_le := fun m β ↦
  ((isTrigSumLE_evenMode m).abs_apply_le β).trans (le_of_eq (cast_stageWOne m))

/-- `InverseResidual.abs_evenModeDeriv_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_evenModeDeriv_le := fun m β ↦
  ((isTrigSumLE_evenModeDeriv m).abs_apply_le β).trans (le_of_eq (cast_stageWDeriv m))

/-- `InverseResidual.abs_evenModeDeriv2_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_evenModeDeriv2_le := fun m β ↦
  ((isTrigSumLE_evenModeDeriv2 m).abs_apply_le β).trans (le_of_eq (cast_stageWDeriv2 m))

/-- `InverseResidual.abs_evenModeQuot_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_evenModeQuot_le := fun m β ↦
  ((isTrigSumLE_evenModeQuot m).abs_apply_le β).trans (le_of_eq (cast_stageWDeriv m))

/-- `Determinant.abs_pressModeQuot_le` from the trigonometric sum. -/
example : type_of% @Determinant.abs_pressModeQuot_le := fun m β ↦
  ((isTrigSumLE_pressModeQuot m).abs_apply_le β).trans (le_of_eq (cast_stageWDeriv m))

/-- `InverseResidual.abs_sinMode_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_sinMode_le := fun m β ↦
  ((isTrigSumLE_sinMode m).abs_apply_le β).trans (le_of_eq (cast_stageWOne m))

/-- `InverseResidual.abs_sinModeDeriv_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_sinModeDeriv_le := fun m β ↦
  ((isTrigSumLE_sinModeDeriv m).abs_apply_le β).trans (le_of_eq (cast_stageWOdd m))

/-- `InverseResidual.abs_profTransposed_sinMode_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_profTransposed_sinMode_le := fun i β ↦
  ((isTrigSumLE_profTransposed_sinMode i).abs_apply_le β).trans
    (le_of_eq (cast_stageWPolar i))

/-- `InverseResidual.abs_profTransposed_sinModeDeriv_le` from the trigonometric sum. -/
example : type_of% @InverseResidual.abs_profTransposed_sinModeDeriv_le := fun i β ↦
  ((isTrigSumLE_profTransposed_sinModeDeriv i).abs_apply_le β).trans
    (le_of_eq (cast_stageWPolarDeriv i))

end NavierStokes.Nonuniqueness.Exact.OddPrograms
