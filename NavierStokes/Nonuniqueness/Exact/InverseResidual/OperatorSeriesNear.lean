/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.RowPerturbation
public import NavierStokes.Nonuniqueness.EvenResidual.ResidualLaurent
public import PDE.Analysis.Scalar.ElementaryBounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The series of an even field and of a profile as combinations of the first stages of a program

## Motivation

The leaves of the row expressions of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43)
are the series of level 8 at a fixed `β`: combinations `∑_l H_l K_l` of angular rows `K_l` with
first stages `H_l`. A kernel program holds other first stages for the polar source (those of
the integer stencil, `-(4 μ_l)` or `-(2 μ_l)` times level 8's) and node constants with the
scale cleared. In which form is each series a combination of the first stages that the program
holds, and how far is it from the same combination at perturbed first stages and rows?

## The idea

A combination does not change when a factor `a_l` moves from the first stage `H_l` to the row
`K_l`. With `μ_l = (2l + 2)(2l + 3) > 0` the polar series of a field are therefore combinations
of the stencil stages `-(4 μ_l) H_l` with the rows `-(1 / (4 μ_l)) K_l`, and those of a profile
of `-(2 μ_l) H_l` with `-(1 / (2 μ_l)) K_l`. In the field-only parts of the radial and polar
components the angular Laplacian carries the factors `μ_l + 2`, `2 μ_l` and `μ_l`; collecting
the terms with `μ_l` gives two combinations each, with integer factors on the first stages:
one with the rows `K_l` and one with the rows `μ_l K_l` (radial), one with the rows
`-(1 / (4 μ_l)) K_l` and one with the rows `-(1/4) K_l` (polar). `s²` times each node constant
of the field-only part is a polynomial in `sin β`, `cos β` and `s`. The distance of two
combinations is the bound of `RowPerturbation`; the distance of a first stage that is a sum of
products of a node constant and a stage is a sum of the bounds of the products.

## Main results

* `rowCombination_congr_left`, `rowCombination_mul_rows`, `smul_rowCombination` (all first
  stages, all rows): the algebra of combinations.
* `evenAngularEigenvalue_pos`, `stencil_mul_one_div`, `rowCombination_stencil` (all `t ≠ 0`, all
  first stages, all rows): a combination in the stencil scaling.
* `evFieldU_one_eq`, `evFieldW_one_eq`, `evFieldDθ_one_eq`, `evFieldF_zero_eq`,
  `evFieldF_one_eq`, `evFieldF_two_eq` (all even fields, all `β`): the polar series and the
  field-only parts with the first stages of a program.
* `profU_one_eq`, `profW_one_eq`, `profDθ_one_eq` (all profiles, all `β`): the polar series of a
  profile.
* `sq_mul_coefU`, `sq_mul_coefD1`, `sq_mul_coefD2`, `sq_mul_coefNq` (all `s ≠ 0`, all `β`):
  `s²` times the node constants of the field-only part, with no division.
* `abs_mul_sub_mul_le_of_near`, `abs_sum_mul_sub_le_of_near`, `abs_stageW_sub_le`,
  `abs_rowCombination_add_sub_le` (all real numbers, all finite sums, all rows): the distances
  of a product, of a sum of products, of the first stage of a weighted derivative and of a sum
  of two combinations.

## Relations

`rowCombination` (`Profile/FiniteRank/Odd/RowForms.lean`); `evFieldU`, `evFieldW`, `evFieldDθ`,
`evFieldF`, `evFieldW_one`, `evFieldF_zero`, `evFieldF_one`, `evFieldF_two`, `coefNq`
(`EvenResidual/ResidualLaurent.lean`); `fieldRow`, `evenMode`, `evenModeDeriv`,
`evenModeDeriv2`, `evenModeQuot` (`EvenResidual/FieldRows.lean`); `profU`, `profW`, `profDθ`,
`coefU`, `coefD1`, `coefD2` (`Determinant/ResidualLaurent.lean`); `profRow`, `sinMode`,
`sinModeDeriv`, the angular rows `profScalarLaurent`, `profPolarLaurent`,
`profPolarDerivLaurent`, `profSwirlLaurent` (`Determinant/ProfileLaurent.lean`);
`evenSwirlLapLaurent` (`EvenResidual/AngularNumerators.lean`); `evenAngularEigenvalue`
(`Profile/SpectralReconstruction.lean`); `abs_mul_sub_mul_le_of_le` (PDEAtlas,
`Scalar/ElementaryBounds.lean`); `abs_rowCombination_sub_le_of_le`, `abs_add_sub_add_le`
(`Exact/InverseResidual/RowPerturbation.lean`). The series that are not listed here are
combinations of the first stages of the radial and swirl sources by their definitions:
`evFieldU B 0`, `evFieldU B 2`, `evFieldW_zero`, `evFieldW_two`, `evFieldDθ B 0`,
`evFieldDθ B 2`, `evFieldQ`, `profU A 0`, `profU A 2`, `profW A 0`, `profW A 2`, `profDθ A 0`,
`profDθ A 2`, `profQ`, the pressure rows `evPressRow0`, `evPressRow1` and the rows of a table.
The first stages of the stencils against stored words are in
`Exact/InverseResidual/FirstStages.lean`; the errors of the monomials of `sin β`, `cos β` from
two stored words are level 8's `Determinant.NodeWords` (`Determinant/ResidualNodeConstBounds.lean`).
`Exact/InverseResidual/OperatorRowsNear.lean` uses the series as the leaves of its row
expressions.

## What stays open

The bound of each leaf is not evaluated here: it is a sum over the angular index of the
explicit terms of `abs_rowCombination_sub_le_of_le`, to be evaluated by the kernel program from
its integers.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_le_add_of_abs_sub_le)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profPolarLaurent
  profPolarDerivLaurent profSwirlLaurent coefU coefD1 coefD2 profU profW profDθ profRow sinMode
  sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The algebra of combinations of rows -/

/-- Equal first stages give equal combinations. -/
theorem rowCombination_congr_left {L : ℕ} {H H' : Fin L → ℝ} (h : ∀ l, H l = H' l)
    (K : Fin L → ℕ → ℝ) : rowCombination H K = rowCombination H' K := by
  rw [funext h]

/-- **A factor moves from the first stages to the rows**: the combination of the first stages
`a_l H_l` with the rows `K_l` is the combination of `H_l` with the rows `a_l K_l`. -/
theorem rowCombination_mul_rows {L : ℕ} (a H : Fin L → ℝ) (K : Fin L → ℕ → ℝ) :
    rowCombination (fun l ↦ a l * H l) K = rowCombination H (fun l ↦ a l • K l) := by
  funext i
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun l _ ↦ by ring

/-- A multiple of a combination is the combination of the multiples of the first stages. -/
theorem smul_rowCombination {L : ℕ} (x : ℝ) (H : Fin L → ℝ) (K : Fin L → ℕ → ℝ) :
    x • rowCombination H K = rowCombination (fun l ↦ x * H l) K := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, rowCombination, mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-! ### The stencil scaling -/

/-- The eigenvalue `μ_l = (2l + 2)(2l + 3)` of the even angular functions is positive. -/
theorem evenAngularEigenvalue_pos (l : ℕ) : 0 < evenAngularEigenvalue l := by
  unfold evenAngularEigenvalue
  positivity

/-- `t μ_l` times `1 / (t μ_l)` is `1`, for `t ≠ 0`. -/
theorem stencil_mul_one_div {t : ℝ} (ht : t ≠ 0) (l : ℕ) :
    t * evenAngularEigenvalue l * (1 / (t * evenAngularEigenvalue l)) = 1 :=
  mul_one_div_cancel (mul_ne_zero ht (evenAngularEigenvalue_pos l).ne')

/-- **A combination in the stencil scaling**: for `t ≠ 0`, the combination of the first stages
`H_l` with the rows `K_l` is the combination of the stencil stages `-(t μ_l) H_l` with the rows
`-(1 / (t μ_l)) K_l` (`t = 4` for the polar source of an even field, `t = 2` for a profile). -/
theorem rowCombination_stencil {L : ℕ} {t : ℝ} (ht : t ≠ 0) (H : Fin L → ℝ)
    (K : Fin L → ℕ → ℝ) :
    rowCombination H K = rowCombination (fun l ↦ -(t * evenAngularEigenvalue l) * H l)
      (fun l ↦ -(1 / (t * evenAngularEigenvalue l)) • K l) := by
  funext i
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination (-(H l * K l i)) * stencil_mul_one_div ht l

/-! ### The series of an even field with the first stages of a program -/

section Field

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- **The polar velocity series of an even field** is the combination of the stencil stages
`-(4 μ_l) fieldRow B 1 evenMode l β` with the rows `-(1 / (4 μ_l))` times the polar rows. -/
theorem evFieldU_one_eq (β : ℝ) :
    evFieldU B 1 β =
      rowCombination (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β)
        (fun l ↦ -(1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) :=
  rowCombination_stencil four_ne_zero _ _

/-- **The weighted `β` derivative of the polar series of an even field** with the stencil
stages of the mode and of its derivative. -/
theorem evFieldW_one_eq (β : ℝ) :
    evFieldW B 1 β =
      rowCombination (fun l ↦
          Real.cos β * (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv l β) -
            Real.sin β * (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β))
        (fun l ↦ -(1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) :=
  (rowCombination_stencil four_ne_zero _ _).trans
    (rowCombination_congr_left (fun l ↦ by ring) _)

/-- **The `θ` derivative of the polar series of an even field** is the combination of the
stencil stages with the rows `-(1 / (4 μ_l))` times the derivatives of the polar rows. -/
theorem evFieldDθ_one_eq (β : ℝ) :
    evFieldDθ B 1 β =
      rowCombination (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β)
        (fun l ↦ -(1 / (4 * evenAngularEigenvalue l)) • profPolarDerivLaurent L l) :=
  rowCombination_stencil four_ne_zero _ _

/-- **The radial field-only part with integer factors on the first stages.** With the stencil
stage `Z_l = -(4 μ_l) fieldRow B 1 evenModeQuot l β`, the radial field-only part is the
combination of `cU H + cD1 H' + cD2 H'' - 2 cN R + (cN / 2) Z` with the scalar rows plus the
combination of `-cN R` with `μ_l` times the scalar rows, where `H`, `H'`, `H''`, `R` are the
radial first stages of the mode, its two derivatives and its quotient. -/
theorem evFieldF_zero_eq (β : ℝ) :
    evFieldF B 0 β =
      rowCombination (fun l ↦ coefU B.scale β * fieldRow B 0 evenMode l β +
          coefD1 B.scale β * fieldRow B 0 evenModeDeriv l β +
          coefD2 B.scale β * fieldRow B 0 evenModeDeriv2 l β -
          2 * coefNq B.scale β * fieldRow B 0 evenModeQuot l β +
          coefNq B.scale β / 2 *
            (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β))
        (profScalarLaurent L) +
      rowCombination (fun l ↦ -(coefNq B.scale β * fieldRow B 0 evenModeQuot l β))
        (fun l ↦ evenAngularEigenvalue l • profScalarLaurent L l) := by
  funext i
  rw [evFieldF_zero, Pi.add_apply]
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The polar field-only part with integer factors on the first stages.** With the stencil
stages `Z_l = -(4 μ_l) fieldRow B 1 κ l β` of the mode, its two derivatives and its quotient,
the polar field-only part is the combination of `cU Z + cD1 Z' + cD2 Z''` with the rows
`-(1 / (4 μ_l))` times the polar rows plus the combination of `cN (-Z_Q + 8 R)` with `-(1/4)`
times the polar rows (`μ_l` times the first rows), where `R` is the radial first stage of the
quotient. -/
theorem evFieldF_one_eq (β : ℝ) :
    evFieldF B 1 β =
      rowCombination (fun l ↦
          coefU B.scale β * (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β) +
          coefD1 B.scale β *
            (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv l β) +
          coefD2 B.scale β *
            (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv2 l β))
        (fun l ↦ -(1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l) +
      rowCombination (fun l ↦ coefNq B.scale β *
          (-(-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β) +
            8 * fieldRow B 0 evenModeQuot l β))
        (fun l ↦ (-(1 / 4) : ℝ) • profPolarLaurent L l) := by
  funext i
  rw [evFieldF_one, Pi.add_apply]
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination (-((coefU B.scale β * fieldRow B 1 evenMode l β +
    coefD1 B.scale β * fieldRow B 1 evenModeDeriv l β +
    coefD2 B.scale β * fieldRow B 1 evenModeDeriv2 l β) * profPolarLaurent L l i)) *
    stencil_mul_one_div four_ne_zero l

/-- **The azimuthal field-only part as two combinations**: the combination of
`cU H + cD1 H' + cD2 H''` with the swirl rows plus the combination of `cN R` with the rows of
the angular Laplacian, for the swirl first stages. -/
theorem evFieldF_two_eq (β : ℝ) :
    evFieldF B 2 β =
      rowCombination (fun l ↦ coefU B.scale β * fieldRow B 2 evenMode l β +
          coefD1 B.scale β * fieldRow B 2 evenModeDeriv l β +
          coefD2 B.scale β * fieldRow B 2 evenModeDeriv2 l β) (profSwirlLaurent L) +
      rowCombination (fun l ↦ coefNq B.scale β * fieldRow B 2 evenModeQuot l β)
        (evenSwirlLapLaurent L) := by
  rw [evFieldF_two, smul_rowCombination]

end Field

/-! ### The polar series of a profile with the first stages of a program -/

section Profile

variable {N K : ℕ} (A : CandidateCoefficients N K)

/-- **The polar velocity series of a profile** is the combination of the stencil stages
`-(2 μ_l) profRow A 1 sinMode l β` with the rows `-(1 / (2 μ_l))` times the polar rows. -/
theorem profU_one_eq (β : ℝ) :
    profU A 1 β =
      rowCombination (fun l ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β)
        (fun l ↦ -(1 / (2 * evenAngularEigenvalue l)) • profPolarLaurent K l) :=
  rowCombination_stencil two_ne_zero _ _

/-- **The weighted `β` derivative of the polar series of a profile** with the stencil stages of
the mode and of its derivative. -/
theorem profW_one_eq (β : ℝ) :
    profW A 1 β =
      rowCombination (fun l ↦
          Real.cos β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinModeDeriv l β) -
            Real.sin β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β))
        (fun l ↦ -(1 / (2 * evenAngularEigenvalue l)) • profPolarLaurent K l) :=
  (rowCombination_stencil two_ne_zero _ _).trans
    (rowCombination_congr_left (fun l ↦ by ring) _)

/-- **The `θ` derivative of the polar series of a profile** is the combination of the stencil
stages with the rows `-(1 / (2 μ_l))` times the derivatives of the polar rows. -/
theorem profDθ_one_eq (β : ℝ) :
    profDθ A 1 β =
      rowCombination (fun l ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β)
        (fun l ↦ -(1 / (2 * evenAngularEigenvalue l)) • profPolarDerivLaurent K l) :=
  rowCombination_stencil two_ne_zero _ _

end Profile

/-! ### The node constants of the field-only part without division -/

/-- `s²` times the node constant of the velocity is
`-(s² / 2) sin β cos β + 3 sin β cos³ β`, for `s ≠ 0`. -/
theorem sq_mul_coefU {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefU s β =
      -(s ^ 2 / 2) * (Real.sin β * Real.cos β) + 3 * Real.sin β * Real.cos β ^ 3 := by
  have h : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  unfold coefU
  linear_combination (3 * Real.sin β * Real.cos β ^ 3) * h

/-- `s²` times the node constant of the `β` derivative is
`-(s² / 2) sin² β - (2 cos⁴ β - 2 sin² β cos² β)`, for `s ≠ 0`. -/
theorem sq_mul_coefD1 {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefD1 s β =
      -(s ^ 2 / 2) * Real.sin β ^ 2 -
        (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) := by
  have h : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  unfold coefD1
  linear_combination (-(2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2)) * h

/-- `s²` times the node constant of the second `β` derivative is `-(sin β cos³ β)`, for
`s ≠ 0`. -/
theorem sq_mul_coefD2 {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefD2 s β = -(Real.sin β * Real.cos β ^ 3) := by
  have h : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  unfold coefD2
  linear_combination (-(Real.sin β * Real.cos β ^ 3)) * h

/-- `s²` times the node constant of the angular Laplacian on the quotient rows is `-cos β`, for
`s ≠ 0`. -/
theorem sq_mul_coefNq {s : ℝ} (hs : s ≠ 0) (β : ℝ) : s ^ 2 * coefNq s β = -Real.cos β := by
  have h : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  unfold coefNq
  linear_combination (-Real.cos β) * h

/-! ### The distances of first stages and of sums of combinations -/

/-- **A product with both factors perturbed, from bounds of the perturbed factors**:
`|c x - c' x'| ≤ δ (X + e) + C e` when `|c - c'| ≤ δ`, `|c'| ≤ C`, `|x - x'| ≤ e` and
`|x'| ≤ X`. -/
theorem abs_mul_sub_mul_le_of_near {c c' x x' δ C e X : ℝ} (hc : |c - c'| ≤ δ) (hC : |c'| ≤ C)
    (hx : |x - x'| ≤ e) (hX : |x'| ≤ X) : |c * x - c' * x'| ≤ δ * (X + e) + C * e :=
  abs_mul_sub_mul_le_of_le hc hx hC (abs_le_add_of_abs_sub_le hX hx)

/-- **A finite sum of products with both factors perturbed**: the difference of `∑_t c_t x_t`
and `∑_t c'_t x'_t` is at most `∑_t (δ_t (X_t + e_t) + C_t e_t)`. This is the distance of a
first stage that is a sum of node constants times first stages. -/
theorem abs_sum_mul_sub_le_of_near {ι : Type*} (s : Finset ι) {c c' x x' δ C e X : ι → ℝ}
    (hc : ∀ t ∈ s, |c t - c' t| ≤ δ t) (hC : ∀ t ∈ s, |c' t| ≤ C t)
    (hx : ∀ t ∈ s, |x t - x' t| ≤ e t) (hX : ∀ t ∈ s, |x' t| ≤ X t) :
    |∑ t ∈ s, c t * x t - ∑ t ∈ s, c' t * x' t| ≤
      ∑ t ∈ s, (δ t * (X t + e t) + C t * e t) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht ↦
    abs_mul_sub_mul_le_of_near (hc t ht) (hC t ht) (hx t ht) (hX t ht))

/-- **The first stage of a weighted `β` derivative**, `cos β H' - sin β H`, with the two node
numbers within `δ` and the two stages within `ed`, `ee` of their perturbed values. -/
theorem abs_stageW_sub_le {sβ sβ' cβ cβ' Hd Hd' He He' δ Cs Cc ed ee Xd Xe : ℝ}
    (hs : |sβ - sβ'| ≤ δ) (hc : |cβ - cβ'| ≤ δ) (hCs : |sβ'| ≤ Cs) (hCc : |cβ'| ≤ Cc)
    (hd : |Hd - Hd'| ≤ ed) (he : |He - He'| ≤ ee) (hXd : |Hd'| ≤ Xd) (hXe : |He'| ≤ Xe) :
    |cβ * Hd - sβ * He - (cβ' * Hd' - sβ' * He')| ≤
      δ * (Xd + ed) + Cc * ed + (δ * (Xe + ee) + Cs * ee) := by
  have a1 := abs_le.mp (abs_mul_sub_mul_le_of_near hc hCc hd hXd)
  have a2 := abs_le.mp (abs_mul_sub_mul_le_of_near hs hCs he hXe)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **A sum of two combinations**, at one slot: the two bounds of
`abs_rowCombination_sub_le_of_le` add. -/
theorem abs_rowCombination_add_sub_le {L₁ L₂ : ℕ} {H₁ H₁' : Fin L₁ → ℝ}
    {K₁ K₁' : Fin L₁ → ℕ → ℝ} {H₂ H₂' : Fin L₂ → ℝ} {K₂ K₂' : Fin L₂ → ℕ → ℝ}
    {e₁ κ₁ : Fin L₁ → ℝ} {e₂ κ₂ : Fin L₂ → ℝ} {η₁ η₂ : ℝ} {i : ℕ}
    (hH₁ : ∀ l, |H₁ l - H₁' l| ≤ e₁ l) (hK₁ : ∀ l, |K₁ l i - K₁' l i| ≤ η₁)
    (hκ₁ : ∀ l, |K₁' l i| ≤ κ₁ l) (hH₂ : ∀ l, |H₂ l - H₂' l| ≤ e₂ l)
    (hK₂ : ∀ l, |K₂ l i - K₂' l i| ≤ η₂) (hκ₂ : ∀ l, |K₂' l i| ≤ κ₂ l) :
    |(rowCombination H₁ K₁ + rowCombination H₂ K₂) i -
        (rowCombination H₁' K₁' + rowCombination H₂' K₂') i| ≤
      ∑ l, (e₁ l * (κ₁ l + η₁) + |H₁' l| * η₁) + ∑ l, (e₂ l * (κ₂ l + η₂) + |H₂' l| * η₂) :=
  abs_add_sub_add_le (abs_rowCombination_sub_le_of_le hH₁ hK₁ hκ₁)
    (abs_rowCombination_sub_le_of_le hH₂ hK₂ hκ₂)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
