/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorSeriesNear
public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent

/-!
# The field-only leaves and the pressure rows with the scale cleared

## Motivation

The kernel program of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) holds integers,
so it evaluates `s²` times the field-only part of each velocity row and `s` times each pressure
row, where the scale `s` no longer divides anything. Which function of the node numbers
`sin β`, `cos β`, of the first stages and of the angular rows is each of these rows?

## The idea

`s²` times the node constants of the field-only part are the polynomials `nodeU`, `nodeD1`,
`nodeD2` in `s`, `sin β`, `cos β`, and `-cos β`. So `s²` times each field-only part is one
function `fieldOnlyLeaf` of the scale, of two numbers `x`, `y` in place of `sin β`, `cos β`,
of five first stages and of two families of angular rows: the combination of
`nodeU H₀ + nodeD1 H₁ + nodeD2 H₂ + (y / 2) G` with the first rows plus the combination of
`y G'` with the second rows. The three components differ only in the inputs. In the same way
`s` times a pressure row is a combination with no division.

## Main results

* `nodeU`, `nodeD1`, `nodeD2`, `sq_mul_coefU_eq`, `sq_mul_coefD1_eq`, `sq_mul_coefD2_eq` (all
  `s ≠ 0`, all `β`): the node polynomials.
* `fieldOnlyLeaf` (all scales, numbers, first stages and rows): the field-only leaf as a
  function of its inputs.
* `sq_smul_evFieldF_zero`, `sq_smul_evFieldF_one`, `sq_smul_evFieldF_two` (all even fields with
  a nonzero scale, all `β`): `B.scale ^ 2 • evFieldF B k β` is `fieldOnlyLeaf` at the exact
  inputs, with the first stages of the integer stencil for the polar source.
* `smul_evPressRow0`, `smul_evPressRow1` (the same scope): `B.scale •` the two pressure rows as
  combinations with no division.

## Relations

`evFieldF_zero_eq`, `evFieldF_one_eq`, `evFieldF_two_eq`, `sq_mul_coefU`, `sq_mul_coefD1`,
`sq_mul_coefD2`, `sq_mul_coefNq`, `smul_rowCombination`, `rowCombination_congr_left`
(`Exact/InverseResidual/OperatorSeriesNear.lean`); `evPressRow0`, `evPressRow1`, `pressRow`,
`pressModeDeriv`, `cosQuotMode`, `pressLaurent`, `pressDerivLaurent`
(`EvenResidual/PressureLaurent.lean`). The left sides are the leaves `0, 1, 2` of
`opLeaves` (`Exact/InverseResidual/OperatorRowsNear.lean`). The distance of `fieldOnlyLeaf` at
two families of inputs is `abs_rowCombination_add_sub_le` with the distances of the two first
stages, which are sums of products (`abs_sum_mul_sub_le_of_near`, `abs_mul_sub_mul_le_of_near`).

## What stays open

The distance of `fieldOnlyLeaf` at two families of inputs is not stated as one formula: its
shape depends on how a program groups the node polynomials.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open NavierStokes.SpectralProfile (evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profPolarLaurent profSwirlLaurent
  coefU coefD1 coefD2)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The node polynomials -/

/-- `s²` times the node constant of the velocity, as a polynomial in the scale `s` and in the
numbers `x`, `y` that stand for `sin β`, `cos β`: `-(s² / 2) x y + 3 x y³`. -/
def nodeU (s x y : ℝ) : ℝ := -(s ^ 2 / 2) * (x * y) + 3 * x * y ^ 3

/-- `s²` times the node constant of the `β` derivative, as a polynomial:
`-(s² / 2) x² - (2 y⁴ - 2 x² y²)`. -/
def nodeD1 (s x y : ℝ) : ℝ := -(s ^ 2 / 2) * x ^ 2 - (2 * y ^ 4 - 2 * x ^ 2 * y ^ 2)

/-- `s²` times the node constant of the second `β` derivative, as a polynomial: `-(x y³)`. -/
def nodeD2 (x y : ℝ) : ℝ := -(x * y ^ 3)

/-- `s²` times `coefU s β` is `nodeU` at `sin β`, `cos β`, for `s ≠ 0`. -/
theorem sq_mul_coefU_eq {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefU s β = nodeU s (Real.sin β) (Real.cos β) :=
  sq_mul_coefU hs β

/-- `s²` times `coefD1 s β` is `nodeD1` at `sin β`, `cos β`, for `s ≠ 0`. -/
theorem sq_mul_coefD1_eq {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefD1 s β = nodeD1 s (Real.sin β) (Real.cos β) :=
  sq_mul_coefD1 hs β

/-- `s²` times `coefD2 s β` is `nodeD2` at `sin β`, `cos β`, for `s ≠ 0`. -/
theorem sq_mul_coefD2_eq {s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    s ^ 2 * coefD2 s β = nodeD2 (Real.sin β) (Real.cos β) :=
  sq_mul_coefD2 hs β

/-! ### The field-only leaf as a function of its inputs -/

/-- **The field-only leaf as a function of its inputs**: the scale `s`, two numbers `x`, `y` in
place of `sin β`, `cos β`, the first stages `H₀`, `H₁`, `H₂` of the mode and of its two
derivatives, two first stages `G`, `G'` of the angular Laplacian, and two families of angular
rows. It is the combination of `nodeU H₀ + nodeD1 H₁ + nodeD2 H₂ + (y / 2) G` with the rows
`R` plus the combination of `y G'` with the rows `R'`. -/
def fieldOnlyLeaf {L : ℕ} (s x y : ℝ) (H₀ H₁ H₂ G G' : Fin L → ℝ) (R R' : Fin L → ℕ → ℝ) :
    ℕ → ℝ :=
  rowCombination (fun l ↦ nodeU s x y * H₀ l + nodeD1 s x y * H₁ l + nodeD2 x y * H₂ l +
      y / 2 * G l) R +
    rowCombination (fun l ↦ y * G' l) R'

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- **The radial field-only leaf.** `B.scale ^ 2` times the radial field-only part is
`fieldOnlyLeaf` with the radial first stages, `G = 4 R - Z`, `G' = R`, the scalar rows and
`μ_l` times the scalar rows, where `R` is the radial first stage of the quotient and
`Z = -(4 μ_l) fieldRow B 1 evenModeQuot` the stencil stage of the polar quotient. -/
theorem sq_smul_evFieldF_zero (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 0 β =
      fieldOnlyLeaf B.scale (Real.sin β) (Real.cos β)
        (fun l ↦ fieldRow B 0 evenMode l β) (fun l ↦ fieldRow B 0 evenModeDeriv l β)
        (fun l ↦ fieldRow B 0 evenModeDeriv2 l β)
        (fun l ↦ 4 * fieldRow B 0 evenModeQuot l β -
          -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β)
        (fun l ↦ fieldRow B 0 evenModeQuot l β) (profScalarLaurent L)
        (fun l ↦ evenAngularEigenvalue l • profScalarLaurent L l) := by
  have hU := sq_mul_coefU hs β
  have hD1 := sq_mul_coefD1 hs β
  have hD2 := sq_mul_coefD2 hs β
  have hN := sq_mul_coefNq hs β
  rw [evFieldF_zero_eq, smul_add, smul_rowCombination, smul_rowCombination]
  unfold fieldOnlyLeaf nodeU nodeD1 nodeD2
  congr 1
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination fieldRow B 0 evenMode l β * hU +
        fieldRow B 0 evenModeDeriv l β * hD1 + fieldRow B 0 evenModeDeriv2 l β * hD2 +
        (-2 * fieldRow B 0 evenModeQuot l β +
          -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β / 2) * hN) _
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination (-fieldRow B 0 evenModeQuot l β) * hN) _

/-- **The polar field-only leaf.** `B.scale ^ 2` times the polar field-only part is
`fieldOnlyLeaf` with the stencil stages `Z = -(4 μ_l) fieldRow B 1 κ` of the mode and of its
two derivatives, `G = 0`, `G' = Z_Q - 8 R`, the rows `-(1 / (4 μ_l))` times the polar rows and
`-(1/4)` times the polar rows, where `R` is the radial first stage of the quotient. -/
theorem sq_smul_evFieldF_one (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 1 β =
      fieldOnlyLeaf B.scale (Real.sin β) (Real.cos β)
        (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β)
        (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv l β)
        (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv2 l β)
        (fun _ ↦ 0)
        (fun l ↦ -(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β -
          8 * fieldRow B 0 evenModeQuot l β)
        (fun l ↦ -(1 / (4 * evenAngularEigenvalue l)) • profPolarLaurent L l)
        (fun l ↦ (-(1 / 4) : ℝ) • profPolarLaurent L l) := by
  have hU := sq_mul_coefU hs β
  have hD1 := sq_mul_coefD1 hs β
  have hD2 := sq_mul_coefD2 hs β
  have hN := sq_mul_coefNq hs β
  rw [evFieldF_one_eq, smul_add, smul_rowCombination, smul_rowCombination]
  unfold fieldOnlyLeaf nodeU nodeD1 nodeD2
  congr 1
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination
        (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenMode l β) * hU +
        (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv l β) * hD1 +
        (-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeDeriv2 l β) * hD2) _
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination (-(-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l β) +
        8 * fieldRow B 0 evenModeQuot l β) * hN) _

/-- **The azimuthal field-only leaf.** `B.scale ^ 2` times the azimuthal field-only part is
`fieldOnlyLeaf` with the swirl first stages, `G = 0`, `G' = -R`, the swirl rows and the rows of
the angular Laplacian, where `R` is the swirl first stage of the quotient. -/
theorem sq_smul_evFieldF_two (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • evFieldF B 2 β =
      fieldOnlyLeaf B.scale (Real.sin β) (Real.cos β)
        (fun l ↦ fieldRow B 2 evenMode l β) (fun l ↦ fieldRow B 2 evenModeDeriv l β)
        (fun l ↦ fieldRow B 2 evenModeDeriv2 l β) (fun _ ↦ 0)
        (fun l ↦ -fieldRow B 2 evenModeQuot l β) (profSwirlLaurent L)
        (evenSwirlLapLaurent L) := by
  have hU := sq_mul_coefU hs β
  have hD1 := sq_mul_coefD1 hs β
  have hD2 := sq_mul_coefD2 hs β
  have hN := sq_mul_coefNq hs β
  rw [evFieldF_two_eq, smul_add, smul_rowCombination, smul_rowCombination]
  unfold fieldOnlyLeaf nodeU nodeD1 nodeD2
  congr 1
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination fieldRow B 2 evenMode l β * hU +
        fieldRow B 2 evenModeDeriv l β * hD1 + fieldRow B 2 evenModeDeriv2 l β * hD2) _
  · exact rowCombination_congr_left (fun l ↦ by
      linear_combination fieldRow B 2 evenModeQuot l β * hN) _

/-! ### The pressure rows with the scale cleared -/

/-- **The radial pressure row with the scale cleared**: `B.scale` times `evPressRow0` is the
combination of `sin β P' - sin² β Q` with the cosine rows, where `P'`, `Q` are the first stages
of the derivative of the pressure mode and of the quotient mode. -/
theorem smul_evPressRow0 (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale • evPressRow0 B β =
      rowCombination (fun l ↦ Real.sin β * pressRow B pressModeDeriv l β -
        Real.sin β ^ 2 * pressRow B cosQuotMode l β) (pressLaurent L) := by
  have h : B.scale * B.scale⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold evPressRow0
  rw [smul_rowCombination]
  exact rowCombination_congr_left (fun l ↦ by
    linear_combination (Real.sin β * pressRow B pressModeDeriv l β -
      Real.sin β ^ 2 * pressRow B cosQuotMode l β) * h) _

/-- **The polar pressure row with the scale cleared**: `B.scale` times `evPressRow1` is the
combination of the first stages of the quotient mode with the rows of `-2l sin (2lθ)`. -/
theorem smul_evPressRow1 (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale • evPressRow1 B β =
      rowCombination (fun l ↦ pressRow B cosQuotMode l β) (pressDerivLaurent L) := by
  have h : B.scale * B.scale⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold evPressRow1
  rw [smul_rowCombination]
  exact rowCombination_congr_left (fun l ↦ by
    linear_combination pressRow B cosQuotMode l β * h) _

end NavierStokes.Nonuniqueness.Exact.InverseResidual
