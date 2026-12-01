/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecDefs
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactLeaves
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact leaves of a stored odd field, as series of the exact vectors of the program

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) forms 23 vectors of scalars from 23 first stages
and reads each leaf as a series of one or two vectors on stored angular rows. The rules of the
even program bound the distance of each vector from the same combination of the exact first
stages (`vecExact`, `profVecExact`). Is each exact leaf (`residualLeaves`) the series of these
exact vectors on the exact rows that the stored rows stand for?

## The idea

Yes, leaf by leaf, by algebra on finite sums. Three things have to be matched.

* The polar first stages of the program stand for `4 μ_l` times the polar column sums,
  `μ_l = (2l+1)(2l+2)`, and the polar families of stored rows for the polar rows over `4 μ_l`:
  the factor moves from the scalars to the rows (`rowCombination_rescale`).
* `B.scale ^ 2` times the node constants of the drift and of the Laplacians are the
  polynomials `nodeU`, `nodeD1`, `nodeD2` in `sin β`, `cos β`, and `B.scale ^ 2` times the
  constant of the angular Laplacian is `-cos β`. The angular Laplacian couples the radial and
  the polar source, and the program splits it over two families of rows: the leaf `0` reads
  the zonal rows and the zonal rows times `μ_l`, the leaf `1` the polar rows over `4 μ_l` and
  over `4`.
* For the scale `22` of the fields, `B.scale ^ 2 λ sin β` is the factor `484 λ sin β` of the
  stages of the eigenvalue term, and `B.scale ^ 2 / B.scale` is the factor `22` of the stages
  of the pressure.

The exact first stages are listed in the order of the stage list of the program
(`stageReals` of `StageNear.lean`, `profileStageReals`), and the exact rows by family in the
numbering of the program (`familyLaurent`, `profileFamilyLaurent`). With the tables `leafVec`,
`leafFam`, `leafVec₂`, `leafFam₂` of `LeafRows.lean` each kind of leaf has one statement.

## Main results

Definitions (scope: all stored odd fields `B`, profiles `A`, numbers `λ`, angles `β`).

* `profileStageReals A β s`: the real number that the entry `17 ≤ s < 23` of the stage list
  stands for, at each column of the profile. The stages `s < 17` of a field are `stageReals`
  (`StageNear.lean`).
* `familyLaurent L f`: the exact rows of the family `f` of angular rows of the fields.
* `profileFamilyLaurent K f`: the exact rows of the family `f` of the profile.

Statements (scope: all `B`, `A`, `λ`, `β`; `sq_smul_fieldOnlyRow_zero`, `_one`, `_two` for
`B.scale ≠ 0`; the statements about the leaves `24, 25, 26` for `B.scale = 22`, and
`residualLeaves_eq_add_of_moved` for `B.scale = 22` also at the leaves `0, 1, 2`).

* `fieldValueRow_one_eq_scaled`, `fieldWeightedRow_one_eq_scaled`, `fieldDθRow_zero_eq`,
  `fieldDθRow_one_eq_scaled`, `massRow_one_eq_scaled`: the series whose stages or rows carry a
  factor.
* `sq_smul_fieldOnlyRow_zero`, `sq_smul_fieldOnlyRow_one`, `sq_smul_fieldOnlyRow_two`:
  `B.scale ^ 2` times the field-only parts as the two series of the program.
* `sq_smul_massRow_add_pressureGradientRow_zero`, `_one`, `_two`: `B.scale ^ 2` times the
  eigenvalue term plus the pressure gradient as the series of the program.
* `residualLeaves_eq_rowCombination_of_rounded` (`3 ≤ i ≤ 12`),
  `residualLeaves_eq_rowCombination_of_profile` (`13 ≤ i ≤ 22`),
  `residualLeaves_eq_add_of_moved` (`i = 0, 1, 2, 24, 25`), `residualLeaves_twentySix_eq`:
  the exact leaf `i` is the series of the exact vector `leafVec i` on the family `leafFam i`
  (plus the series of `leafVec₂ i` on `leafFam₂ i`).
* `residualLeaves_twentyThree`, `residualLeaves_of_le`: the leaf `23` is the row of `2 cos θ`,
  and the leaves from the 27th on are zero.

## Relations

`residualLeaves`, `stageValue`, `columnSum`, `fieldValueRow`, `fieldWeightedRow`,
`fieldDθRow`, `fieldQuotRow`, `fieldOnlyRow`, `massRow`, `pressureGradientRow`
(`ExactLeaves.lean`); `vecExact`, `profVecExact` (`Exact/InverseResidual/OperatorVecDefs.lean`);
`nodeU`, `nodeD1`, `nodeD2`, `sq_mul_coefU_eq`, `sq_mul_coefD1_eq`, `sq_mul_coefD2_eq`
(`OperatorLeavesCleared.lean`); `sq_mul_coefNq`, `smul_rowCombination`,
`rowCombination_congr_left`, `rowCombination_mul_rows`, `profU_one_eq`, `profW_one_eq`,
`profDθ_one_eq` (`OperatorSeriesNear.lean`); `rowCombination_rescale`,
`rowCombination_add_congr_left` (`OperatorLeafNear.lean`). The even family has the same
identities for its own leaves (`sq_smul_evFieldF_zero_series`, `evFieldU_one_eq_scaled`, …,
`OperatorLeafNear.lean`); `November.opStageExact`, `opProfExact`
(`ExactCert/OperatorRows/NodeDefs.lean`) list the exact stages of the even record, and
`opProfExact` is `profileStageReals` at its profile. The records `ColsNear` of the vectors
against `vecExact`, `profVecExact` are `OperatorKernel.vecRow_colsNear`, `vecRow_profColsNear`
(`OperatorVecSpec.lean`), applied to the record `K.base` of the odd program. `LeafNear.lean`
uses the identities for the distances of the leaves.

## What stays open

Nothing is said here about integers: the distances of the first stages from `stageReals` and
of the stored rows from `familyLaurent` are hypotheses of `LeafNear.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis Finset
open NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination scalarLaurent polarLaurent
  polarDerivLaurent swirlLaurent swirlDerivLaurent pressureLaurent)
open NavierStokes.Nonuniqueness.Determinant (coefU coefD1 coefD2 profU profW profDθ profQ
  swirlDivLaurent swirlLapLaurent pressureDerivLaurent profScalarLaurent
  profScalarDerivLaurent profPolarLaurent profPolarDerivLaurent profSwirlLaurent
  profSwirlDerivLaurent profSwirlQuotLaurent profRow sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv coefNq)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The exact first stages and the exact rows, in the numbering of the program -/

variable {M L N K : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The real first stages of the profile**, in the order of the stage list: the radial,
polar (times `-2 μ_l`, the transposed stencil, with `μ_l = (2l+2)(2l+3)`) and swirl column
sums against `sin ((2m+1)β)` (`17, 18, 19`) and against its derivative (`20, 21, 22`). Zero
elsewhere. These are the exact stages of the profile of the even program, for any profile. -/
def profileStageReals (β : ℝ) (s : ℕ) : Fin K → ℝ :=
  match s with
  | 17 => fun l ↦ profRow A 0 sinMode l β
  | 18 => fun l ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β
  | 19 => fun l ↦ profRow A 2 sinMode l β
  | 20 => fun l ↦ profRow A 0 sinModeDeriv l β
  | 21 => fun l ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinModeDeriv l β
  | 22 => fun l ↦ profRow A 2 sinModeDeriv l β
  | _ => fun _ ↦ 0

/-- **The exact rows of the family `f` of angular rows of the odd fields**, in the numbering
of the program, on the window `2L`: `0` the zonal harmonics of odd degree, `1` their
derivatives in `θ` (minus the polar basis), `2` the harmonics times `μ_l`, `3` the polar basis
over `4 μ_l`, `4` its derivative over `4 μ_l`, `5` the polar basis over `4`, `6`
`sin ((2l+2)θ)`, `7` its derivative, `8` its quotient by `sin θ`, `9` its angular Laplacian,
`10` `cos ((2l+1)θ)`, `12` `-(2l+1) sin ((2l+1)θ)`. Zero for the other indices. -/
def familyLaurent (L f : ℕ) : Fin L → ℕ → ℝ :=
  match f with
  | 0 => scalarLaurent L
  | 1 => fun l ↦ (-1 : ℝ) • polarLaurent L l
  | 2 => fun l ↦ angularEigenvalue l • scalarLaurent L l
  | 3 => fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l
  | 4 => fun l ↦ (1 / (4 * angularEigenvalue l)) • polarDerivLaurent L l
  | 5 => fun l ↦ (1 / 4 : ℝ) • polarLaurent L l
  | 6 => swirlLaurent L
  | 7 => swirlDerivLaurent L
  | 8 => swirlDivLaurent L
  | 9 => swirlLapLaurent L
  | 10 => pressureLaurent L
  | 12 => pressureDerivLaurent L
  | _ => 0

/-- **The exact rows of the family `f` of angular rows of the profile**, in the numbering of
the program, on the window `2K`: `0` the scalar rows, `1` their derivatives, `2` minus the
polar rows over `2 μ_l`, `3` their derivatives, `4` the swirl rows, `5` their derivatives, `6`
their quotients by `sin θ`. Zero for the other indices. -/
def profileFamilyLaurent (K f : ℕ) : Fin K → ℕ → ℝ :=
  match f with
  | 0 => profScalarLaurent K
  | 1 => profScalarDerivLaurent K
  | 2 => fun l ↦ -(1 / (2 * evenAngularEigenvalue l)) • profPolarLaurent K l
  | 3 => fun l ↦ -(1 / (2 * evenAngularEigenvalue l)) • profPolarDerivLaurent K l
  | 4 => profSwirlLaurent K
  | 5 => profSwirlDerivLaurent K
  | 6 => profSwirlQuotLaurent K
  | _ => 0

/-- The scale `4 μ_l` of the polar first stages of an odd field is not zero. -/
theorem four_mul_angularEigenvalue_ne_zero (l : Fin L) : 4 * angularEigenvalue l ≠ 0 := by
  have h : angularEigenvalue l ≠ 0 := by
    unfold angularEigenvalue
    positivity
  exact mul_ne_zero four_ne_zero h

/-! ### The series whose stages or rows carry a factor -/

/-- **The polar velocity series in the form of the program** (the leaf `4`): the combination
of the stages `4 μ_l G_l` with the polar rows over `4 μ_l`, for the polar first-stage values
`G_l`. -/
theorem fieldValueRow_one_eq_scaled (β : ℝ) :
    fieldValueRow B 1 β =
      rowCombination (fun l ↦ 4 * angularEigenvalue l * stageValue B 1 .value l β)
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) :=
  rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l) _ _

/-- **The weighted derivative of the polar series in the form of the program** (the leaf
`7`), with the stages `4 μ_l G_l` of the value and of the derivative. -/
theorem fieldWeightedRow_one_eq_scaled (β : ℝ) :
    fieldWeightedRow B 1 β =
      rowCombination (fun l ↦
          Real.cos β * (4 * angularEigenvalue l * stageValue B 1 .deriv l β) -
            Real.sin β * (4 * angularEigenvalue l * stageValue B 1 .value l β))
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) :=
  (rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l) _ _).trans
    (rowCombination_congr_left (fun l ↦ by ring) _)

/-- **The derivative in `θ` of the radial series in the form of the program** (the leaf `9`):
the combination of the radial first-stage values with minus the polar basis, the derivative of
the zonal harmonics. -/
theorem fieldDθRow_zero_eq (β : ℝ) :
    fieldDθRow B 0 β =
      rowCombination (fun l ↦ stageValue B 0 .value l β)
        (fun l ↦ (-1 : ℝ) • polarLaurent L l) := by
  have e : fieldDθRow B 0 β =
      rowCombination (fun l ↦ -stageValue B 0 .value l β) (polarLaurent L) := rfl
  rw [e]
  funext q
  simp only [rowCombination, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The derivative in `θ` of the polar series in the form of the program** (the leaf `10`):
the combination of the stages `4 μ_l G_l` with the derivative of the polar basis over
`4 μ_l`. -/
theorem fieldDθRow_one_eq_scaled (β : ℝ) :
    fieldDθRow B 1 β =
      rowCombination (fun l ↦ 4 * angularEigenvalue l * stageValue B 1 .value l β)
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarDerivLaurent L l) :=
  rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l) _ _

/-- **The polar weighted velocity in the form of the program**: the combination of
`sin β (4 μ_l G_l)` with the polar rows over `4 μ_l`, for the quotients `G_l` by `cos β` of
the polar source. -/
theorem massRow_one_eq_scaled (β : ℝ) :
    massRow B 1 β =
      rowCombination (fun l ↦
          Real.sin β * (4 * angularEigenvalue l * stageValue B 1 .divCos l β))
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) :=
  (rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l) _ _).trans
    (rowCombination_congr_left (fun l ↦ by ring) _)

/-! ### The field-only parts: the leaves `0`, `1`, `2` -/

/-- **The leaf `0`: the radial field-only part as the two series of the program.** For
`B.scale ≠ 0`, `B.scale ^ 2` times the radial field-only part is the combination of
`nodeU F + nodeD1 F' + nodeD2 F'' + (cos β / 2) (4 Q + 4 μ_l R)` with the zonal rows plus the
combination of `cos β Q` with `μ_l` times the zonal rows, where `F`, `F'`, `F''`, `Q` are the
radial first-stage values of the mode, of its two derivatives and of its quotient by `sin β`,
and `R` the polar one of the quotient. -/
theorem sq_smul_fieldOnlyRow_zero (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • fieldOnlyRow B 0 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) * stageValue B 0 .value l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * stageValue B 0 .deriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * stageValue B 0 .deriv2 l β +
          Real.cos β / 2 * (4 * stageValue B 0 .divSin l β +
            4 * angularEigenvalue l * stageValue B 1 .divSin l β))
        (scalarLaurent L) +
      rowCombination (fun l ↦ Real.cos β * stageValue B 0 .divSin l β)
        (fun l ↦ angularEigenvalue l • scalarLaurent L l) := by
  have hU := sq_mul_coefU_eq hs β
  have hD1 := sq_mul_coefD1_eq hs β
  have hD2 := sq_mul_coefD2_eq hs β
  have hN := sq_mul_coefNq hs β
  have e : fieldOnlyRow B 0 β =
      rowCombination (fun l ↦ coefU B.scale β * stageValue B 0 .value l β +
        coefD1 B.scale β * stageValue B 0 .deriv l β +
        coefD2 B.scale β * stageValue B 0 .deriv2 l β +
        coefNq B.scale β * -((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
          2 * angularEigenvalue l * stageValue B 1 .divSin l β)) (scalarLaurent L) := rfl
  rw [e]
  funext q
  simp only [rowCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination
    (stageValue B 0 .value l β * scalarLaurent L l q) * hU +
    (stageValue B 0 .deriv l β * scalarLaurent L l q) * hD1 +
    (stageValue B 0 .deriv2 l β * scalarLaurent L l q) * hD2 +
    (-((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
      2 * angularEigenvalue l * stageValue B 1 .divSin l β) * scalarLaurent L l q) * hN

/-- **The leaf `1`: the polar field-only part as the two series of the program.** For
`B.scale ≠ 0`, `B.scale ^ 2` times the polar field-only part is the combination of
`nodeU Z + nodeD1 Z' + nodeD2 Z''` with the polar rows over `4 μ_l` plus the combination of
`cos β (Z_Q + 8 Q)` with the polar rows over `4`, where `Z = 4 μ_l G` are the stages of the
polar source (mode, two derivatives, quotient by `sin β`) and `Q` is the radial first-stage
value of the quotient. -/
theorem sq_smul_fieldOnlyRow_one (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • fieldOnlyRow B 1 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) *
            (4 * angularEigenvalue l * stageValue B 1 .value l β) +
          nodeD1 B.scale (Real.sin β) (Real.cos β) *
            (4 * angularEigenvalue l * stageValue B 1 .deriv l β) +
          nodeD2 (Real.sin β) (Real.cos β) *
            (4 * angularEigenvalue l * stageValue B 1 .deriv2 l β))
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) +
      rowCombination (fun l ↦ Real.cos β *
          (4 * angularEigenvalue l * stageValue B 1 .divSin l β +
            8 * stageValue B 0 .divSin l β))
        (fun l ↦ (1 / 4 : ℝ) • polarLaurent L l) := by
  have hU := sq_mul_coefU_eq hs β
  have hD1 := sq_mul_coefD1_eq hs β
  have hD2 := sq_mul_coefD2_eq hs β
  have hN := sq_mul_coefNq hs β
  have e : fieldOnlyRow B 1 β =
      rowCombination (fun l ↦ coefU B.scale β * stageValue B 1 .value l β +
        coefD1 B.scale β * stageValue B 1 .deriv l β +
        coefD2 B.scale β * stageValue B 1 .deriv2 l β +
        coefNq B.scale β * -(angularEigenvalue l * stageValue B 1 .divSin l β +
          2 * stageValue B 0 .divSin l β)) (polarLaurent L) := rfl
  rw [e]
  funext q
  simp only [rowCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  have hμ : 4 * angularEigenvalue l * (1 / (4 * angularEigenvalue l)) = 1 :=
    mul_one_div_cancel (four_mul_angularEigenvalue_ne_zero l)
  linear_combination
    (stageValue B 1 .value l β * polarLaurent L l q) * hU +
    (stageValue B 1 .deriv l β * polarLaurent L l q) * hD1 +
    (stageValue B 1 .deriv2 l β * polarLaurent L l q) * hD2 +
    (-(angularEigenvalue l * stageValue B 1 .divSin l β + 2 * stageValue B 0 .divSin l β) *
      polarLaurent L l q) * hN -
    ((nodeU B.scale (Real.sin β) (Real.cos β) * stageValue B 1 .value l β +
      nodeD1 B.scale (Real.sin β) (Real.cos β) * stageValue B 1 .deriv l β +
      nodeD2 (Real.sin β) (Real.cos β) * stageValue B 1 .deriv2 l β) *
      polarLaurent L l q) * hμ

/-- **The leaf `2`: the azimuthal field-only part as the two series of the program.** For
`B.scale ≠ 0`, `B.scale ^ 2` times the azimuthal field-only part is the combination of
`nodeU H + nodeD1 H' + nodeD2 H''` with the rows `sin ((2l+2)θ)` plus the combination of
`-(cos β Q)` with the rows of their angular Laplacian, for the swirl first-stage values. -/
theorem sq_smul_fieldOnlyRow_two (hs : B.scale ≠ 0) (β : ℝ) :
    B.scale ^ 2 • fieldOnlyRow B 2 β =
      rowCombination (fun l ↦
          nodeU B.scale (Real.sin β) (Real.cos β) * stageValue B 2 .value l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * stageValue B 2 .deriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * stageValue B 2 .deriv2 l β)
        (swirlLaurent L) +
      rowCombination (fun l ↦ -(Real.cos β * stageValue B 2 .divSin l β))
        (swirlLapLaurent L) := by
  have hU := sq_mul_coefU_eq hs β
  have hD1 := sq_mul_coefD1_eq hs β
  have hD2 := sq_mul_coefD2_eq hs β
  have hN := sq_mul_coefNq hs β
  have e : fieldOnlyRow B 2 β =
      rowCombination (fun l ↦ coefU B.scale β * stageValue B 2 .value l β +
        coefD1 B.scale β * stageValue B 2 .deriv l β +
        coefD2 B.scale β * stageValue B 2 .deriv2 l β) (swirlLaurent L) +
      coefNq B.scale β • rowCombination (fun l ↦ stageValue B 2 .divSin l β)
        (swirlLapLaurent L) := rfl
  rw [e, smul_add, smul_smul, smul_rowCombination (B.scale ^ 2),
    smul_rowCombination (B.scale ^ 2 * coefNq B.scale β)]
  exact rowCombination_add_congr_left
    (fun l ↦ by
      linear_combination stageValue B 2 .value l β * hU + stageValue B 2 .deriv l β * hD1 +
        stageValue B 2 .deriv2 l β * hD2)
    (fun l ↦ by linear_combination stageValue B 2 .divSin l β * hN) _ _

/-! ### The eigenvalue term and the pressure gradient: the leaves `24`, `25`, `26` -/

/-- **The leaf `24` as the two series of the program.** For a field of the scale `22`,
`B.scale ^ 2` times `λ` times the radial weighted velocity plus the radial pressure gradient
is the combination of `484 λ sin β D` with the zonal rows plus the combination of
`sin β (22 cos β P') - sin² β (22 P)` with the rows `cos ((2l+1)θ)`, where `D` is the quotient
by `cos β` of the radial source and `P`, `P'` are the column sums of the pressure and of its
derivative. -/
theorem sq_smul_massRow_add_pressureGradientRow_zero (hB : B.scale = 22) (lam β : ℝ) :
    B.scale ^ 2 • (lam • massRow B 0 β + pressureGradientRow B 0 β) =
      rowCombination (fun l ↦ 484 * lam * Real.sin β * stageValue B 0 .divCos l β)
        (scalarLaurent L) +
      rowCombination (fun l ↦
          Real.sin β * (22 * Real.cos β * columnSum B.pressure evenModeDeriv l β) -
            Real.sin β ^ 2 * (22 * columnSum B.pressure evenMode l β))
        (pressureLaurent L) := by
  have e : massRow B 0 β =
      rowCombination (fun l ↦ Real.sin β * stageValue B 0 .divCos l β) (scalarLaurent L) :=
    rfl
  have e' : pressureGradientRow B 0 β = (1 / B.scale) • rowCombination (fun l ↦
      Real.sin β * Real.cos β * columnSum B.pressure evenModeDeriv l β -
        Real.sin β ^ 2 * columnSum B.pressure evenMode l β) (pressureLaurent L) := rfl
  rw [e, e', smul_add, smul_smul, smul_smul, smul_rowCombination (B.scale ^ 2 * lam),
    smul_rowCombination (B.scale ^ 2 * (1 / B.scale)), hB]
  exact rowCombination_add_congr_left (fun l ↦ by ring) (fun l ↦ by ring) _ _

/-- **The leaf `25` as the two series of the program.** For a field of the scale `22`,
`B.scale ^ 2` times `λ` times the polar weighted velocity plus the polar pressure gradient is
the combination of `484 λ sin β (4 μ_l D)` with the polar rows over `4 μ_l` plus the
combination of `22 P` with the rows `-(2l+1) sin ((2l+1)θ)`, where `D` is the quotient by
`cos β` of the polar source and `P` the column sum of the pressure. -/
theorem sq_smul_massRow_add_pressureGradientRow_one (hB : B.scale = 22) (lam β : ℝ) :
    B.scale ^ 2 • (lam • massRow B 1 β + pressureGradientRow B 1 β) =
      rowCombination (fun l ↦ 484 * lam * Real.sin β *
          (4 * angularEigenvalue l * stageValue B 1 .divCos l β))
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) +
      rowCombination (fun l ↦ 22 * columnSum B.pressure evenMode l β)
        (pressureDerivLaurent L) := by
  have e' : pressureGradientRow B 1 β = (1 / B.scale) • rowCombination
      (fun l ↦ columnSum B.pressure evenMode l β) (pressureDerivLaurent L) := rfl
  rw [massRow_one_eq_scaled, e', smul_add, smul_smul, smul_smul,
    smul_rowCombination (B.scale ^ 2 * lam),
    smul_rowCombination (B.scale ^ 2 * (1 / B.scale)), hB]
  exact rowCombination_add_congr_left (fun l ↦ by ring) (fun l ↦ by ring) _ _

/-- **The leaf `26` as the series of the program.** For a field of the scale `22`,
`B.scale ^ 2` times `λ` times the azimuthal weighted velocity, plus the azimuthal pressure
gradient, which is zero, is the combination of `484 λ sin β D` with the rows `sin ((2l+2)θ)`,
where `D` is the quotient by `cos β` of the swirl source. -/
theorem sq_smul_massRow_add_pressureGradientRow_two (hB : B.scale = 22) (lam β : ℝ) :
    B.scale ^ 2 • (lam • massRow B 2 β + pressureGradientRow B 2 β) =
      rowCombination (fun l ↦ 484 * lam * Real.sin β * stageValue B 2 .divCos l β)
        (swirlLaurent L) := by
  have e : massRow B 2 β =
      rowCombination (fun l ↦ Real.sin β * stageValue B 2 .divCos l β) (swirlLaurent L) :=
    rfl
  have e' : pressureGradientRow B 2 β = 0 := rfl
  rw [e, e', add_zero, smul_smul, smul_rowCombination (B.scale ^ 2 * lam), hB]
  exact rowCombination_congr_left (fun l ↦ by ring) _

/-! ### Every exact leaf as the series of the exact vectors -/

/-- **The exact leaves `3` to `12` are series of the exact vectors.** For `3 ≤ i ≤ 12` the
exact leaf `i` of a stored odd field is the combination of the exact vector `leafVec i`
(`vecExact` at the real first stages) with the exact rows of the family `leafFam i`. Six
leaves hold by definition; the polar ones move the factor `4 μ_l` to the rows, and the
derivative in `θ` of the radial series moves a sign. -/
theorem residualLeaves_eq_rowCombination_of_rounded (lam β : ℝ) {i : ℕ} (h3 : 3 ≤ i)
    (h12 : i ≤ 12) :
    residualLeaves B A lam β i =
      rowCombination (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β)
        (leafVec i)) (familyLaurent L (leafFam i)) := by
  interval_cases i
  · rfl
  · exact fieldValueRow_one_eq_scaled B β
  · rfl
  · rfl
  · exact fieldWeightedRow_one_eq_scaled B β
  · rfl
  · exact fieldDθRow_zero_eq B β
  · exact fieldDθRow_one_eq_scaled B β
  · rfl
  · rfl

/-- **The exact leaves `13` to `22` are series of the exact vectors of the profile.** For
`13 ≤ i ≤ 22` the exact leaf `i` is the combination of the exact vector `leafVec i` of the
profile (`profVecExact` at the real first stages of the profile) with the exact rows of the
family `leafFam i` of the profile. It does not depend on the field or on `λ`. -/
theorem residualLeaves_eq_rowCombination_of_profile (lam β : ℝ) {i : ℕ} (h13 : 13 ≤ i)
    (h22 : i ≤ 22) :
    residualLeaves B A lam β i =
      rowCombination (profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β)
        (leafVec i)) (profileFamilyLaurent K (leafFam i)) := by
  interval_cases i
  · rfl
  · exact profU_one_eq A β
  · rfl
  · rfl
  · exact profW_one_eq A β
  · rfl
  · rfl
  · exact profDθ_one_eq A β
  · rfl
  · rfl

/-- **The exact leaves `0, 1, 2, 24, 25` are sums of two series of the exact vectors.** For a
field of the scale `22` and `i = 0, 1, 2, 24, 25`, the exact leaf `i` is the combination of
the exact vector `leafVec i` with the exact rows of the family `leafFam i` plus the
combination of the exact vector `leafVec₂ i` with the exact rows of the family `leafFam₂ i`. -/
theorem residualLeaves_eq_add_of_moved (hB : B.scale = 22) (lam β : ℝ) {i : ℕ}
    (h : i ≤ 2 ∨ i = 24 ∨ i = 25) :
    residualLeaves B A lam β i =
      rowCombination (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β)
        (leafVec i)) (familyLaurent L (leafFam i)) +
      rowCombination (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β)
        (leafVec₂ i)) (familyLaurent L (leafFam₂ i)) := by
  have hs : B.scale ≠ 0 := by
    rw [hB]
    norm_num
  rcases h with h | rfl | rfl
  · interval_cases i
    · exact sq_smul_fieldOnlyRow_zero B hs β
    · exact sq_smul_fieldOnlyRow_one B hs β
    · exact sq_smul_fieldOnlyRow_two B hs β
  · exact sq_smul_massRow_add_pressureGradientRow_zero B hB lam β
  · exact sq_smul_massRow_add_pressureGradientRow_one B hB lam β

/-- **The exact leaf `26` is a series of an exact vector**: for a field of the scale `22`, the
combination of the exact vector `14` with the exact rows of the family `6`. -/
theorem residualLeaves_twentySix_eq (hB : B.scale = 22) (lam β : ℝ) :
    residualLeaves B A lam β 26 =
      rowCombination (vecExact B.scale (Real.sin β) (Real.cos β) (stageReals B lam β) 14)
        (familyLaurent L 6) :=
  sq_smul_massRow_add_pressureGradientRow_two B hB lam β

/-- The exact leaf `23` is the row `(1, 0, 1)` of `2 cos θ`. -/
theorem residualLeaves_twentyThree (lam β : ℝ) : residualLeaves B A lam β 23 = twoCosRow :=
  rfl

/-- The exact leaves from the 27th on are zero. -/
theorem residualLeaves_of_le (lam β : ℝ) {i : ℕ} (h : 27 ≤ i) :
    residualLeaves B A lam β i = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

end NavierStokes.Nonuniqueness.Exact.OddPrograms
