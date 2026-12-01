/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowSizes
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.AngularRowPrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ResidualRowScaled
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowParity
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VectorNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The integer angular rows of the odd program against the exact rows

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) multiplies its scalars with integer rows of
coefficients in `θ`: the entries `oddAngEntry κ l t` of thirteen families on the grid `2^-80`.
How far is an entry from the coefficient of the exact row of its family, at which slots can it
be different from zero, and when does a packed row hold it?

## The idea

An entry is level 8's exact fraction `resNum f l t / resDen f l` of a family `f`, times a power
of two, rounded to the nearest integer, with a sign: `oddAngEntry κ l t = s R`, where `R` is the
rounding of `2^e` times the fraction and `f`, `e`, `s` are three numbers of the family `κ`.
Three facts about the fractions give the answers.

* Level 8's rounding `symRound` gives a nearest integer in the sense of the even program
  (`NearestInt`). So the rounded number over `2^q` is within `1 / 2^(q+1)` of `2^e / 2^q` times
  the fraction, and the fraction is the entry of level 8's exact row `resFamExact f l`. For
  `e = 80, 81, 79` and `q = 80` the factor is `1`, `2`, `1/2`. With the sign this is the exact
  row of the family of the odd program: level 8's row; minus the polar basis, which is twice
  level 8's row `-P_l / 2`; and the polar rows over `4 μ_l` and over `4`, which are minus half
  of level 8's rows over `-2 μ_l` and of `-P_l / 2`.
* A zero numerator gives a zero entry, and every family of level 8 has its nonzero numerators
  on the slots of one parity: each numerator tests the distance of the slot to the centre `300`,
  and the distance has the parity of the slot.
* A signed slot of a packed row is the entry that was packed, if the entry fits the slot.

The first two facts are statements about level 8's fractions on any grid, with no mention of
the odd program; they are in `ResidualRowScaled.lean`.

## Main results

All for the odd program (scope: the thirteen families `κ < 13`, all slots; all columns for the
zero pattern, the columns `l < 150` for the distance).

* `oddAngSource`, `oddAngShift`, `oddAngSign` (definitions) and `oddAngEntry_eq_mul`: an entry
  is a signed rounded fraction of level 8.
* `oddAngEntry_parity`: a nonzero entry sits at a slot `t` with `t % 2 = fieldFamilyParity κ`.
* `abs_oddAngEntry_div_sub_le`: the entry over `2^80` is within `1 / 2^81` of the entry of
  `familyLaurent 150 κ l`.
* `signedSlot_oddAngRow` (all widths, all families, columns and slots `t < 601`): a signed slot
  of `oddAngRow W κ l` is the entry, if the entry fits.

## Relations

`oddAngEntry`, `oddAngRow` (`AngularRowPrograms.lean`); `fieldFamilyParity` (`RowParity.lean`);
`familyLaurent` (`VectorNear.lean`). Level 8's fractions on any grid:
`Determinant.resRowScaled`, `resRowScaled_eq_zero_of_mod_two_ne`,
`abs_div_sub_le_of_eq_mul_resRowScaled`, `angularMu_eq_angularEigenvalue`
(`ResidualRowScaled.lean`). Level 8: `Determinant.resFamExact`
(`Determinant/ResidualFamilyValues.lean`), `resPar` (`Determinant/ResidualSeriesBounds.lean`),
`resFamExact_coe_zero` to `resFamExact_coe_ten` (`Determinant/ResidualExactSeries.lean`),
`angularMu` (`Determinant/EnergySpec.lean`). The twins of the statements here in the even
program are `angEntry_parity` (`Exact/InverseResidual/AngularRowParity.lean`),
`abs_angEntry_zero_sub_le` to `abs_angEntry_fourteen_sub_le` and `signedSlot_angRow`
(`AngularRowSizes.lean`). SymLean's `signedSlot_biasedPack`, `FitsSlot`. The records of the
November data use the statements in `ExactCert/OddPrograms/AngularNear.lean`, for the
hypothesis `hlam` of `RowKernel.leafRow_parity` (`RowParity.lean`) and the field `near` of
`RowKernel.AngularNear` (`LeafNear.lean`).

## What stays open

The sizes of the entries are not bounded here: a record gets them from a kernel check of its
stored rows. The entries of the six families of sines and cosines (`6` to `10`, `12`) are
integers or half integers times `2^80`, so their distance is zero; only the bound `1 / 2^81`
is stated, for all families at once.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (scalarLaurent polarLaurent polarDerivLaurent)
open NavierStokes.Nonuniqueness.Determinant (resRowScaled resPar resFamExact angularMu
  resRowScaled_eq_zero_of_mod_two_ne abs_div_sub_le_of_eq_mul_resRowScaled
  angularMu_eq_angularEigenvalue resFamExact_coe_zero resFamExact_coe_one resFamExact_coe_two
  resFamExact_coe_three resFamExact_coe_four resFamExact_coe_five resFamExact_coe_six
  resFamExact_coe_seven resFamExact_coe_eight resFamExact_coe_nine resFamExact_coe_ten)

/-! ### The three numbers of a family -/

/-- The family of level 8 whose exact fractions the family `κ` of the odd program rounds: `0`
the zonal rows, `10` the rows `-P_l / 2` (for `κ = 1, 5`), `9` the zonal rows times `μ_l`, `1`
and `2` the polar rows and their derivatives over `-2 μ_l`, `3`, `5`, `6`, `4` the rows of
`sin ((2l+2)θ)`, `7`, `8` the rows of the pressure. The family `11`, which is zero, is listed
with `0`, as every index from `13` on. -/
def oddAngSource (κ : ℕ) : ℕ := List.getD [0, 10, 9, 1, 2, 10, 3, 5, 6, 4, 7, 0, 8] κ 0

/-- The scale of the rounding of the family `κ` of the odd program: its entries are `2^e` times
level 8's fractions, rounded, with `e = 81` for `κ = 1`, `e = 79` for `κ = 3, 4, 5` and
`e = 80` for the others. -/
def oddAngShift (κ : ℕ) : ℕ :=
  List.getD [80, 81, 80, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80] κ 80

/-- The sign of the family `κ` of the odd program: `-1` for the polar families `3, 4, 5`, `0`
for the family `11` and from `13` on, which are zero, and `1` for the others. -/
def oddAngSign (κ : ℕ) : ℤ := List.getD [1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 0, 1] κ 0

/-- The family of level 8 that a family of the odd program rounds is one of the eighteen. -/
theorem oddAngSource_lt : ∀ κ < 13, oddAngSource κ < 18 := by decide

/-- A family of the odd program that is not zero has the parity of the family of level 8 that
it rounds. -/
theorem resPar_oddAngSource :
    ∀ κ < 13, oddAngSign κ ≠ 0 → resPar (oddAngSource κ) = fieldFamilyParity κ := by decide

/-! ### An entry as a signed rounded fraction of level 8 -/

/-- **An entry of the odd program is a signed rounded fraction of level 8.** For the thirteen
families, every column and every slot: `oddAngEntry κ l t` is `oddAngSign κ` times the entry of
level 8's family `oddAngSource κ` on the grid `2^-e`, `e = oddAngShift κ`. -/
theorem oddAngEntry_eq_mul {κ : ℕ} (hκ : κ < 13) (l t : ℕ) :
    oddAngEntry κ l t =
      oddAngSign κ * resRowScaled (oddAngShift κ) (oddAngSource κ) l t := by
  interval_cases κ
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (zero_mul _).symm
  · exact (one_mul _).symm

/-! ### The zero pattern -/

/-- **The zero pattern of the angular rows of the odd program.** For the thirteen families,
every column `l` and every slot `t`: a nonzero entry `oddAngEntry κ l t` sits at a slot of the
parity `fieldFamilyParity κ`. The reason is the zero pattern of the numerators of level 8
(`resNum_eq_zero_of_mod_two_ne`); the family `11` has no nonzero entry. -/
theorem oddAngEntry_parity {κ : ℕ} (hκ : κ < 13) (l : ℕ) {t : ℕ}
    (h : oddAngEntry κ l t ≠ 0) : t % 2 = fieldFamilyParity κ := by
  rw [oddAngEntry_eq_mul hκ l t] at h
  have hpar : t % 2 = resPar (oddAngSource κ) := by
    by_contra hne
    exact right_ne_zero_of_mul h
      (resRowScaled_eq_zero_of_mod_two_ne (oddAngSource_lt κ hκ) _ l hne)
  exact hpar.trans (resPar_oddAngSource κ hκ (left_ne_zero_of_mul h))

/-! ### The distance to the exact rows -/

/-- **The entries of the angular rows of the odd program against the exact rows.** For the
thirteen families, the 150 columns and every slot `t`: the entry `oddAngEntry κ l t` over
`2^80` is within `1 / 2^81` of the entry of the exact row `familyLaurent 150 κ l` of the
family: the zonal harmonics, minus the polar basis, the harmonics times `μ_l`, the polar basis
and its derivative over `4 μ_l`, the polar basis over `4`, the rows of `sin ((2l+2)θ)`, of its
derivative, of its quotient by `sin θ` and of its angular Laplacian, the rows of
`cos ((2l+1)θ)` and of its derivative; the family `11` is zero on both sides. Each family is
the rounding of a multiple `1`, `2` or `-1/2` of a row of level 8
(`abs_div_sub_le_of_eq_mul_resRowScaled`). -/
theorem abs_oddAngEntry_div_sub_le {κ : ℕ} (hκ : κ < 13) (l : Fin 150) (t : ℕ) :
    |(oddAngEntry κ l t : ℝ) / 2 ^ 80 - familyLaurent 150 κ l t| ≤ 1 / 2 ^ 81 := by
  have hx := oddAngEntry_eq_mul hκ l t
  have h10 : resFamExact 10 l t = -(1 / 2) * polarLaurent 150 l t :=
    congrFun (resFamExact_coe_ten l) t
  interval_cases κ
  · -- `0`: the zonal harmonics, level 8's family `0`
    have hv : familyLaurent 150 0 l t = 1 * resFamExact 0 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_zero l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 0) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `1`: minus the polar basis, twice level 8's family `10`
    have hv : familyLaurent 150 1 l t = 2 * resFamExact 10 l t := by
      rw [h10]
      change (-1 : ℝ) * polarLaurent 150 l t = 2 * (-(1 / 2) * polarLaurent 150 l t)
      ring
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 10) (e := 81) (q := 80) (s := 1) (c := 2)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `2`: the harmonics times `μ_l`, level 8's family `9`
    have h9 : resFamExact 9 l t = angularMu l * scalarLaurent 150 l t :=
      congrFun (resFamExact_coe_nine l) t
    have hv : familyLaurent 150 2 l t = 1 * resFamExact 9 l t := by
      rw [h9, one_mul, angularMu_eq_angularEigenvalue l]
      rfl
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 9) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `3`: the polar basis over `4 μ_l`, minus half of level 8's family `1`
    have h1 : resFamExact 1 l t = -(2 * angularMu l)⁻¹ * polarLaurent 150 l t :=
      congrFun (resFamExact_coe_one l) t
    have hv : familyLaurent 150 3 l t = -(1 / 2) * resFamExact 1 l t := by
      rw [h1, angularMu_eq_angularEigenvalue l]
      change 1 / (4 * angularEigenvalue l) * polarLaurent 150 l t =
        -(1 / 2) * (-(2 * angularEigenvalue l)⁻¹ * polarLaurent 150 l t)
      ring
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 1) (e := 79) (q := 80) (s := -1)
      (c := -(1 / 2)) (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `4`: the derivative of the polar basis over `4 μ_l`, minus half of the family `2`
    have h2 : resFamExact 2 l t = -(2 * angularMu l)⁻¹ * polarDerivLaurent 150 l t :=
      congrFun (resFamExact_coe_two l) t
    have hv : familyLaurent 150 4 l t = -(1 / 2) * resFamExact 2 l t := by
      rw [h2, angularMu_eq_angularEigenvalue l]
      change 1 / (4 * angularEigenvalue l) * polarDerivLaurent 150 l t =
        -(1 / 2) * (-(2 * angularEigenvalue l)⁻¹ * polarDerivLaurent 150 l t)
      ring
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 2) (e := 79) (q := 80) (s := -1)
      (c := -(1 / 2)) (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `5`: the polar basis over `4`, minus half of level 8's family `10`
    have hv : familyLaurent 150 5 l t = -(1 / 2) * resFamExact 10 l t := by
      rw [h10]
      change (1 / 4 : ℝ) * polarLaurent 150 l t = -(1 / 2) * (-(1 / 2) * polarLaurent 150 l t)
      ring
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 10) (e := 79) (q := 80) (s := -1)
      (c := -(1 / 2)) (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `6`: the rows of `sin ((2l+2)θ)`, level 8's family `3`
    have hv : familyLaurent 150 6 l t = 1 * resFamExact 3 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_three l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 3) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `7`: the derivatives of these rows, level 8's family `5`
    have hv : familyLaurent 150 7 l t = 1 * resFamExact 5 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_five l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 5) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `8`: their quotients by `sin θ`, level 8's family `6`
    have hv : familyLaurent 150 8 l t = 1 * resFamExact 6 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_six l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 6) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `9`: their angular Laplacian rows, level 8's family `4`
    have hv : familyLaurent 150 9 l t = 1 * resFamExact 4 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_four l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 4) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `10`: the rows of `cos ((2l+1)θ)`, level 8's family `7`
    have hv : familyLaurent 150 10 l t = 1 * resFamExact 7 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_seven l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 7) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `11`: zero on both sides
    have hv : familyLaurent 150 11 l t = 0 * resFamExact 0 l t := (zero_mul _).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 0) (e := 80) (q := 80) (s := 0) (c := 0)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv
  · -- `12`: the rows of `-(2l+1) sin ((2l+1)θ)`, level 8's family `8`
    have hv : familyLaurent 150 12 l t = 1 * resFamExact 8 l t :=
      ((one_mul _).trans (congrFun (resFamExact_coe_eight l) t)).symm
    exact abs_div_sub_le_of_eq_mul_resRowScaled (f := 8) (e := 80) (q := 80) (s := 1) (c := 1)
      (by norm_num) l.isLt hx (by decide) (by norm_num) hv

/-! ### The slots of a packed row -/

/-- **A signed slot of the row of the program is the entry**, for every width, family, column
and slot `t < 601`, if the entry fits the slot. With `fitsSlot_of_natAbs_le` the hypothesis
follows from a bound `|oddAngEntry κ l t| ≤ m` with `2m < 2^W`. -/
theorem signedSlot_oddAngRow {W κ l t : ℕ} (ht : t < 601)
    (hf : FitsSlot W (oddAngEntry κ l t)) :
    signedSlot W t (oddAngRow W κ l) = oddAngEntry κ l t :=
  signedSlot_biasedPack (n := 601) ht hf

end NavierStokes.Nonuniqueness.Exact.OddPrograms
