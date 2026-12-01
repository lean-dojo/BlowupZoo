/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorDataNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowsNovember
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ProfileRows
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorFormSound

/-!
# The data rows and the moment row of the operator rows of the November data

## Motivation

The theorems about the first stages of the row program of (4.77) of arXiv:2509.25116v3 (p. 43)
take one hypothesis about the data rows of a record: `OperatorKernel.DataNear`, which says what
the rows of the fields, of their pressure, of the tables and of the profile hold. Does the
record of the November data satisfy it, and for which fields, tables and profile?

## The idea

Each part is a statement that the tree already has, rewritten for the rows of `opKernel`:
the velocity rows are those of the interaction program of (4.85) (`opKernel_fieldData`), the
pressure rows are the words of the files (`opPress_value`), the rows of the tables are the
stored rows spread to wide slots (`inverseTableWide_eq`, `signedSlot_tableSpreadRow`), and the
rows of the profile are within `2^-120` of the words of the file
(`Residual.abs_u1_sub_profileRad_le`, `Residual.abs_u3_sub_profileSw_le`).

## Main results

One example (the November data).

* `opField`, `opStoredPressure`, `opTableCoeffs`: the fields `operatorEven j`, the stored
  pressure and the coefficients of the stored tables as functions of a natural index.
* `abs_profile_radial_sub_le`, `abs_profile_swirl_sub_le`: the coefficients of the profile
  against its stored rows.
* `opKernel_dataNear`: `opKernel.DataNear 103 40 120 (1 / 2^120) opField opStoredPressure
  opTableCoeffs profile`.
* `opKernel_momentSpec`: `opKernel.MomentSpec` for the integers `quarterMoment 80 |k - 2002|`,
  the grid `2^-80` and the distance `2^-81` at the even offsets.
* `pressRow_operatorEven`: the pressure rows of `operatorEven j` are minus the rows of the
  stored pressure, for every family of modes.
* `opKernel_fieldRows_lt`, `opKernel_tab_lt`, `opKernel_profileRows_lt`: the data rows are below
  the bases of their slots, the hypothesis `hdata` of the first stages as packed rows
  (`OperatorKernel.fieldStage_zero_eq_zPack` and the lemmas next to it).

## Relations

`OperatorKernel.DataNear` (`Exact/InverseResidual/OperatorDataNear.lean`),
`OperatorKernel.MomentSpec` (`OperatorFormSound.lean`), `abs_quarterMoment_sub_le_of_even`,
`natAbs_quarterMoment_le` (`MomentRowSound.lean`); `opKernel` and its
statements (`Instance.lean`); `tableCoeffs`, `signedSlot_tableSpreadRow`
(`Exact/InverseResidual/TableRowSound.lean`), `inverseTableLayout_valid` (`BallNode.lean`),
`inverseTableWide_eq` (`ExactCert/InverseResidualTable/WideCheck.lean`); the table of
`integral_sq_fieldOperator_operatorEven_sub_inverseTable_eq`
(`Exact/InverseResidual/OperatorRowsNovember.lean`) has the coefficients `opTableCoeffs j`.
The sizes of the data rows use `tableSpreadRow_lt` (`TableRowSound.lean`) and SymLean's
`slotLookup_eq`, `slot_lt` (`CAS/Numerics/PackedSlots.lean`), and are used by
`ExactCert/OperatorRows/StageNear.lean`.

## What stays open

Nothing for these statements. The stored pressure here is that of the files; the program and
the operator field take its negative. (4.77) is proved in `EvenResidualBound.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (tDist)
open PDE.Analysis (quarterSinLaurentMoment)

/-- The fields of the record by a natural index: `operatorEven j` for `j < 18`. -/
def opField (j : ℕ) : DecayingCoefficients 300 150 :=
  if h : j < 18 then operatorEven ⟨j, h⟩ else operatorEven 0

/-- The stored pressure of the field `j`: the value of the word `(m, l)` of its file. -/
def opStoredPressure (j m l : ℕ) : ℝ :=
  ((Data.value (Data.InverseEven.field j).p m l : ℚ) : ℝ)

/-- The coefficients of the stored table of the field `j`. -/
def opTableCoeffs (j : ℕ) : Fin 3 → Fin (300 + 1) → Fin 150 → ℝ :=
  tableCoeffs inverseTableLayout inverseTableRow j

/-- The radial coefficients of the November profile are within `2^-120` of the slots of its
stored radial rows over `2^120`. -/
theorem abs_profile_radial_sub_le (m : Fin 700) (l : Fin 350) :
    |profile.radial m l - (signedSlot 224 l (Residual.profileRad m) : ℝ) / 2 ^ 120| ≤
      1 / 2 ^ 120 := by
  have h := Residual.abs_u1_sub_profileRad_le m l
  rw [Residual.cast_dataArray] at h
  exact h

/-- The swirl coefficients of the November profile are within `2^-120` of the slots of its
stored swirl rows over `2^120`. -/
theorem abs_profile_swirl_sub_le (m : Fin 700) (l : Fin 350) :
    |profile.swirl m l - (signedSlot 224 l (Residual.profileSw m) : ℝ) / 2 ^ 120| ≤
      1 / 2 ^ 120 := by
  have h := Residual.abs_u3_sub_profileSw_le m l
  rw [Residual.cast_dataArray] at h
  exact h

/-- **The data rows of the record hold the November fields, their pressure, the stored tables
and, within `2^-120`, the profile.** -/
theorem opKernel_dataNear :
    opKernel.DataNear 103 40 120 (1 / 2 ^ 120) opField opStoredPressure opTableCoeffs
      profile where
  rad_eq := fun j hj m l ↦ by
    have hj' : j < 18 := hj
    have h := (opKernel_fieldData ⟨j, hj'⟩).rad m l
    have e : ((angularScale 0 l : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [e, one_mul] at h
    rw [opField, dite_eq_left hj']
    exact h
  pol_eq := fun j hj m l ↦ by
    have hj' : j < 18 := hj
    have h := (opKernel_fieldData ⟨j, hj'⟩).pol m l
    have e : ((angularScale 2 l : ℕ) : ℝ) = 4 * evenAngularEigenvalue l := by
      change ((4 * ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) : ℕ) : ℝ) = _
      unfold evenAngularEigenvalue
      push_cast
      ring
    have hμ : (4 : ℝ) * evenAngularEigenvalue l ≠ 0 := by
      unfold evenAngularEigenvalue
      positivity
    rw [e] at h
    have key := congrArg (fun x ↦ 4 * evenAngularEigenvalue l * x) h
    beta_reduce at key
    rw [← mul_div_assoc, mul_div_mul_left _ _ hμ] at key
    rw [opField, dite_eq_left hj']
    exact key
  sw_eq := fun j hj m l ↦ by
    have hj' : j < 18 := hj
    have h := (opKernel_fieldData ⟨j, hj'⟩).sw m l
    have e : ((angularScale 4 l : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [e, one_mul] at h
    rw [opField, dite_eq_left hj']
    exact h
  pr_eq := fun j hj m hm l hl ↦ by
    have h : opStoredPressure j m l =
        (signedSlot opKernel.w (opKernel.L * j + l) (opKernel.pr m) : ℝ) / 2 ^ 103 :=
      opPress_value hj hm hl
    rw [h]
    field_simp
  tab_eq := fun j hj k m l ↦ by
    have hj' : j < 18 := hj
    have hl : (l : ℕ) < 150 := l.isLt
    have hrow : opKernel.tab k m = tableSpreadRow inverseTableLayout (inverseTableRow k m) :=
      inverseTableWide_eq k m.isLt
    have ht : 150 * j + (l : ℕ) < inverseTableLayout.slots := by
      change 150 * j + (l : ℕ) < 150 * 18
      omega
    have hs := signedSlot_tableSpreadRow inverseTableLayout_valid (inverseTableRow k m) ht
    rw [hrow]
    change (signedSlot inverseTableLayout.coefWidth (150 * j + l) (inverseTableRow k m) : ℝ) /
        2 ^ inverseTableLayout.grid =
      (signedSlot inverseTableLayout.wideWidth (150 * j + l)
        (tableSpreadRow inverseTableLayout (inverseTableRow k m)) : ℝ) / 2 ^ 40
    rw [hs]
    rfl
  prad_near := fun m l ↦ abs_profile_radial_sub_le m l
  psw_near := fun m l ↦ abs_profile_swirl_sub_le m l

/-- **The moment row of the record is a row of rounded moments**, in the sense of
`OperatorKernel.MomentSpec`: the packed row of the integers `quarterMoment 80 |k - 2002|`, each at
most `2^80` in absolute value, and at an even distance from the centre within `2^-81` of the
moment of the sine rule. -/
theorem opKernel_momentSpec :
    opKernel.MomentSpec (fun k ↦ quarterMoment 80 (tDist 2002 k)) 80 (1 / 2 ^ 81) where
  pack := opKernel_moment
  size := fun k _ ↦ by
    have h := natAbs_quarterMoment_le 80 (tDist 2002 k)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  near := fun k _ hk ↦ by
    have hd : tDist 2002 k % 2 = 0 := by
      have hk' : (k + 2002) % 2 = 0 := hk
      unfold tDist
      split_ifs <;> omega
    have h := abs_quarterMoment_sub_le_of_even 80 hd
    rw [quarterSinLaurentMoment_tDist] at h
    exact h

/-! ### The pressure of the operator field against the stored pressure -/

/-- **The pressure rows of `operatorEven j` are minus the rows of the stored pressure**, for
every family of modes: the first stages of the record are stated with the stored pressure
(`opStoredPressure`), the exact rows with the operator field, which has its negative. -/
theorem pressRow_operatorEven (j : Fin 18) (κ : ℕ → ℝ → ℝ) (l : Fin 150) (β : ℝ) :
    EvenResidual.pressRow (operatorEven j) κ l β =
      -∑ m : Fin 300, opStoredPressure j m l * κ m β := by
  unfold EvenResidual.pressRow
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have e : (signedSlot 186 (150 * (j : ℕ) + l) (opKernel.pr m) : ℝ) =
      2 ^ 103 * opStoredPressure j m l :=
    opKernel_dataNear.pr_eq j j.isLt m m.isLt l l.isLt
  rw [operatorEven_pressure j m l, e, mul_div_cancel_left₀ _ (by positivity), neg_mul]

/-! ### The data rows are below the bases of their slots -/

/-- **The rows of the fields are below `2^(186 · 2700)`**: the radial, polar, swirl and
pressure rows of the record are slots of that width of their literals. -/
theorem opKernel_fieldRows_lt (m : ℕ) :
    opKernel.rad m < 2 ^ (opKernel.w * opKernel.nF) ∧
      opKernel.pol m < 2 ^ (opKernel.w * opKernel.nF) ∧
      opKernel.sw m < 2 ^ (opKernel.w * opKernel.nF) ∧
      opKernel.pr m < 2 ^ (opKernel.w * opKernel.nF) := by
  have e : opKernel.w * opKernel.nF = 186 * 2700 := rfl
  have h : ∀ lit : ℕ, slotLookup (186 * 2700) 0 9 lit m < 2 ^ (186 * 2700) := fun lit ↦ by
    rw [slotLookup_eq]
    exact slot_lt _ _ _
  rw [e]
  exact ⟨h _, h _, h _, h _⟩

/-- **The rows of the stored tables are below `2^(144 · 2700)`**, for the three components and
the `301` rows `m < 301` of each component: they are the stored rows spread to the wide
slots. -/
theorem opKernel_tab_lt {k m : ℕ} (hk : k < 3) (hm : m < 301) :
    opKernel.tab k m < 2 ^ (opKernel.wt * opKernel.nF) := by
  have hrow : opKernel.tab k m =
      tableSpreadRow inverseTableLayout (inverseTableRow ⟨k, hk⟩ m) :=
    inverseTableWide_eq ⟨k, hk⟩ hm
  have e : opKernel.wt * opKernel.nF =
      inverseTableLayout.wideWidth * inverseTableLayout.slots := rfl
  rw [hrow, e]
  exact tableSpreadRow_lt inverseTableLayout_valid _

/-- **The rows of the profile are below `2^(224 · 350)`**: each is read through a mask of that
width. -/
theorem opKernel_profileRows_lt (m : ℕ) :
    opKernel.prad m < 2 ^ (opKernel.v * opKernel.K) ∧
      opKernel.psw m < 2 ^ (opKernel.v * opKernel.K) := by
  have e : opKernel.v * opKernel.K = 224 * 350 := rfl
  have h : ∀ x : ℕ, slot (224 * 350) 0 x < 2 ^ (224 * 350) := fun x ↦ slot_lt _ _ _
  rw [e]
  exact ⟨h _, h _⟩

end NavierStokes.Nonuniqueness.Exact.November
