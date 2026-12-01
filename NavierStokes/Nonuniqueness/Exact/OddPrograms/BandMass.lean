/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafBudgets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The band lists of a stored odd field from the natural numbers of the kernel

## Motivation

The frequency budget of a leaf of the residual table of a stored odd field of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) is a band list of rational numbers that is defined from the
masses of the data rows of the field (`termListBands`, `StageBudgets.lean`). The kernel does
not compute that list. It checks stored tables of the masses of the rows, and one stored row
of the masses of 24 series in every band, in natural numbers (`BudgetPrograms.lean`). Which
band lists do the passed checks give for the series and for the leaves of a field?

## The idea

The mass of a data row is a sum of natural numbers: the absolute values of its slots times the
sizes of the angular rows of the columns (`cast_rowMass`). A stored table that passes its check
holds at least the mass of every row, so the masses read from the tables are row masses in the
sense of `RowMasses`, for the pairs of a source and a family that the tables cover
(`rowMasses_tableMass`).

The entry `b` of the band list of a list of terms is the natural number `termListMass` of the
kernel over `8 · 2^(D+g)`: the bounds of the coefficient functions are natural numbers over
`8`, and the band sum of a term is the natural number `termMass` (`getD_termListBands`). The
bound of a coefficient function depends on the number that stands for `λ` at the code `10`
only, and no series whose masses a field stores reads that code. So for every real `λ` a
natural number above `3872 |λ|` gives a band list of the series whose entries are the masses
`seriesMass`, and the passed check of the stored row bounds them by the stored slots. The band
list of a series is then read from the stored row (`seriesCaps`), with no entry past the last
band.

A leaf of a field is one series or the sum of two (`residualLeaves_eq_sum_terms`). The first
series of the leaves `24, 25, 26` is the eigenvalue term: its coefficient function, the code
`10`, is `484 λ` times the code `14`, so the series is `484 λ` times a stored series, and its
band list is `484 Λ` times the stored one for `|λ| ≤ Λ` (`leafCaps`).

## Main results

* `cast_rowMass`, `le_slot_of_massTableCheck`, `fieldMass_one`,
  `massTableCheck_of_mem_massPairs`, `rowMasses_tableMass` (all widths, rows, column sizes and
  stored tables): the masses read from stored tables that pass their checks are row masses.
* `termListMass_nil`, `termListMass_cons`, `getD_termListBands`, `getD_termListBands_of_le`
  (all lists of terms, all natural numbers `Λ₈`): the entries of the band list of a list of
  terms, the cases of `getD_foldr_bandAdd_termBands` and `getD_foldr_bandAdd_termBands_of_le`
  for the terms of a stored odd field.
* `coefNorm8_eq_of_ne`, `termListMass_eq_of_forall_ne` (all lists without the code `10`): the
  mass of a list of terms does not depend on the number that stands for `λ`.
* `mem_massPairs_of_mem_budgetSeries`, `fst_ne_ten_of_mem_budgetSeries` (one list: the 24
  series of `budgetSeries`), `seriesMass_le_of_check` (all stored rows).
* `seriesCaps`, `getD_seriesCaps`, `getD_seriesCaps_of_le`, `getD_seriesCaps_nonneg`,
  `getD_le_getD_seriesCaps` (all band lists of natural numbers over `8 · 2^p` below the slots
  of a stored row), `hasRowBudget_bandPoly_series_of_check`,
  `hasRowBudget_bandPoly_termSeries_of_check`,
  `hasRowBudget_bandPoly_eigenvalueSeries_of_check` (all stored odd fields with 150 columns
  with `FieldRows`, `PressureRows` and `RowMasses` on the stored pairs, the 24 series, all
  rows `R` with the column norms of the family, all real `λ`, all band widths `Δ > 0`): a
  series has the band list of the stored row, and the series of the eigenvalue term `484 Λ`
  times it.
* `coefFun_ten`, `sum_eigenvalueTerm_mul_eq` (all fields, sources and transforms): the series
  of the code `10` is `484 λ` times the series of the code `14`.
* `leafCaps`, `hasRowBudget_bandPoly_residualLeaves_of_check` (fields of the scale `22`, the
  leaves `i ≤ 12` and `24 ≤ i ≤ 26`, every profile, all `|λ| ≤ Λ`): the exact leaf has the
  budget `bandPoly Δ (leafCaps nb (D + g) Λ lit i)` on 601 slots.
* `hasRowBudget_bandPoly_fieldTerm_of_check`, `hasRowBudget_bandPoly_massRow_of_check`,
  `hasRowBudget_bandPoly_fieldDerivRow_of_check` (the three sources of the velocity of such a
  field, any scale): the rows of one stored term on the angular rows of its component, the
  rows of the weighted velocity (the series `21 + c`) and the rows of the derivative in `β`
  (the series `18 + c`) have the band lists of the stored row.

## Relations

`rowMass`, `fieldMass`, `massPairs`, `massTableCheck`, `tableMass`, `termListMass`,
`coefNorm8`, `budgetSeries`, `seriesMass`, `seriesMassCheck` (`BudgetPrograms.lean`);
`bandIndex`, `termMass` (`BandIndex.lean`);
`RowMasses`, `termListBands`, `sourceValue`, `sourceCount_zero` to `sourceCount_three`
(`StageBudgets.lean`); `coefFun`, `coefNorm`, `coefNorm_eq_coefNorm8_div` (`ModeBudgets.lean`);
`hasRowBudget_bandPoly_termSeries_of_lt`, `residualLeaves_eq_sum_terms`, `secondTerms`,
`leafFam_lt_of_field`, `lt_of_mem_massPairs` (`LeafBudgets.lean`); `leafVec`, `leafFam`,
`leafFam₂` (`LeafRows.lean`); `getD_foldr_bandAdd_termBands`,
`getD_foldr_bandAdd_termBands_of_le` (`FrequencyBudgetBands.lean`: the entries of the band
list of a list of terms over any index type); `HasRowBudget.mono_bandPoly`, `hasRowBudget_zero`
(`FrequencyBudgetRows.lean`); `bandPoly`, `bandAdd`, `bandPoly_bandAdd`, `bandPoly_map_mul`
(`RowExprBudget.lean`); `HasRowBudget.add`, `mul_left`, `mono`, `congr`, `coeff_nonneg`,
`hasFrequencyBudget_const` (`FrequencyBudget.lean`); SymLean's `natSum_eq_sum`, `natAll_spec`,
`cast_slotAbs`. `rowMass` is the inner sum of SymLean's `weightedAbsSum`
(`CAS/Numerics/WeightedAbsSums.lean`), and `cast_rowMass` is the inner step of its
`weightedAbsSum_eq`; no statement here links the two. `leafBands` (`LeafBudgets.lean`) is the
band list of a leaf from the masses themselves, `leafCaps` the one read from a stored row; no
statement here compares the two lists. In the
same way `hasRowBudget_bandPoly_massRow` and `hasRowBudget_bandPoly_fieldDerivRow`
(`LeafBudgets.lean`) give the rows `massRow` and the rows of the derivative
(`ExactLeaves.lean`) the band lists of the masses themselves, and the statements here the
lists of the stored row, through `sum_term_mul_familyLaurent_eq_rowCombination`
(`LeafBudgets.lean`) and `rowCombination_congr_left`
(`Exact/InverseResidual/OperatorSeriesNear.lean`). The sizes
of the angular rows that the masses of the November fields use are in
`ExactCert/OddPrograms/ColumnSizeSound.lean`, and the checks are run in the generated modules
of that folder.

## What stays open

The checks `massTableCheck` and `seriesMassCheck` are hypotheses here. The leaves `13` to `22`
of the profile and the leaf `23` are not in this module: they are in `ProfileBudgets.lean` and
`TableBudget.lean`. The band list of a series has the
factor `8` of the natural bounds in its denominator; no statement removes it.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)

/-! ### The masses of the data rows -/

/-- **The mass of a row as a real number.** For every width `w`, number of slots `L`, row `x`
and column sizes `colw`: the natural number `rowMass w L x colw` is the sum over the slots
`l < L` of the absolute value of the signed slot `l` of `x` times `colw l`. -/
theorem cast_rowMass (w L x : ℕ) (colw : ℕ → ℕ) :
    (rowMass w L x colw : ℝ) = ∑ l : Fin L, |(signedSlot w l x : ℝ)| * (colw l : ℝ) := by
  rw [rowMass, natSum_eq_sum, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun l ↦ |(signedSlot w l x : ℝ)| * (colw l : ℝ)) L]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Nat.mul_eq, Nat.cast_mul,
    show ((slotAbs w l x : ℕ) : ℝ) = |((signedSlot w l x : ℤ) : ℝ)| by
      exact_mod_cast cast_slotAbs w l x]

/-- **What a passed check of a stored table of masses says.** If the table `tab` with slots of
width `Wm` passes `massTableCheck` against the masses `m k` of the rows `k < rows`, the mass of
every such row is at most the slot `k` of the table. For all widths, masses and tables. -/
theorem le_slot_of_massTableCheck {Wm rows : ℕ} {m : ℕ → ℕ} {tab : ℕ}
    (h : massTableCheck Wm rows m tab = true) {k : ℕ} (hk : k < rows) : m k ≤ slot Wm k tab :=
  Nat.le_of_ble_eq_true (natAll_spec h hk)

/-- **The polar source reads the radial rows**: for every field, family `f` of angular rows and
data row `k`, the mass of the row `k` of the polar source `1` is the mass of the row `k` of the
radial source `0`. So a table of the radial source serves the polar one. -/
theorem fieldMass_one (w M : ℕ) (rad sw pr : ℕ → ℕ) (colw : ℕ → ℕ → ℕ) (f k : ℕ) :
    fieldMass w M rad sw pr colw 1 f k = fieldMass w M rad sw pr colw 0 f k := rfl

/-- **The checks of the twelve stored tables of a field give the checks of every pair of
`massPairs`.** The radial tables of the families `0` to `5` serve the polar source, which reads
the same rows: if the tables `tab 0 f`, `f < 6`, pass their checks on the `2M` radial rows, the
tables of the polar source are the radial ones, the tables `tab 2 f`, `6 ≤ f ≤ 9`, pass on the
`M` swirl rows and the tables `tab 3 10`, `tab 3 12` on the `M` pressure rows, then the table
of every pair of a source and a family of `massPairs` passes its check. -/
theorem massTableCheck_of_mem_massPairs {w M Wm : ℕ} {rad sw pr : ℕ → ℕ} {colw tab : ℕ → ℕ → ℕ}
    (hR : ∀ f < 6, massTableCheck Wm (2 * M) (fieldMass w M rad sw pr colw 0 f) (tab 0 f) = true)
    (h1 : ∀ f, tab 1 f = tab 0 f)
    (hS : ∀ f, 6 ≤ f → f ≤ 9 →
      massTableCheck Wm M (fieldMass w M rad sw pr colw 2 f) (tab 2 f) = true)
    (hP : ∀ f, f = 10 ∨ f = 12 →
      massTableCheck Wm M (fieldMass w M rad sw pr colw 3 f) (tab 3 f) = true) :
    ∀ p ∈ massPairs, massTableCheck Wm (sourceCount M p.1)
      (fieldMass w M rad sw pr colw p.1 p.2) (tab p.1 p.2) = true := by
  have hcases : ∀ p ∈ massPairs, (p.1 = 0 ∧ p.2 < 6) ∨ (p.1 = 1 ∧ p.2 < 6) ∨
      (p.1 = 2 ∧ 6 ≤ p.2 ∧ p.2 ≤ 9) ∨ (p.1 = 3 ∧ (p.2 = 10 ∨ p.2 = 12)) := by
    cega
  intro p hp
  obtain ⟨c, f⟩ := p
  have h : (c = 0 ∧ f < 6) ∨ (c = 1 ∧ f < 6) ∨ (c = 2 ∧ 6 ≤ f ∧ f ≤ 9) ∨
      (c = 3 ∧ (f = 10 ∨ f = 12)) := hcases (c, f) hp
  change massTableCheck Wm (sourceCount M c) (fieldMass w M rad sw pr colw c f) (tab c f) = true
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf₁, hf₂⟩ | ⟨rfl, hf⟩
  · rw [sourceCount_zero]
    exact hR f hf
  · have e : fieldMass w M rad sw pr colw 1 f = fieldMass w M rad sw pr colw 0 f :=
      funext (fieldMass_one w M rad sw pr colw f)
    rw [sourceCount_one, h1 f, e]
    exact hR f hf
  · rw [sourceCount_two]
    exact hS f hf₁ hf₂
  · rw [sourceCount_three]
    exact hP f hf

/-- **The masses read from stored tables that pass their checks are row masses.** Let the table
`tab c f` of every pair `(c, f)` of `massPairs` pass `massTableCheck` against the masses
`fieldMass` of the data rows of the source `c` for the natural column sizes `colw f`. Then the
numbers `tableMass Wm tab c f k` read from the tables are row masses `RowMasses` on the grid
`2^-g` for the column norms `colw f l / 2^g`, on the pairs of `massPairs`. For every `g`, all
rows and all column sizes. -/
theorem rowMasses_tableMass {w M Wm : ℕ} {rad sw pr : ℕ → ℕ} {colw tab : ℕ → ℕ → ℕ} (g : ℕ)
    (h : ∀ p ∈ massPairs, massTableCheck Wm (sourceCount M p.1)
      (fieldMass w M rad sw pr colw p.1 p.2) (tab p.1 p.2) = true) :
    RowMasses w M rad sw pr (fun f l ↦ (colw f l : ℝ) / 2 ^ g) g (fun c f ↦ (c, f) ∈ massPairs)
      (tableMass Wm tab) := by
  refine ⟨fun c f hcf k hk ↦ ?_⟩
  have hcheck : massTableCheck Wm (sourceCount M c) (fieldMass w M rad sw pr colw c f)
      (tab c f) = true := h (c, f) hcf
  have hle : fieldMass w M rad sw pr colw c f k ≤ tableMass Wm tab c f k :=
    le_slot_of_massTableCheck hcheck hk
  have hsum : ∑ l : Fin 150, |(signedSlot w l (sourceData w M rad sw pr c k) : ℝ)| *
      ((colw f l : ℝ) / 2 ^ g) = (fieldMass w M rad sw pr colw c f k : ℝ) / 2 ^ g := by
    rw [fieldMass, cast_rowMass, sum_div]
    exact sum_congr rfl fun l _ ↦ (mul_div_assoc _ _ _).symm
  exact hsum.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))

/-! ### The band list of a list of terms and the natural numbers of the kernel -/

/-- The mass in a band of the empty list of terms is zero. -/
theorem termListMass_nil (Δ M Λ₈ : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (f b : ℕ) :
    termListMass Δ M Λ₈ mass [] f b = 0 := rfl

/-- The mass in the band `b` of a list of terms, term by term: `coefNorm8` of the code of the
first term `τ` times the mass `termMass` of the term, plus the mass of the other terms. For
all lists. -/
theorem termListMass_cons (Δ M Λ₈ : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (τ : ℕ × ℕ × ℕ)
    (T : List (ℕ × ℕ × ℕ)) (f b : ℕ) :
    termListMass Δ M Λ₈ mass (τ :: T) f b =
      coefNorm8 Λ₈ τ.1 * termMass Δ (sourceCount M τ.2.1) (coefDegree τ.1)
        (sourceDegree M τ.2.1 τ.2.2) (sourceWeight M τ.2.1 τ.2.2) (mass τ.2.1 f) b +
        termListMass Δ M Λ₈ mass T f b := rfl

/-- **The entry `b < nb` of the band list of a list of terms is the kernel's natural number
over `8 · 2^(D+g)`**: for the bound `Λ₈ / 3872` of `|λ|` with a natural number `Λ₈`
(`3872 = 8 · 484`), every list `T` of terms and every family `f`, the entry `b` of
`termListBands` is `termListMass Δ M Λ₈ mass T f b / (8 · 2^(D+g))`. -/
theorem getD_termListBands {Δ nb M D g : ℕ} (Λ₈ : ℕ) (mass : ℕ → ℕ → ℕ → ℕ)
    (T : List (ℕ × ℕ × ℕ)) (f : ℕ) {b : ℕ} (hb : b < nb) :
    (termListBands Δ nb M D g ((Λ₈ : ℚ) / 3872) mass T f).getD b 0 =
      (termListMass Δ M Λ₈ mass T f b : ℚ) / (8 * 2 ^ (D + g)) := by
  unfold termListBands termListMass
  exact getD_foldr_bandAdd_termBands T Δ nb (fun τ ↦ sourceCount M τ.2.1)
    (c₈ := fun τ ↦ coefNorm8 Λ₈ τ.1) (fun τ _ ↦ coefNorm_eq_coefNorm8_div Λ₈ τ.1)
    (fun τ ↦ coefDegree τ.1) (fun τ ↦ sourceDegree M τ.2.1 τ.2.2)
    (fun τ ↦ sourceWeight M τ.2.1 τ.2.2) (fun τ ↦ mass τ.2.1 f) (D + g) hb

/-- **Past the last band the band list of a list of terms is zero**: for `b ≥ nb` the entry `b`
of `termListBands`, with the default `0`, is `0`. For all lists and all bounds `Λ`. -/
theorem getD_termListBands_of_le {Δ nb M D g : ℕ} (Λ : ℚ) (mass : ℕ → ℕ → ℕ → ℕ)
    (T : List (ℕ × ℕ × ℕ)) (f : ℕ) {b : ℕ} (hb : nb ≤ b) :
    (termListBands Δ nb M D g Λ mass T f).getD b 0 = 0 := by
  unfold termListBands
  exact getD_foldr_bandAdd_termBands_of_le T Δ nb (fun τ ↦ sourceCount M τ.2.1)
    (fun τ ↦ coefNorm Λ τ.1) (fun τ ↦ coefDegree τ.1) (fun τ ↦ sourceDegree M τ.2.1 τ.2.2)
    (fun τ ↦ sourceWeight M τ.2.1 τ.2.2) (fun τ ↦ mass τ.2.1 f) (D + g) hb

/-- The natural bound `coefNorm8 Λ₈ a` of a coefficient function depends on the number `Λ₈`
that stands for `λ` at the code `a = 10` only. -/
theorem coefNorm8_eq_of_ne {a : ℕ} (ha : a ≠ 10) (Λ₈ Λ₈' : ℕ) :
    coefNorm8 Λ₈ a = coefNorm8 Λ₈' a := by
  rcases Nat.lt_or_ge a 15 with h | h
  · interval_cases a <;> first | rfl | exact absurd rfl ha
  · have e : ∀ Λ : ℕ, coefNorm8 Λ a = 0 := fun Λ ↦ by
      rw [coefNorm8]
      exact List.getD_eq_default _ _ h
    rw [e, e]

/-- **The mass of a list of terms without the code `10` does not depend on the number that
stands for `λ`**: for a list `T` none of whose terms has the coefficient function `10`, the
masses `termListMass` at two natural numbers `Λ₈`, `Λ₈'` agree, in every band. -/
theorem termListMass_eq_of_forall_ne {T : List (ℕ × ℕ × ℕ)} (hT : ∀ τ ∈ T, τ.1 ≠ 10)
    (Δ M Λ₈ Λ₈' : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (f b : ℕ) :
    termListMass Δ M Λ₈ mass T f b = termListMass Δ M Λ₈' mass T f b := by
  induction T with
  | nil => rw [termListMass_nil, termListMass_nil]
  | cons τ T ih =>
    rw [termListMass_cons, termListMass_cons,
      coefNorm8_eq_of_ne (hT τ List.mem_cons_self) Λ₈ Λ₈',
      ih fun σ hσ ↦ hT σ (List.mem_cons_of_mem τ hσ)]

/-! ### The eigenvalue term: the code `10` against the code `14` -/

/-- The coefficient function of the eigenvalue term, the code `10`, is `484 lam` times the
code `14`, the function `sin β`. For every scale, `lam` and `β`. -/
theorem coefFun_ten (σ lam β : ℝ) : coefFun σ lam 10 β = 484 * lam * coefFun σ lam 14 β := rfl

/-- **The series of the eigenvalue term is `484 lam` times the series of the code `14`.** For
every stored odd field, every `lam`, `β`, source `c`, transform `t`, all rows `R` and every
slot `q`: the series over the columns of the one term `(10, c, t)` on the rows `R` is
`484 lam` times the series of the one term `(14, c, t)`. -/
theorem sum_eigenvalueTerm_mul_eq {M L : ℕ} (B : Eigenpair.CandidateCoefficients M L)
    (lam β : ℝ) (c t : ℕ) (R : Fin L → ℕ → ℝ) (q : ℕ) :
    ∑ l, (([(10, c, t)] : List (ℕ × ℕ × ℕ)).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q =
      484 * lam * ∑ l, (([(14, c, t)] : List (ℕ × ℕ × ℕ)).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, coefFun_ten]
  ring

/-! ### The series whose masses a field stores -/

/-- **The pairs that the 24 series read are stored pairs**: for `s < 24`, every term of the
series `s` of `budgetSeries` has its source, with the family of the series, in `massPairs`. -/
theorem mem_massPairs_of_mem_budgetSeries {s : ℕ} (hs : s < 24) {τ : ℕ × ℕ × ℕ}
    (hτ : τ ∈ (List.getD budgetSeries s ([], 0)).1) :
    (τ.2.1, (List.getD budgetSeries s ([], 0)).2) ∈ massPairs :=
  (by cega : ∀ s < 24, ∀ τ ∈ (List.getD budgetSeries s ([], 0)).1,
    (τ.2.1, (List.getD budgetSeries s ([], 0)).2) ∈ massPairs) s hs τ hτ

/-- **No series of `budgetSeries` reads the coefficient function of the eigenvalue term**: for
`s < 24`, no term of the series `s` has the code `10`. -/
theorem fst_ne_ten_of_mem_budgetSeries {s : ℕ} (hs : s < 24) {τ : ℕ × ℕ × ℕ}
    (hτ : τ ∈ (List.getD budgetSeries s ([], 0)).1) : τ.1 ≠ 10 :=
  (by cega : ∀ s < 24, ∀ τ ∈ (List.getD budgetSeries s ([], 0)).1, τ.1 ≠ 10) s hs τ hτ

/-- **What a passed check of a stored row of the masses of the series says.** If the row `lit`
passes `seriesMassCheck`, then for every series `s < 24` and band `b < nb` the mass
`seriesMass Δ M mass s b` is at most the slot `nb s + b` of `lit`. For all masses and rows. -/
theorem seriesMass_le_of_check {Δ nb M : ℕ} {mass : ℕ → ℕ → ℕ → ℕ} {lit : ℕ}
    (h : seriesMassCheck Δ nb M mass lit = true) {s b : ℕ} (hs : s < 24) (hb : b < nb) :
    seriesMass Δ M mass s b ≤ slot 320 (nb * s + b) lit :=
  Nat.le_of_ble_eq_true (natAll_spec (natAll_spec h hs) hb)

/-- The band list of the series `s` from a stored row `lit` of masses, on the grid `8 · 2^p`:
the entry `b < nb` is the slot `nb s + b` of width `320` of `lit` over `8 · 2^p`. -/
def seriesCaps (nb p lit s : ℕ) : List ℚ :=
  (List.range nb).map fun b ↦ ((slot 320 (nb * s + b) lit : ℕ) : ℚ) / (8 * 2 ^ p)

/-- For `b < nb` the entry `b` of `seriesCaps` is the slot `nb s + b` of the stored row over
`8 · 2^p`. For all arguments. -/
theorem getD_seriesCaps (nb p lit s : ℕ) {b : ℕ} (hb : b < nb) :
    (seriesCaps nb p lit s).getD b 0 = ((slot 320 (nb * s + b) lit : ℕ) : ℚ) / (8 * 2 ^ p) := by
  unfold seriesCaps
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb, Option.map_some,
    Option.getD_some]

/-- Past its `nb` entries the list `seriesCaps` reads `0`: for `b ≥ nb` the entry `b` with the
default `0` is `0`. For all arguments. -/
theorem getD_seriesCaps_of_le (nb p lit s : ℕ) {b : ℕ} (hb : nb ≤ b) :
    (seriesCaps nb p lit s).getD b 0 = 0 := by
  refine List.getD_eq_default _ _ ?_
  rw [seriesCaps, List.length_map, List.length_range]
  exact hb

/-- The entries of `seriesCaps` are not negative, at every index. -/
theorem getD_seriesCaps_nonneg (nb p lit s b : ℕ) : 0 ≤ (seriesCaps nb p lit s).getD b 0 := by
  rcases Nat.lt_or_ge b nb with hb | hb
  · rw [getD_seriesCaps nb p lit s hb]
    positivity
  · exact (getD_seriesCaps_of_le nb p lit s hb).ge

/-- **A band list of natural numbers below the stored slots is below `seriesCaps`.** Let the
entry `b < nb` of a band list `L` be a natural number `m b` over `8 · 2^p`, let `L` read `0`
from `nb` on, and let `m b` be at most the slot `nb s + b` of the stored row `lit` for
`b < nb`. Then every entry of `L` is at most the entry of `seriesCaps nb p lit s` at the same
index. For all lists, numbers and stored rows. -/
theorem getD_le_getD_seriesCaps {L : List ℚ} {nb p lit s : ℕ} {m : ℕ → ℕ}
    (hL : ∀ b < nb, L.getD b 0 = (m b : ℚ) / (8 * 2 ^ p))
    (hL₀ : ∀ b, nb ≤ b → L.getD b 0 = 0)
    (hm : ∀ b < nb, m b ≤ slot 320 (nb * s + b) lit) (b : ℕ) :
    L.getD b 0 ≤ (seriesCaps nb p lit s).getD b 0 := by
  rcases Nat.lt_or_ge b nb with hb | hb
  · rw [hL b hb, getD_seriesCaps nb p lit s hb]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm b hb)) (by positivity)
  · rw [hL₀ b hb]
    exact getD_seriesCaps_nonneg nb p lit s b

variable {M N K : ℕ} {B : Eigenpair.CandidateCoefficients M 150} {D w d dp : ℕ}
  {rad sw pr : ℕ → ℕ}

/-- **A series of `budgetSeries` of a field with row masses whose series pass their check, in
bands.** Let a stored odd field with 150 columns have its radial, swirl and pressure rows on
one grid `2^-D` (`FieldRows`, `PressureRows`) and masses `RowMasses` on the grid `2^-g` for a
property `P` that holds on the stored pairs `massPairs`. Let the stored row `lit` pass
`seriesMassCheck` for the band width `Δ > 0` and `nb` bands, with the band of the exponent
`2M + 6` below `nb`. Then for every series `s < 24`, with its list of terms and its family
`f`, all rows `R l`, `l < 150`, of `n` slots whose absolute values add up to at most the
column norms `ρ f l`, and every real `lam`: the row of the series over the columns of the terms
on the rows `R`, as functions of `β`, has the budget `bandPoly Δ (seriesCaps nb (D + g) lit s)`.
No bound of `lam` is needed: no series reads the coefficient function of the eigenvalue
term. -/
theorem hasRowBudget_bandPoly_series_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f) {lit Δ nb : ℕ} (hΔ : 0 < Δ)
    (hnb : bandIndex Δ (2 * M + 6) < nb) (hcheck : seriesMassCheck Δ nb M mass lit = true)
    {s : ℕ} (hs : s < 24) {n : ℕ} {R : Fin 150 → ℕ → ℝ}
    (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ (List.getD budgetSeries s ([], 0)).2 l)
    (lam : ℝ) :
    HasRowBudget n
      (fun β q ↦ ∑ l, ((List.getD budgetSeries s ([], 0)).1.map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ (seriesCaps nb (D + g) lit s)) := by
  -- a natural number that stands for `λ`
  obtain ⟨Λ₈, hΛ₈⟩ := exists_nat_ge (3872 * |lam|)
  have hΛ : |lam| ≤ (((Λ₈ : ℚ) / 3872 : ℚ) : ℝ) := by
    push_cast
    linarith
  -- the band list of the terms, from the masses of the rows
  have h := hasRowBudget_bandPoly_termSeries_of_lt hB hP hm hR hΛ hΔ hnb
    (List.getD budgetSeries s ([], 0)).1 fun τ hτ ↦
      ⟨(lt_of_mem_massPairs (mem_massPairs_of_mem_budgetSeries hs hτ)).1,
        hpairs _ _ (mem_massPairs_of_mem_budgetSeries hs hτ)⟩
  -- its entries are at most the stored slots
  exact h.mono_bandPoly (getD_le_getD_seriesCaps
    (m := fun b ↦ termListMass Δ M Λ₈ mass (List.getD budgetSeries s ([], 0)).1
      (List.getD budgetSeries s ([], 0)).2 b)
    (fun b hb ↦ getD_termListBands Λ₈ mass _ _ hb)
    (fun b hb ↦ getD_termListBands_of_le _ mass _ _ hb)
    fun b hb ↦ le_of_eq_of_le
      (termListMass_eq_of_forall_ne (fun τ hτ ↦ fst_ne_ten_of_mem_budgetSeries hs hτ) Δ M Λ₈ 0
        mass _ b)
      (seriesMass_le_of_check hcheck hs hb))

/-- **A list of terms on a family that is a series of `budgetSeries`, in bands.** Under the
hypotheses of `hasRowBudget_bandPoly_series_of_check` on the field, the masses and the stored
row: if the pair of a list `T` of terms and a family `f` is the series `s < 24` of
`budgetSeries`, then for all rows `R` of `n` slots with the column norms `ρ f l` and every real
`lam` the row of the series of `T` on `R` has the budget
`bandPoly Δ (seriesCaps nb (D + g) lit s)`. -/
theorem hasRowBudget_bandPoly_termSeries_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f) {lit Δ nb : ℕ} (hΔ : 0 < Δ)
    (hnb : bandIndex Δ (2 * M + 6) < nb) (hcheck : seriesMassCheck Δ nb M mass lit = true)
    {s : ℕ} (hs : s < 24) {T : List (ℕ × ℕ × ℕ)} {f : ℕ}
    (hsf : List.getD budgetSeries s ([], 0) = (T, f)) {n : ℕ} {R : Fin 150 → ℕ → ℝ}
    (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l) (lam : ℝ) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (T.map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ (seriesCaps nb (D + g) lit s)) := by
  have hT : (List.getD budgetSeries s ([], 0)).1 = T := congrArg Prod.fst hsf
  have hf : (List.getD budgetSeries s ([], 0)).2 = f := congrArg Prod.snd hsf
  subst hT hf
  exact hasRowBudget_bandPoly_series_of_check hB hP hm hpairs hΔ hnb hcheck hs hR lam

/-- **The series of the eigenvalue term of a field, in bands.** Under the hypotheses of
`hasRowBudget_bandPoly_series_of_check` on the field, the masses and the stored row: if the
series `s < 24` of `budgetSeries` is the one term `(14, c, t)` on the family `f`, then for all
rows `R` of `n` slots with the column norms `ρ f l` and every `lam` with `|lam| ≤ Λ` the row of
the series of the term `(10, c, t)` on `R`, which is `484 lam` times the series `s`, has the
budget of the band list `seriesCaps nb (D + g) lit s` with every entry multiplied by
`484 Λ`. -/
theorem hasRowBudget_bandPoly_eigenvalueSeries_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f) {lit Δ nb : ℕ} (hΔ : 0 < Δ)
    (hnb : bandIndex Δ (2 * M + 6) < nb) (hcheck : seriesMassCheck Δ nb M mass lit = true)
    {s c t f : ℕ} (hs : s < 24)
    (hsf : List.getD budgetSeries s ([], 0) = ([(14, c, t)], f)) {n : ℕ}
    {R : Fin 150 → ℕ → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l) {lam : ℝ} {Λ : ℚ}
    (hΛ : |lam| ≤ Λ) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (([(10, c, t)] : List (ℕ × ℕ × ℕ)).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ ((seriesCaps nb (D + g) lit s).map fun x ↦ 484 * Λ * x)) := by
  have h := hasRowBudget_bandPoly_termSeries_of_check hB hP hm hpairs hΔ hnb hcheck hs hsf hR lam
  have h484 : |484 * lam| ≤ ((484 * Λ : ℚ) : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 484)]
    push_cast
    linarith
  refine ((h.mul_left (hasFrequencyBudget_const (484 * lam))).mono fun k ↦ ?_).congr
    fun q _ β ↦ sum_eigenvalueTerm_mul_eq B lam β c t R q
  rw [bandPoly_map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  exact mul_le_mul_of_nonneg_right h484 (h.coeff_nonneg k)

/-! ### The leaves -/

/-- The band list of the leaf `i` of a field (`i ≤ 12` or `24 ≤ i ≤ 26`) from a stored row
`lit` of the masses of the 24 series, for `|lam| ≤ Λ`: the sum of the lists of the two series
of the leaves `0, 1, 2`, the list of the one series of the leaves `3` to `12`, and for the
leaves `24, 25, 26` the list of the series of the weighted velocity times `484 Λ`, plus the
list of the pressure series for `24, 25`. Empty for the other indices. -/
def leafCaps (nb p : ℕ) (Λ : ℚ) (lit : ℕ) : ℕ → List ℚ
  | 0 => bandAdd (seriesCaps nb p lit 0) (seriesCaps nb p lit 1)
  | 1 => bandAdd (seriesCaps nb p lit 2) (seriesCaps nb p lit 3)
  | 2 => bandAdd (seriesCaps nb p lit 4) (seriesCaps nb p lit 5)
  | 3 => seriesCaps nb p lit 6
  | 4 => seriesCaps nb p lit 7
  | 5 => seriesCaps nb p lit 8
  | 6 => seriesCaps nb p lit 9
  | 7 => seriesCaps nb p lit 10
  | 8 => seriesCaps nb p lit 11
  | 9 => seriesCaps nb p lit 12
  | 10 => seriesCaps nb p lit 13
  | 11 => seriesCaps nb p lit 14
  | 12 => seriesCaps nb p lit 15
  | 24 => bandAdd ((seriesCaps nb p lit 21).map fun x ↦ 484 * Λ * x) (seriesCaps nb p lit 16)
  | 25 => bandAdd ((seriesCaps nb p lit 22).map fun x ↦ 484 * Λ * x) (seriesCaps nb p lit 17)
  | 26 => (seriesCaps nb p lit 23).map fun x ↦ 484 * Λ * x
  | _ => []

/-- **The leaves of a field with row masses whose series pass their check, in bands.** Let a
stored odd field of the scale `22` with 150 columns have its radial, swirl and pressure rows on
one grid `2^-D` and masses `RowMasses` on the grid `2^-g` for a property `P` that holds on the
stored pairs `massPairs`. Let `ρ f l` bound the sum of the absolute values of the exact row
`familyLaurent 150 f l` on its 601 slots, for the 13 families, let the stored row `lit` pass
`seriesMassCheck` for the band width `Δ > 0` and `nb` bands, with the band of the exponent
`2M + 6` below `nb`, and let `|lam| ≤ Λ`. Then for every profile `A` and every leaf `i ≤ 12` or
`24 ≤ i ≤ 26` the row of the exact leaf `residualLeaves B A lam β i`, as functions of `β`, has
the budget `bandPoly Δ (leafCaps nb (D + g) Λ lit i)` on 601 slots. -/
theorem hasRowBudget_bandPoly_residualLeaves_of_check (hscale : B.scale = 22)
    (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ}
    {g : ℕ} {P : ℕ → ℕ → Prop} {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true)
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) {i : ℕ}
    (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    HasRowBudget 601 (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (leafCaps nb (D + g) Λ lit i)) := by
  -- a series of `budgetSeries` on the exact rows of its family
  have hser : ∀ (s : ℕ) {T : List (ℕ × ℕ × ℕ)} {f : ℕ}, s < 24 →
      List.getD budgetSeries s ([], 0) = (T, f) → f < 13 →
      HasRowBudget 601
        (fun β q ↦ ∑ l, (T.map fun τ ↦
          coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * familyLaurent 150 f l q)
        (bandPoly Δ (seriesCaps nb (D + g) lit s)) := by
    intro s T f hs hsf hf
    exact hasRowBudget_bandPoly_termSeries_of_check hB hP hm hpairs hΔ hnb hcheck hs hsf
      (hρ f hf) lam
  -- the series of the eigenvalue term on the exact rows of its family
  have heig : ∀ (s c : ℕ) {f : ℕ}, s < 24 →
      List.getD budgetSeries s ([], 0) = ([(14, c, 4)], f) → f < 13 →
      HasRowBudget 601
        (fun β q ↦ ∑ l, (([(10, c, 4)] : List (ℕ × ℕ × ℕ)).map fun τ ↦
          coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * familyLaurent 150 f l q)
        (bandPoly Δ ((seriesCaps nb (D + g) lit s).map fun x ↦ 484 * Λ * x)) := by
    intro s c f hs hsf hf
    exact hasRowBudget_bandPoly_eigenvalueSeries_of_check hB hP hm hpairs hΔ hnb hcheck hs hsf
      (hρ f hf) hΛ
  -- the leaf is the sum of its two series: the budgets add
  have key : ∀ {S₁ S₂ : Polynomial ℝ},
      HasRowBudget 601 (fun β q ↦ ∑ l, ((vecTerms (leafVec i)).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
          familyLaurent 150 (leafFam i) l q) S₁ →
      HasRowBudget 601 (fun β q ↦ ∑ l, ((secondTerms i).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
          familyLaurent 150 (leafFam₂ i) l q) S₂ →
      bandPoly Δ (leafCaps nb (D + g) Λ lit i) = S₁ + S₂ →
      HasRowBudget 601 (fun β ↦ residualLeaves B A lam β i)
        (bandPoly Δ (leafCaps nb (D + g) Λ lit i)) := by
    intro S₁ S₂ h₁ h₂ e
    rw [e]
    exact (h₁.add h₂).congr fun q _ β ↦ residualLeaves_eq_sum_terms hscale A lam β hi q
  -- a leaf without a second series
  have hnil : secondTerms i = [] →
      HasRowBudget 601 (fun β q ↦ ∑ l, ((secondTerms i).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
          familyLaurent 150 (leafFam₂ i) l q) 0 := fun h ↦
    (hasRowBudget_zero 601).congr fun q _ β ↦ by
      simp only [h, List.map_nil, List.sum_nil, zero_mul, sum_const_zero]
  obtain ⟨hf₁, hf₂⟩ := leafFam_lt_of_field hi
  have hcases : i ≤ 2 ∨ 3 ≤ i ∧ i ≤ 12 ∨ (i = 24 ∨ i = 25) ∨ i = 26 := by omega
  rcases hcases with h | ⟨h3, h12⟩ | h | h
  · -- the leaves `0, 1, 2`: the series `2 i` and `2 i + 1`
    have e₁ : List.getD budgetSeries (2 * i) ([], 0) = (vecTerms (leafVec i), leafFam i) := by
      interval_cases i <;> rfl
    have e₂ : List.getD budgetSeries (2 * i + 1) ([], 0) = (secondTerms i, leafFam₂ i) := by
      interval_cases i <;> rfl
    have e₃ : leafCaps nb (D + g) Λ lit i = bandAdd (seriesCaps nb (D + g) lit (2 * i))
        (seriesCaps nb (D + g) lit (2 * i + 1)) := by
      interval_cases i <;> rfl
    exact key (hser (2 * i) (by omega) e₁ hf₁) (hser (2 * i + 1) (by omega) e₂ hf₂)
      (by rw [e₃, bandPoly_bandAdd])
  · -- the leaves `3` to `12`: the series `i + 3`
    have e₁ : List.getD budgetSeries (i + 3) ([], 0) = (vecTerms (leafVec i), leafFam i) := by
      interval_cases i <;> rfl
    have e₂ : secondTerms i = [] := by interval_cases i <;> rfl
    have e₃ : leafCaps nb (D + g) Λ lit i = seriesCaps nb (D + g) lit (i + 3) := by
      interval_cases i <;> rfl
    exact key (hser (i + 3) (by omega) e₁ hf₁) (hnil e₂) (by rw [e₃, add_zero])
  · -- the leaves `24, 25`: `484 lam` times the series `21, 22`, and the pressure series
    rcases h with rfl | rfl
    · exact key (heig 21 0 (by norm_num) rfl hf₁) (hser 16 (by norm_num) rfl hf₂)
        (bandPoly_bandAdd Δ _ _)
    · exact key (heig 22 1 (by norm_num) rfl hf₁) (hser 17 (by norm_num) rfl hf₂)
        (bandPoly_bandAdd Δ _ _)
  · -- the leaf `26`: `484 lam` times the series `23`
    subst h
    exact key (heig 23 2 (by norm_num) rfl hf₁) (hnil rfl) (add_zero _).symm

/-! ### The rows of one stored term of a source of the velocity -/

open NavierStokes.Nonuniqueness.FiniteRank (rowCombination)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (rowCombination_congr_left)

/-- **One term of a source of the velocity that is a stored series, on the rows of its
component, in bands.** Under the hypotheses of `hasRowBudget_bandPoly_residualLeaves_of_check`
on the field, the masses, the column norms and the stored row (any scale of the field): if the
series `s < 24` of `budgetSeries` is the one term `(a, c, t)` of a source `c < 3` on the family
`0`, `3` or `6` of its component, then for every real `lam` the row of the combination of
`coefFun 22 lam a β` times the first-stage values `stageValue B c (stageKind t)` with the
angular rows of the component `c`, as functions of `β`, has the budget
`bandPoly Δ (seriesCaps nb (D + g) lit s)` on 601 slots. -/
theorem hasRowBudget_bandPoly_fieldTerm_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true) {s a c t : ℕ} (hs : s < 24) (hc : c < 3)
    (hsf : List.getD budgetSeries s ([], 0) = ([(a, c, t)], List.getD [0, 3, 6] c 0))
    (lam : ℝ) :
    HasRowBudget 601
      (fun β ↦ rowCombination
        (fun l ↦ coefFun 22 lam a β * stageValue B c (stageKind t) l β) (fieldLaurent 150 c))
      (bandPoly Δ (seriesCaps nb (D + g) lit s)) := by
  have hf : List.getD [0, 3, 6] c 0 < 13 := by interval_cases c <;> decide
  exact (hasRowBudget_bandPoly_termSeries_of_check hB hP hm hpairs hΔ hnb hcheck hs hsf
    (hρ _ hf) lam).congr fun q _ β ↦
      (sum_term_mul_familyLaurent_eq_rowCombination hc a t lam β q).symm

/-- **The rows of the weighted velocity of a source from the stored row of masses, in bands.**
Under the hypotheses of `hasRowBudget_bandPoly_fieldTerm_of_check` on the field, the masses,
the column norms and the stored row: for a source `c < 3` the row `massRow B c β` of `sin β`
times the quotient by `cos β` of the source, as functions of `β`, has the budget
`bandPoly Δ (seriesCaps nb (D + g) lit (21 + c))`, the band list of the series `21 + c` of the
stored row. No bound of the number `λ` enters: the row does not read it. -/
theorem hasRowBudget_bandPoly_massRow_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true) {c : ℕ} (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ massRow B c β)
      (bandPoly Δ (seriesCaps nb (D + g) lit (21 + c))) := by
  have hsf : List.getD budgetSeries (21 + c) ([], 0) =
      ([(14, c, 4)], List.getD [0, 3, 6] c 0) := by
    interval_cases c <;> rfl
  exact (hasRowBudget_bandPoly_fieldTerm_of_check hB hP hm hpairs hρ hΔ hnb hcheck (by omega) hc
    hsf 0).congr fun _ _ _ ↦ rfl

/-- **The rows of the derivative in `β` of a source of the velocity from the stored row of
masses, in bands.** Under the hypotheses of `hasRowBudget_bandPoly_fieldTerm_of_check` on the
field, the masses, the column norms and the stored row: for a source `c < 3` the row of the
combination of the first-stage values of the derivative in `β` with the angular rows of the
component `c`, as functions of `β`, has the budget
`bandPoly Δ (seriesCaps nb (D + g) lit (18 + c))`, the band list of the series `18 + c` of the
stored row. -/
theorem hasRowBudget_bandPoly_fieldDerivRow_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true) {c : ℕ} (hc : c < 3) :
    HasRowBudget 601
      (fun β ↦ rowCombination (stageValue B c .deriv · β) (fieldLaurent 150 c))
      (bandPoly Δ (seriesCaps nb (D + g) lit (18 + c))) := by
  have hsf : List.getD budgetSeries (18 + c) ([], 0) =
      ([(0, c, 1)], List.getD [0, 3, 6] c 0) := by
    interval_cases c <;> rfl
  have h : HasRowBudget 601
      (fun β ↦ rowCombination (stageValue B c (stageKind 1) · β) (fieldLaurent 150 c))
      (bandPoly Δ (seriesCaps nb (D + g) lit (18 + c))) :=
    (hasRowBudget_bandPoly_fieldTerm_of_check hB hP hm hpairs hρ hΔ hnb hcheck (by omega) hc
      hsf 0).congr fun q _ _ ↦
        congrFun (rowCombination_congr_left (fun _ ↦ (one_mul _).symm) _) q
  exact h.congr fun _ _ _ ↦ rfl

end NavierStokes.Nonuniqueness.Exact.OddPrograms
