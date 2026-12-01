/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodePrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.NodeSound

/-!
# The slots of a node of the kernel for a list of fields with tables on the window `399`

## Motivation

The kernel evaluates `wideNodeOut isSin D q μ row0 row1 fs ac gc wc` to one natural number per
node. What does each slot of that number hold, in terms of the coefficients of the entry rows of
`Q`, of the mode fields of the sector and of the tables, when the fields are a list `fs` and
every table row has `799` slots?

## The idea

The program works on packed rows, and a product of packed rows is the packed row of the
convolution of their coefficients as long as no slot overflows. The guards of the program are
the bounds that exclude an overflow. So when the flag slot of the output is `1`, every stage is
the packed row of an explicit list of integers. This is the argument of `Forcing/NodeSound.lean`
for `Forcing.forcingNodeOut`. Two things change.

The table row is subtracted at the slots where it stands. So the row `w` of a field has in slot
`x` the coefficient of the part of `∑_I P_iI ψ_I` minus `⌊√(2π) 2 ^ 60⌋` times the table
coefficient in the same slot, rounded by `52` bits (`wideCoeff`). The kernel of the forcing rows
reads the table coefficient `x - 99` there. Its coefficients are therefore `wideCoeff` at a table
that vanishes off the slots `99` to `699` (`rowCoeff_eq_wideCoeff`).

The field `k` of the output is the entry `k` of the list: its frame components are those of the
mode field `fs[k].1` of the sector, and its table is `fs[k].2`. A mode field may stand at several
places of the list.

From the rows `w` on, the stages are level 8's and take any rows: the moment-weighted rows, the
difference rows, the pairing rows, their product and the packing of the pairs of a list. The two
slots of a pair of a packed list of pairing rows are read here once, for any list and any word
above the pairs (`signedSlot_tablePairsPacked`).

## Main results

* `wideCoeff`, `wideRow_eq` (scope: all type assignments `isSin`, all packed entry rows, field
  rows and table rows whose coefficients are bounded by `2 ^ 55`, `2 ^ 57`, `2 ^ 60`): the row
  `wideRow isSin q psi t i τ` is the packed row of `799` slots of the coefficients `wideCoeff`.
* `rowCoeff_eq_wideCoeff` (scope: all): `Forcing.rowCoeff isSin Qc pc tc` is
  `wideCoeff isSin Qc pc (tableShift tc)`.
* `wideGuardsOk_of_flag`, `wideGuardsOk_parts` (scope: all lists of fields, all sector data, all
  caps): when the flag slot is `1` every guard passes, and the guards one by one.
* `signedSlot_tablePairsPacked` (scope: all lists of pairing rows, all words above the pairs,
  all coefficient rows with the bounds of the guards): the slots `2 pairIdx n a b` and
  `2 pairIdx n a b + 1` of the packed pairs hold `tablePairRat` and `tablePairPi` of the rows of
  the entries `a ≤ b` of the list.
* `sum_abs_entry_le_of_entryL1Ok` (scope: all inputs with `NodeInputs`): the cap of the guard
  `entryL1Ok` bounds the sum of absolute values of every entry row.
* `wideField_node` (scope: all sector data with `NodeInputs`, all mode fields below the stride
  of the sector, all tables of `799` slots): the rows of one field and their bounds, once its
  guards pass.
* `wideNodeOut_pair` (scope: all `isSin`, all sector data with `NodeInputs`, all lists of fields
  of the sector, all tables of `799` slots, all caps): when the flag is `1`, the two slots of
  the pair `a ≤ b` of the list hold `tablePairRat` and `tablePairPi` of the rows
  `wideCoeff isSin Qc (psiModel … fs[a].1) (tcOf a)` and
  `wideCoeff isSin Qc (psiModel … fs[b].1) (tcOf b)`.
* `wideNodeOut_bounds` (same scope): when the flag is `1`, the bounds of the guards hold for the
  coefficients of every field of the list.

## Relations

The programs are in `OddBall/NodePrograms.lean`. Uses, as they are, `forcingPart_eq` and
`abs_forcingCoeff_le` (`Exact/Forcing/NodeSound.lean`), level 8's `NodeInputs`, `psiModel`,
`fieldRow_node_eq`, `abs_Qc_le`, `abs_psiModel_pre_le`, `pairList_getD_pairIdx`, `pairIdx_lt`,
`slot_below_flag`, `signedSlot_toNat` (`Ball/QGram/NodeSound.lean`), `uRow_eq`
(`KernelStages.lean`) and every statement of `Ball/QGram/TableNodeSound.lean` about arbitrary
rows: `tgRow_eq`, `tuRow_eq`, `tvRow_eq`, `abs_tuCoeff_le`, `abs_tvCoeff_le`, `tablePairEnc_eq`,
`abs_tablePair_le`, `sum_abs_tuCoeff`, `tablePairsPacked_eq`, `tablePairsPacked_lt`,
`tablePairsPacked_snd`, `slot_flag_only`, `tri_psiRows`. Stated again for a table of `799` slots
and a list of fields: `Forcing.abs_rowPre_le`, `forcingRow_eq`, `forcingNodeOut_eq_parts`,
`length_pairRowList`, `pairRowList_getD`, `guardsOk_of_flag`, `guardsOk_parts`, `field_node`,
`nodeOut_pair`, `nodeOut_bounds`. The steps of `signedSlot_tablePairsPacked` and of
`sum_abs_entry_le_of_entryL1Ok` stand inside the proofs of `Forcing.nodeOut_pair`,
`Forcing.nodeOut_bounds` and of level 8's `tableNodeOut_pair`, `tableNodeOut_bounds`,
`gramNodeOut_l1`, which do not state them. `OddBall/NodeSound.lean` compares the slots with the
integral of the exact fields.

## What stays open

`Forcing.forcingNodeOut` is not shown to be a case of `wideNodeOut`: the two programs are linked
through their coefficients only (`rowCoeff_eq_wideCoeff`). `signedSlot_tablePairsPacked` and
`sum_abs_entry_le_of_entryL1Ok` are about level 8's kernel and belong next to
`tablePairsPacked_eq` and `abs_Qc_le`; the three files that repeat their steps are not edited
here.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {isSin : Fin 6 → Bool}

/-! ### The rows `w` -/

/-- The coefficients of the row `w_{iτ}` of a field against a table on the window `399` (`799`
slots, grid `2 ^ (-56)`): the coefficient `forcingCoeff` of the part of type `τ` of component `i`
of `∑_I P_iI ψ_I` minus `⌊√(2π) 2 ^ 60⌋` times the table coefficient in the same slot, rounded
by `52` bits, and `0` past slot `798`. -/
def wideCoeff (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  if x < 799 then
    zShift 52 (forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tc i τ x)
  else 0

/-- The coefficients `Forcing.rowCoeff` of the rows of the kernel of the forcing rows are
`wideCoeff` at the table moved up by `99` slots: a table of `601` slots is a table of `799`
slots that vanishes off the slots `99` to `699`. -/
theorem rowCoeff_eq_wideCoeff (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) :
    rowCoeff isSin Qc pc tc = wideCoeff isSin Qc pc (tableShift tc) := rfl

/-- The row `w` of a field against a table on the window `399` vanishes from slot `799` on, for
all coefficients. At slot `799` this is the boundary term of the difference rows against the
sine moments. -/
theorem wideCoeff_eq_zero_of_le (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) {x : ℕ} (hx : 799 ≤ x) :
    wideCoeff isSin Qc pc tc i τ x = 0 := by
  rw [wideCoeff, ite_eq_right (by omega)]

/-- An entry of a row `w` before rounding is at most `2 ^ 124`: for entry coefficients bounded
by `2 ^ 55`, field coefficients bounded by `2 ^ 57` and any integer `c` with `|c| ≤ 2 ^ 60`,
the coefficient of the part of `∑_I P_iI ψ_I` minus `⌊√(2π) 2 ^ 60⌋ c` is bounded by `2 ^ 124`.
`Forcing.abs_rowPre_le` is the case of the coefficient `c = tableShift tc i τ x` of a table of
`601` slots. -/
theorem abs_forcingCoeff_sub_mul_le {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) {c : ℤ}
    (hc : |c| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) (x : ℕ) :
    |forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * c| ≤ 2 ^ 124 := by
  have h1 := abs_forcingCoeff_le (isSin := isSin) hQ hpc i τ x
  have h2 : |sqrtTwoPiFixed * c| ≤ 2 ^ 62 * 2 ^ 60 := by
    rw [abs_mul]
    refine mul_le_mul ?_ hc (abs_nonneg _) (by positivity)
    unfold sqrtTwoPiFixed
    norm_num
  calc _ ≤ |forcingCoeff isSin Qc pc i τ x| + |sqrtTwoPiFixed * c| := abs_sub _ _
    _ ≤ 2 ^ 123 + 2 ^ 62 * 2 ^ 60 := add_le_add h1 h2
    _ ≤ 2 ^ 124 := by norm_num

/-- **The rows `w` against a table on the window `399`.** For packed entry rows, field rows and
table rows of `601`, `199` and `799` slots with coefficients bounded by `2 ^ 55`, `2 ^ 57` and
`2 ^ 60`, the row `wideRow isSin q psi t i τ` is the signed packed row of `799` slots of the
coefficients `wideCoeff`. `Forcing.forcingRow_eq` is the same statement for the program that
moves a table of `601` slots up by `99` slots. -/
theorem wideRow_eq {q : Six} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q.get s = zPack 128 601 (Qc s))
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hpsi : ∀ I, psi I = zPack 128 199 (pc I)) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) {t : TableRows}
    {tc : Fin 3 → Bool → ℕ → ℤ} (ht : ∀ i τ, t.get i τ = zPack 128 799 (tc i τ))
    (htc : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) :
    wideRow isSin q psi t i τ = zPack 128 799 (wideCoeff isSin Qc pc tc i τ) := by
  unfold wideRow
  simp only [Int.Internal.Linear.sub_fold, Int.mul_def]
  rw [forcingPart_eq hq hpsi, ht i τ, zPack_smul, zPack_sub,
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := abs_forcingCoeff_sub_mul_le (isSin := isSin) hQ hpc (htc i τ x) i τ x
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun x hx ↦ ?_
  rw [wideCoeff, ite_eq_left hx, zShift_eq]

/-! ### The parts of `wideNodeOut` -/

/-- The fields of a node of the kernel for a list of fields: for every entry of the list the
frame components of its mode field, its table rows and its rows `w`. -/
def wideFieldList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (row0 row1 : ℕ)
    (fs : List (ℕ × TableRows)) : List ((ℤ × ℤ × ℤ) × TableRows × Six) :=
  fs.map fun f ↦
    (psiRows D.F f.1 (gramPsiSums D row0 row1).1, f.2,
      wideRows isSin q (tri (psiRows D.F f.1 (gramPsiSums D row0 row1).1)) f.2)

/-- The pairing rows of the fields of a node of the kernel for a list of fields. -/
def widePairRowList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (fs : List (ℕ × TableRows)) : List (ℤ × ℤ) :=
  (wideFieldList isSin D q row0 row1 fs).map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)

/-- The guards of a node of the kernel for a list of fields. -/
def wideGuardsOk (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (fs : List (ℕ × TableRows)) (ac gc wc : ℕ) : Bool :=
  zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    (gramPsiSums D row0 row1).2 &&
    (wideFieldList isSin D q row0 row1 fs).all (fun f ↦ wideFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    (wideFieldList isSin D q row0 row1 fs).all
      (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    (widePairRowList isSin D q μ row0 row1 fs).all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)

/-- The output of a node is the packed list of the pairs followed by the conjunction of the
guards in one flag slot. The identity holds for either value of the flag and for every list of
fields. -/
theorem wideNodeOut_eq_parts (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (fs : List (ℕ × TableRows)) (ac gc wc : ℕ) :
    wideNodeOut isSin D q μ row0 row1 fs ac gc wc =
      Nat.add (tablePairsPackedFrom (widePairRowList isSin D q μ row0 row1 fs) (0, 0)).1
        (Nat.shiftLeft (if wideGuardsOk isSin D q μ row0 row1 fs ac gc wc then 1 else 0)
          (Nat.mul 128
            (tablePairsPackedFrom (widePairRowList isSin D q μ row0 row1 fs) (0, 0)).2)) :=
  rfl

/-- A node has one pairing row per entry of the list of fields, whatever the guards and the
tables. -/
theorem length_widePairRowList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (fs : List (ℕ × TableRows)) :
    (widePairRowList isSin D q μ row0 row1 fs).length = fs.length := by
  simp [widePairRowList, wideFieldList]

/-- The pairing rows of the entry `k` of the list of fields are the rows `tuRow` and `tvRow` of
the rows `w` of the mode field `fs[k].1` against the table `fs[k].2`. -/
theorem widePairRowList_getD (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (fs : List (ℕ × TableRows)) {k : ℕ} (hk : k < fs.length) :
    (widePairRowList isSin D q μ row0 row1 fs).getD k (0, 0) =
      (tuRow (wideRows isSin q (tri (psiRows D.F (fs[k]'hk).1 (gramPsiSums D row0 row1).1))
          (fs[k]'hk).2),
        tvRow (wideRows isSin q (tri (psiRows D.F (fs[k]'hk).1 (gramPsiSums D row0 row1).1))
          (fs[k]'hk).2) μ) := by
  unfold widePairRowList wideFieldList
  rw [List.map_map, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  rfl

/-- **The flag of a node.** When the flag slot of `wideNodeOut`, the slot `n (n + 1)` for a list
of `n` fields, is `1`, every guard of the node passes. -/
theorem wideGuardsOk_of_flag {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {fs : List (ℕ × TableRows)} {ac gc wc : ℕ}
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1) :
    wideGuardsOk isSin D q μ row0 row1 fs ac gc wc = true := by
  rw [wideNodeOut_eq_parts] at hflag
  have hP2 : (tablePairsPackedFrom (widePairRowList isSin D q μ row0 row1 fs) (0, 0)).2 =
      fs.length * (fs.length + 1) := by
    rw [tablePairsPacked_snd, length_widePairRowList]
  rw [← hP2, slot_flag_only _ (tablePairsPacked_lt _)] at hflag
  by_contra hne
  rw [ite_eq_right hne] at hflag
  exact absurd hflag (by norm_num)

/-- The guards of a node, one by one: the entry rows fit `56` bits, the guards of the group
combinations pass, the guards of every field of the list pass, and the three sums of absolute
values are below their caps. -/
theorem wideGuardsOk_parts {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {fs : List (ℕ × TableRows)} {ac gc wc : ℕ}
    (h : wideGuardsOk isSin D q μ row0 row1 fs ac gc wc = true) :
    (∀ s, zGuard 128 601 56 (q.get s) = true) ∧ (gramPsiSums D row0 row1).2 = true ∧
      (∀ f ∈ fs, wideFieldOk (psiRows D.F f.1 (gramPsiSums D row0 row1).1) f.2
        (wideRows isSin q (tri (psiRows D.F f.1 (gramPsiSums D row0 row1).1)) f.2) μ = true) ∧
      entryL1Ok q gc = true ∧
      (∀ f ∈ fs,
        zAbsSum 128 597 (uRow (tri (psiRows D.F f.1 (gramPsiSums D row0 row1).1))) ≤ ac) ∧
      (∀ f ∈ fs, zAbsSum 128 4794
        (tuRow (wideRows isSin q (tri (psiRows D.F f.1 (gramPsiSums D row0 row1).1)) f.2)) ≤
          wc) := by
  simp only [wideGuardsOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hsums⟩, hfields⟩, hel⟩, hul⟩, hwl⟩ := h
  have hmem : ∀ f ∈ fs, (psiRows D.F f.1 (gramPsiSums D row0 row1).1, f.2,
      wideRows isSin q (tri (psiRows D.F f.1 (gramPsiSums D row0 row1).1)) f.2) ∈
      wideFieldList isSin D q row0 row1 fs := fun f hf ↦
    List.mem_map.mpr ⟨f, hf, rfl⟩
  refine ⟨fun s ↦ ?_, hsums, fun f hf ↦ ?_, hel, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · fin_cases s
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
  · have h := List.all_eq_true.mp hfields _ (hmem f hf)
    exact h
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hul _ (hmem f hf))
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hwl _
      (List.mem_map.mpr ⟨_, hmem f hf, rfl⟩))

/-! ### The two slots of a pair of a packed list of pairing rows -/

/-- **The two slots of a pair of a packed list of pairing rows.** Let `rows` be any list of
pairing rows `(U, V)` and `H` any natural number placed above the packed pairs of the list. Let
`a ≤ b` be two places of the list such that the row `U` of the entry `a` is the packed row of
`tuCoeff wa`, with entries bounded by `2 ^ 55`, and the row `V` of the entry `b` the packed row
of `tvCoeff wb μc`, with entries bounded by `2 ^ 57`. Then the slots `2 pairIdx n a b` and
`2 pairIdx n a b + 1` of the number, `n` the length of the list, hold the rational part
`tablePairRat wa wb μc` and the part `tablePairPi wa wb` multiplying `π / 2` of the pairing of
the rows `wa` and `wb`. The last steps of `Forcing.nodeOut_pair` and of level 8's
`tableNodeOut_pair` are the cases of their lists of fields and of the flag word. -/
theorem signedSlot_tablePairsPacked (rows : List (ℤ × ℤ)) (H : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b < rows.length) {wa wb : Fin 3 → Bool → ℕ → ℤ} {μc : ℕ → ℤ}
    (hua : (rows.getD a (0, 0)).1 = zPack 128 4794 (tuCoeff wa))
    (hvb : (rows.getD b (0, 0)).2 = zPack 128 14382 (tvCoeff wb μc))
    (hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55) (hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57) :
    signedSlot 128 (2 * pairIdx rows.length a b)
          (Nat.add (tablePairsPackedFrom rows (0, 0)).1
            (Nat.shiftLeft H (Nat.mul 128 (tablePairsPackedFrom rows (0, 0)).2))) =
        tablePairRat wa wb μc ∧
      signedSlot 128 (2 * pairIdx rows.length a b + 1)
          (Nat.add (tablePairsPackedFrom rows (0, 0)).1
            (Nat.shiftLeft H (Nat.mul 128 (tablePairsPackedFrom rows (0, 0)).2))) =
        tablePairPi wa wb := by
  obtain ⟨hR, hPi⟩ := abs_tablePair_le hu hv
  have henc := tablePairEnc_eq hu hv
  have hpair := pairList_getD_pairIdx rows hab hb
  have h11 : ((pairList rows).getD (pairIdx rows.length a b) default).1.1 =
      zPack 128 4794 (tuCoeff wa) := by
    rw [hpair]
    exact hua
  have h22 : ((pairList rows).getD (pairIdx rows.length a b) default).2.2 =
      zPack 128 14382 (tvCoeff wb μc) := by
    rw [hpair]
    exact hvb
  have hP2 : (tablePairsPackedFrom rows (0, 0)).2 = rows.length * (rows.length + 1) :=
    tablePairsPacked_snd rows
  have hj0 : 2 * pairIdx rows.length a b < (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hj1 : 2 * pairIdx rows.length a b + 1 < (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hpacked := tablePairsPacked_eq rows
  have hlenP : 2 * (pairList rows).length = (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hpacked]
  have hlt : ∀ j < 2 * (pairList rows).length, (if j % 2 = 0 then (tablePairEnc ((pairList
      rows).getD (j / 2) default).1.1 ((pairList rows).getD (j / 2) default).2.2).1 else
      (tablePairEnc ((pairList rows).getD (j / 2) default).1.1
        ((pairList rows).getD (j / 2) default).2.2).2) < 2 ^ 128 := fun j _ ↦ by
    split_ifs <;> exact slot_lt _ _ _
  have hm0 : (2 * pairIdx rows.length a b) % 2 = 0 := Nat.mul_mod_right 2 _
  have hm1 : ¬ (2 * pairIdx rows.length a b + 1) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  have hd0 : 2 * pairIdx rows.length a b / 2 = pairIdx rows.length a b :=
    Nat.mul_div_cancel_left _ (by norm_num)
  have hd1 : (2 * pairIdx rows.length a b + 1) / 2 = pairIdx rows.length a b := by
    rw [Nat.add_div_of_dvd_right (Dvd.intro _ rfl), hd0]; norm_num
  have hj0' : 2 * pairIdx rows.length a b < 2 * (pairList rows).length := hlenP ▸ hj0
  have hj1' : 2 * pairIdx rows.length a b + 1 < 2 * (pairList rows).length := hlenP ▸ hj1
  constructor
  · refine signedSlot_toNat hR _ _ ?_
    rw [slot_below_flag _ (tablePairsPacked_lt rows) _ hj0, hpacked, slot_packed_eq hlt,
      ite_eq_left hj0', ite_eq_left hm0, hd0, h11, h22, henc]
  · refine signedSlot_toNat hPi _ _ ?_
    rw [slot_below_flag _ (tablePairsPacked_lt rows) _ hj1, hpacked, slot_packed_eq hlt,
      ite_eq_left hj1', ite_eq_right hm1, hd1, h11, h22, henc]

/-! ### The fields of a node -/

section Node

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
  {fs : List (ℕ × TableRows)} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}

/-- **The sums of absolute values of the entry rows.** For inputs with `NodeInputs` whose entry
coefficients are bounded by `2 ^ 55`, a passed guard `entryL1Ok q gc` bounds the sum of absolute
values of the `601` coefficients of every entry row by `gc`. The same steps stand inside
`Forcing.nodeOut_bounds` and level 8's `tableNodeOut_bounds` and `gramNodeOut_l1`. -/
theorem sum_abs_entry_le_of_entryL1Ok
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hel : entryL1Ok q gc = true) (s : Fin 6) :
    ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ) := by
  have hle : zAbsSum 128 601 (q.get s) ≤ gc := by
    unfold entryL1Ok at hel
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hel
    fin_cases s
    · exact Nat.le_of_ble_eq_true h0
    · exact Nat.le_of_ble_eq_true h1
    · exact Nat.le_of_ble_eq_true h2
    · exact Nat.le_of_ble_eq_true h3
    · exact Nat.le_of_ble_eq_true h4
    · exact Nat.le_of_ble_eq_true h5
  rw [hin.q_eq s] at hle
  rw [← zAbsSum_zPack (W := 128) (n := 601) (g := 55) (by norm_num) (fun x _ ↦ hQ s x)
    (by norm_num)]
  exact Nat.cast_le.mpr hle

/-- **The rows of a mode field against a table on the window `399`.** Let the inputs of the node
satisfy `NodeInputs` with entry coefficients bounded by `2 ^ 55`, let the guards of the group
combinations pass, let `m` be a mode field below the stride of the sector and `t` a table whose
six rows are the packed rows of `799` slots of coefficients `tc` that fit their slots and vanish
past slot `798`. If the guards `wideFieldOk` of the field pass, then the frame components are
bounded by `2 ^ 57`, the table coefficients by `2 ^ 60`, the rows `w` by `2 ^ 55`, their
moment-weighted rows by `2 ^ 57`, and the three pairing rows are the packed rows of `uCoeff`,
`tuCoeff` and `tvCoeff` of the coefficients `wideCoeff`. `Forcing.field_node` is the same
statement for the program that moves a table of `601` slots up by `99` slots. -/
theorem wideField_node (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hg : (gramPsiSums D row0 row1).2 = true) {m : ℕ}
    (hm : m < D.F) {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    (ht : ∀ i τ, t.get i τ = zPack 128 799 (tc i τ)) (htfit : ∀ i τ, ZFits 128 799 (tc i τ))
    (htsupp : ∀ i τ x, 799 ≤ x → tc i τ x = 0)
    (hok : wideFieldOk (psiRows D.F m (gramPsiSums D row0 row1).1) t
      (wideRows isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t) μ = true) :
    let pa := psiModel D row0 row1 cwOf A0Of A1Of m
    (∀ I x, |pa I x| ≤ 2 ^ 57) ∧ (∀ i τ x, |tc i τ x| ≤ 2 ^ 60) ∧
      (∀ i τ x, |wideCoeff isSin Qc pa tc i τ x| ≤ 2 ^ 55) ∧
      (∀ i τ x, |tgCoeff (wideCoeff isSin Qc pa tc i τ) μc x| ≤ 2 ^ 57) ∧
      uRow (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) = zPack 128 597 (uCoeff pa) ∧
      tuRow (wideRows isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t) =
        zPack 128 4794 (tuCoeff (wideCoeff isSin Qc pa tc)) ∧
      tvRow (wideRows isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t) μ =
        zPack 128 14382 (tvCoeff (wideCoeff isSin Qc pa tc) μc) := by
  intro pa
  have hp : ∀ J, tri (psiRows D.F m (gramPsiSums D row0 row1).1) J = zPack 128 199 (pa J) :=
    fun J ↦ by rw [tri_psiRows]; exact fieldRow_node_eq hin hg hm J
  simp only [wideFieldOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hw0⟩, hw1⟩,
    hw2⟩, hw3⟩, hw4⟩, hw5⟩, hg0⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩ := hok
  -- the frame components
  have hfitP : ∀ J, ZFits 128 199 (pa J) := fun J ↦
    zFits_of_abs_le (g := 67) (by norm_num) fun x _ ↦ abs_psiModel_pre_le hin hg hm J x
  have hgP : ∀ J, zGuard 128 199 58 (zPack 128 199 (pa J)) = true :=
    fin3_cases (by rw [← hp 0]; exact hp0) (by rw [← hp 1]; exact hp1) (by rw [← hp 2]; exact hp2)
  have hpb : ∀ J x, |pa J x| ≤ 2 ^ 57 := fun J x ↦ by
    by_cases hx : x < 199
    · exact abs_le_of_zGuard (hfitP J) (hgP J) hx
    · simp only [pa, psiModel, ite_eq_right hx, abs_zero]; positivity
  -- the table rows
  have htg : ∀ i τ, zGuard 128 799 61 (t.get i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
  have htb : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := htg i τ
      rw [ht i τ] at h
      exact abs_le_of_zGuard (htfit i τ) h hx
    · rw [htsupp i τ x (by omega)]; simp
  -- the rows `w`
  have hwr : ∀ i τ,
      wideRow isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t i τ =
        zPack 128 799 (wideCoeff isSin Qc pa tc i τ) := wideRow_eq hin.q_eq hQ hp hpb ht htb
  have hwfit : ∀ i τ, ZFits 128 799 (wideCoeff isSin Qc pa tc i τ) := fun i τ ↦
    zFits_of_abs_le (g := 72) (by norm_num) fun x _ ↦ by
      unfold wideCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num)
        ((abs_forcingCoeff_sub_mul_le (isSin := isSin) hQ hpb (htb i τ x) i τ x).trans
          (by norm_num))
  have hwg : ∀ i τ, zGuard 128 799 56
      (wideRow isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw5
  have hwb : ∀ i τ x, |wideCoeff isSin Qc pa tc i τ x| ≤ 2 ^ 55 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := hwg i τ
      rw [hwr i τ] at h
      exact abs_le_of_zGuard (hwfit i τ) h hx
    · rw [wideCoeff, ite_eq_right hx]; simp
  have hwsupp : ∀ i τ x, 799 ≤ x → wideCoeff isSin Qc pa tc i τ x = 0 := fun i τ _ hx ↦
    wideCoeff_eq_zero_of_le Qc pa tc i τ hx
  -- the moment-weighted rows
  have htgr : ∀ i τ,
      tgRow (wideRow isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t i τ) μ =
        zPack 128 799 (tgCoeff (wideCoeff isSin Qc pa tc i τ) μc) := fun i τ ↦
    tgRow_eq (hwr i τ) hin.μ_eq (hwb i τ) hin.μ_le
  have htgfit : ∀ i τ, ZFits 128 799 (tgCoeff (wideCoeff isSin Qc pa tc i τ) μc) := fun i τ ↦
    zFits_of_abs_le (g := 58) (by norm_num) fun x _ ↦ by
      unfold tgCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_zConv_le' (by positivity)
        (hwb i τ) hin.μ_le _).trans (by norm_num))
  have htgg : ∀ i τ, zGuard 128 799 58
      (tgRow (wideRow isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t i τ) μ) =
        true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  have htgb : ∀ i τ x, |tgCoeff (wideCoeff isSin Qc pa tc i τ) μc x| ≤ 2 ^ 57 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := htgg i τ
      rw [htgr i τ] at h
      exact abs_le_of_zGuard (htgfit i τ) h hx
    · rw [tgCoeff, ite_eq_right hx]; simp
  exact ⟨hpb, htb, hwb, htgb, uRow_eq hp,
    tuRow_eq (w := wideRows isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true),
    tvRow_eq (w := wideRows isSin q (tri (psiRows D.F m (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true)
      hwb hwsupp hin.μ_eq hin.μ_le⟩

/-- **The pairings of a node.** Let the inputs of the node satisfy `NodeInputs`, let every entry
of the list `fs` name a mode field of the sector, let the table of the entry `k` be the packed
rows of `799` slots of coefficients `tcOf k` that fit their slots and vanish past slot `798`,
and let the flag slot of `wideNodeOut` be `1`. Then for two places `a ≤ b` of the list the slots
`2 pairIdx n a b` and `2 pairIdx n a b + 1` of the output, `n` the length of the list, hold the
rational part and the part multiplying `π / 2` of the pairing of the rows `w` of the two
entries. The rows `w` of the entry `k` are the coefficients `wideCoeff` of the entry rows `Qc`,
of the frame components `psiModel` of the mode field `fs[k].1` and of the table `tcOf k`. -/
theorem wideNodeOut_pair (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1)
    {a b : ℕ} (ha : a < fs.length) (hb : b < fs.length) (hab : a ≤ b) :
    signedSlot 128 (2 * pairIdx fs.length a b)
          (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) =
        tablePairRat
          (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'ha).1) (tcOf a))
          (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1) (tcOf b)) μc ∧
      signedSlot 128 (2 * pairIdx fs.length a b + 1)
          (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) =
        tablePairPi
          (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'ha).1) (tcOf a))
          (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1) (tcOf b)) := by
  obtain ⟨hQg, hsums, hfield, -, -, -⟩ := wideGuardsOk_parts (wideGuardsOk_of_flag hflag)
  have hQ := abs_Qc_le hin hQg
  have hFa := wideField_node hin hQ hsums ((hfs _ (List.getElem_mem ha)).trans_le hin.n_le)
    (htab a ha) (htfit a) (htsupp a) (hfield _ (List.getElem_mem ha))
  have hFb := wideField_node hin hQ hsums ((hfs _ (List.getElem_mem hb)).trans_le hin.n_le)
    (htab b hb) (htfit b) (htsupp b) (hfield _ (List.getElem_mem hb))
  simp only at hFa hFb
  obtain ⟨-, -, hwa, -, -, htua, -⟩ := hFa
  obtain ⟨-, -, hwb, htgb, -, -, htvb⟩ := hFb
  have hlen := length_widePairRowList isSin D q μ row0 row1 fs
  have h := signedSlot_tablePairsPacked (widePairRowList isSin D q μ row0 row1 fs)
    (if wideGuardsOk isSin D q μ row0 row1 fs ac gc wc then 1 else 0) hab
    (by rw [hlen]; exact hb)
    ((congrArg Prod.fst (widePairRowList_getD isSin D q μ row0 row1 fs ha)).trans htua)
    ((congrArg Prod.snd (widePairRowList_getD isSin D q μ row0 row1 fs hb)).trans htvb)
    (abs_tuCoeff_le hwa) (abs_tvCoeff_le hwb htgb)
  rw [hlen] at h
  rw [wideNodeOut_eq_parts]
  exact h

/-- **The bounds at a node.** Under the hypotheses of `wideNodeOut_pair`, when the flag slot of
`wideNodeOut` is `1`, for every entry `k` of the list the rows `w`, their moment-weighted rows,
the frame components and the table rows are bounded by `2 ^ 55`, `2 ^ 57`, `2 ^ 57` and
`2 ^ 60`, and the sums of absolute values of the entry rows, of the pairing row
`[ψ_0 | ψ_1 | ψ_2]` and of the rows `w` are at most `gc`, `ac` and `wc`. -/
theorem wideNodeOut_bounds (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1) :
    (∀ k (hk : k < fs.length), ∀ i τ x,
      |wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k) i τ x| ≤
        2 ^ 55 ∧
      |tgCoeff (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k)
        i τ) μc x| ≤ 2 ^ 57 ∧
      |tcOf k i τ x| ≤ 2 ^ 60) ∧
    (∀ k (hk : k < fs.length), ∀ I x,
      |psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1 I x| ≤ 2 ^ 57) ∧
    (∀ s, ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ)) ∧
    (∀ k (hk : k < fs.length),
      ∑ x ∈ range 597, |uCoeff (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) x| ≤
        (ac : ℤ)) ∧
    (∀ k (hk : k < fs.length), ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799,
      |wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k) i τ x| ≤
        (wc : ℤ)) := by
  obtain ⟨hQg, hsums, hfield, hel, hul, hwl⟩ := wideGuardsOk_parts (wideGuardsOk_of_flag hflag)
  have hQ := abs_Qc_le hin hQg
  have hF := fun k (hk : k < fs.length) ↦ wideField_node hin hQ hsums
    ((hfs _ (List.getElem_mem hk)).trans_le hin.n_le) (htab k hk) (htfit k) (htsupp k)
    (hfield _ (List.getElem_mem hk))
  refine ⟨fun k hk i τ x ↦ ?_, fun k hk ↦ (hF k hk).1,
    fun s ↦ sum_abs_entry_le_of_entryL1Ok hin hQ hel s, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨-, htb, hwb, htgb, -⟩ := hF k hk
    exact ⟨hwb i τ x, htgb i τ x, htb i τ x⟩
  · obtain ⟨hpb, -, -, -, hu, -⟩ := hF k hk
    have hle := hul _ (List.getElem_mem hk)
    rw [hu] at hle
    rw [← zAbsSum_zPack (W := 128) (n := 597) (g := 57) (by norm_num)
      (fun x _ ↦ abs_uCoeff_le hpb x) (by norm_num)]
    exact Nat.cast_le.mpr hle
  · obtain ⟨-, -, hwb, -, -, htu, -⟩ := hF k hk
    have hle := hwl _ (List.getElem_mem hk)
    rw [htu] at hle
    rw [← sum_abs_tuCoeff, ← zAbsSum_zPack (W := 128) (n := 4794) (g := 55) (by norm_num)
      (fun x _ ↦ abs_tuCoeff_le hwb x) (by norm_num)]
    exact Nat.cast_le.mpr hle

end Node

end NavierStokes.Nonuniqueness.Exact.OddBall
