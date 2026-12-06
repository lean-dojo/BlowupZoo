/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.Programs
public import NavierStokes.Nonuniqueness.Exact.Forcing.Model
public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeSound

/-!
# The output of a node of the kernel of the forcing rows

## Motivation

The kernel evaluates `forcingNodeOut isSin …` to one natural number per node. What does each slot
of that number hold, in terms of the coefficients of the entry rows of `Q`, of the fields and of
the tables, when the types of the six entries of `Q` are any assignment `isSin`?

## The idea

The program works on packed rows, and a product of packed rows is the packed row of the
convolution of their coefficients as long as no slot overflows. The guards of the program are
exactly the bounds that exclude an overflow. So when the flag slot of the output is `1`, every
stage is the packed row of an explicit list of integers: the parts of `∑_I P_iI ψ_I`
(`forcingPart_eq`), the rows `w` (`forcingRow_eq`), and from there on level 8's stages for
arbitrary rows (the moment-weighted rows, the difference rows, the pairing rows and their
product). The two slots of a pair of fields then hold the rational part and the part multiplying
`π / 2` of the pairing of their rows `w`.

The types of the entries enter in the first stage only, as the choice of the products that go
into the cosine part and into the sine part, and no step of the argument looks at their values.
So the proofs are level 8's proofs with the function `isSin` in the place of its `entryIsSin`.

## Main results

All for every type assignment `isSin`, all sector data `D` with `NodeInputs`, all tables and all
caps (scope: all).

* `forcingPart_eq`, `forcingRow_eq`: the first two stages as packed rows of `forcingCoeff` and
  `rowCoeff`.
* `guardsOk_of_flag`, `guardsOk_parts`: when the flag slot is `1` every guard passes, and the
  guards one by one.
* `field_node`: the rows of one field and their bounds, once its guards pass.
* `nodeOut_pair`: when the flag is `1`, the slots `2 pairIdx n a b` and `2 pairIdx n a b + 1`
  hold `tablePairRat` and `tablePairPi` of the rows `rowCoeff isSin Qc (psiModel … a) (tcOf a)`
  and `rowCoeff isSin Qc (psiModel … b) (tcOf b)`.
* `nodeOut_bounds`: when the flag is `1`, the bounds of the guards hold for the coefficients.
* The `example`s at the end: every theorem of level 8 that is proved again here is the theorem
  here at `isSin = entryIsSin`.

## Relations

Uses, as they are, level 8's `NodeInputs`, `psiModel`, `fieldRow_node_eq`, `abs_Qc_le`,
`abs_psiModel_pre_le`, `uRow_eq` (`NavierStokes/Nonuniqueness/Ball/QGram/NodeSound.lean`,
`KernelStages.lean`) and every statement of `TableNodeSound.lean` about arbitrary rows:
`zUp_table_eq`, `tgRow_eq`, `tuRow_eq`, `tvRow_eq`, `abs_tuCoeff_le`, `abs_tvCoeff_le`,
`tablePairEnc_eq`, `abs_tablePair_le`, `sum_abs_tuCoeff`, `tablePairsPacked_eq`,
`tablePairsPacked_lt`, `tablePairsPacked_snd`, `slot_flag_only`, `tri_psiRows`. Proved again with
`isSin`: `qPart_eq`, `abs_qPartCoeff_le`, `abs_wPre_le`, `wRow_eq`, `tableNodeOut_eq_parts`,
`length_tableRowList`, `tableRowList_getD`, `tableNodeOut_ok`, `tableOk_parts`, `tableField_node`,
`tableNodeOut_pair`, `tableNodeOut_bounds`. `Forcing/RowError.lean` compares the slots with the
integral of the exact fields.

## What stays open

Level 8 keeps its own copies of the twelve statements, so that the released proof stays as
published. Their content is the case `isSin = entryIsSin` of the statements here.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool}

/-! ### The rows `w` -/

/-- The part of type `τ` of component `i` of `∑_I P_iI ψ_I` is the signed packed row of `799`
slots of the coefficients `forcingCoeff`: the sum of the three convolutions of an entry row with a
field row whose product has type `τ`. This identity is polynomial and needs no bound. -/
theorem forcingPart_eq {q : Six} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q.get s = zPack 128 601 (Qc s))
    {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ} (hpsi : ∀ I, psi I = zPack 128 199 (pc I))
    (i : Fin 3) (τ : Bool) :
    forcingPart isSin q psi i τ = zPack 128 799 (forcingCoeff isSin Qc pc i τ) := by
  have hterm : ∀ I : Fin 3, (if (isSin (compensationSlot i I) != compIsSin I) = τ then
      zSigned (isSin (compensationSlot i I)) (compIsSin I)
        (Int.mul (q.get (compensationSlot i I)) (psi I)) else 0) =
      zPack 128 799 fun x ↦ if (isSin (compensationSlot i I) != compIsSin I) = τ then
        zSign (isSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x
      else 0 := fun I ↦ by
    split_ifs
    · rw [zSigned_eq, Int.mul_def, hq, hpsi, zPack_mul' 128 601 199,
        show (601 + 199 - 1 : ℕ) = 799 from rfl, zPack_smul]
    · simp
  unfold forcingPart
  simp only [Int.add_def]
  rw [hterm 0, hterm 1, hterm 2, zPack_add, zPack_add]
  refine zPack_congr fun x _ ↦ ?_
  simp only [forcingCoeff, Fin.sum_univ_three]

/-- Entry coefficients bounded by `2 ^ 55` and field coefficients bounded by `2 ^ 57` give the
bound `2 ^ 123` of every coefficient of a part of `∑_I P_iI ψ_I`. -/
theorem abs_forcingCoeff_le {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) (i : Fin 3) (τ : Bool)
    (x : ℕ) : |forcingCoeff isSin Qc pc i τ x| ≤ 2 ^ 123 := by
  unfold forcingCoeff
  rw [Fin.sum_univ_three]
  have hterm : ∀ I : Fin 3, |(if (isSin (compensationSlot i I) != compIsSin I) = τ then
      zSign (isSin (compensationSlot i I)) (compIsSin I) *
        zConv 601 199 (Qc (compensationSlot i I)) (pc I) x else 0)| ≤
      601 * (2 ^ 55 * 2 ^ 57) := fun I ↦ by
    split_ifs
    · rw [abs_mul, abs_zSign, one_mul]
      exact_mod_cast abs_zConv_le' (by positivity) (hQ _) (hpc _) x
    · simp
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)).trans ?_
  norm_num

/-- The entries of a row `w` before rounding are at most `2 ^ 124`, for entry coefficients
bounded by `2 ^ 55`, field coefficients by `2 ^ 57` and table coefficients by `2 ^ 60`. -/
theorem abs_rowPre_le {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ} {tc : Fin 3 → Bool → ℕ → ℤ}
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57)
    (htc : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) (x : ℕ) :
    |forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x| ≤ 2 ^ 124 := by
  have h1 := abs_forcingCoeff_le (isSin := isSin) hQ hpc i τ x
  have h2 : |sqrtTwoPiFixed * tableShift tc i τ x| ≤ 2 ^ 62 * 2 ^ 60 := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · unfold sqrtTwoPiFixed; norm_num
    · unfold tableShift
      split_ifs
      · exact htc _ _ _
      · simp
  calc _ ≤ |forcingCoeff isSin Qc pc i τ x| + |sqrtTwoPiFixed * tableShift tc i τ x| :=
        abs_sub _ _
    _ ≤ 2 ^ 123 + 2 ^ 62 * 2 ^ 60 := add_le_add h1 h2
    _ ≤ 2 ^ 124 := by norm_num

/-- **The rows `w`.** For packed entry rows, field rows and table rows with coefficients bounded
by `2 ^ 55`, `2 ^ 57` and `2 ^ 60`, the row `forcingRow isSin q psi t i τ` is the signed packed
row of `799` slots of the coefficients `rowCoeff`. -/
theorem forcingRow_eq {q : Six} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q.get s = zPack 128 601 (Qc s))
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hpsi : ∀ I, psi I = zPack 128 199 (pc I)) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) {t : TableRows}
    {tc : Fin 3 → Bool → ℕ → ℤ} (ht : ∀ i τ, t.get i τ = zPack 128 601 (tc i τ))
    (htc : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) :
    forcingRow isSin q psi t i τ = zPack 128 799 (rowCoeff isSin Qc pc tc i τ) := by
  unfold forcingRow
  simp only [Int.Internal.Linear.sub_fold, Int.mul_def]
  rw [forcingPart_eq hq hpsi, zUp_table_eq (ht i τ), zPack_smul, zPack_sub,
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := abs_rowPre_le (isSin := isSin) hQ hpc htc i τ x
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun x hx ↦ ?_
  rw [rowCoeff, ite_eq_left hx, zShift_eq]

/-! ### The parts of `forcingNodeOut` -/

/-- The fields of a node of the kernel: the frame components, the table rows and the rows
`w`. -/
def nodeFieldList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) : List ((ℤ × ℤ × ℤ) × TableRows × Six) :=
  (List.range D.nFields).map fun a ↦
    (psiRows D.F a (gramPsiSums D row0 row1).1, tab a,
      forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a))

/-- The pairing rows of the fields of a node of the kernel. -/
def pairRowList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) : List (ℤ × ℤ) :=
  (nodeFieldList isSin D q row0 row1 tab).map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)

/-- The guards of a node of the kernel. -/
def guardsOk (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) (ac gc wc : ℕ) : Bool :=
  zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    (gramPsiSums D row0 row1).2 &&
    (nodeFieldList isSin D q row0 row1 tab).all (fun f ↦ tableFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    (nodeFieldList isSin D q row0 row1 tab).all
      (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    (pairRowList isSin D q μ row0 row1 tab).all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)

/-- The output of a node is the packed list of the pairs followed by the conjunction of the
guards in one flag slot. The identity holds for either value of the flag. -/
theorem forcingNodeOut_eq_parts (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (tab : ℕ → TableRows) (ac gc wc : ℕ) :
    forcingNodeOut isSin D q μ row0 row1 tab ac gc wc =
      Nat.add (tablePairsPackedFrom (pairRowList isSin D q μ row0 row1 tab) (0, 0)).1
        (Nat.shiftLeft (if guardsOk isSin D q μ row0 row1 tab ac gc wc then 1 else 0)
          (Nat.mul 128 (tablePairsPackedFrom (pairRowList isSin D q μ row0 row1 tab) (0, 0)).2)) :=
  rfl

/-- A node has one pairing row per field, whatever the guards and the tables. -/
theorem length_pairRowList (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (tab : ℕ → TableRows) :
    (pairRowList isSin D q μ row0 row1 tab).length = D.nFields := by
  simp [pairRowList, nodeFieldList]

/-- The pairing rows of the field `a < D.nFields` are the rows `tuRow` and `tvRow` of its rows
`w` against its own table. -/
theorem pairRowList_getD (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ)
    (row0 row1 : ℕ) (tab : ℕ → TableRows) {a : ℕ} (ha : a < D.nFields) :
    (pairRowList isSin D q μ row0 row1 tab).getD a (0, 0) =
      (tuRow (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)),
        tvRow (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a))
          μ) := by
  unfold pairRowList nodeFieldList
  rw [List.map_map, getD_map_range _ _ _ ha]
  rfl

/-- **The flag of a node.** When the flag slot of `forcingNodeOut` is `1`, every guard of the
node passes. -/
theorem guardsOk_of_flag {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {tab : ℕ → TableRows} {ac gc wc : ℕ}
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1) :
    guardsOk isSin D q μ row0 row1 tab ac gc wc = true := by
  rw [forcingNodeOut_eq_parts] at hflag
  have hP2 : (tablePairsPackedFrom (pairRowList isSin D q μ row0 row1 tab) (0, 0)).2 =
      D.nFields * (D.nFields + 1) := by
    rw [tablePairsPacked_snd, length_pairRowList]
  rw [← hP2, slot_flag_only _ (tablePairsPacked_lt _)] at hflag
  by_contra hne
  rw [ite_eq_right hne] at hflag
  exact absurd hflag (by norm_num)

/-- The guards of a node, one by one: the entry rows fit `56` bits, the guards of the group
combinations pass, the guards of every field pass, and the three sums of absolute values are
below their caps. -/
theorem guardsOk_parts {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {tab : ℕ → TableRows} {ac gc wc : ℕ}
    (h : guardsOk isSin D q μ row0 row1 tab ac gc wc = true) :
    (∀ s, zGuard 128 601 56 (q.get s) = true) ∧ (gramPsiSums D row0 row1).2 = true ∧
      (∀ a < D.nFields, tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) (tab a)
        (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)) μ =
          true) ∧
      entryL1Ok q gc = true ∧
      (∀ a < D.nFields,
        zAbsSum 128 597 (uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1))) ≤ ac) ∧
      (∀ a < D.nFields, zAbsSum 128 4794
        (tuRow (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a))) ≤
          wc) := by
  simp only [guardsOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hsums⟩, hfields⟩, hel⟩, hul⟩, hwl⟩ := h
  have hmem : ∀ a < D.nFields, (psiRows D.F a (gramPsiSums D row0 row1).1, tab a,
      forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)) ∈
      nodeFieldList isSin D q row0 row1 tab := fun a ha ↦
    List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩
  refine ⟨fun s ↦ ?_, hsums, fun a ha ↦ ?_, hel, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · fin_cases s
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
  · have h := List.all_eq_true.mp hfields _ (hmem a ha)
    exact h
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hul _ (hmem a ha))
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hwl _
      (List.mem_map.mpr ⟨_, hmem a ha, rfl⟩))

/-! ### The fields of a node -/

section Node

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- The rows of field `a` at a node against a table `t` of coefficients `tc`, and their bounds,
once the guards of the field pass: the frame components are bounded by `2 ^ 57`, the table
coefficients by `2 ^ 60`, the rows `w` by `2 ^ 55`, their moment-weighted rows by `2 ^ 57`, and
the three pairing rows are the packed rows of `uCoeff`, `tuCoeff` and `tvCoeff`. -/
theorem field_node (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ}
    (ha : a < D.F) {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    (ht : ∀ i τ, t.get i τ = zPack 128 601 (tc i τ)) (htfit : ∀ i τ, ZFits 128 601 (tc i τ))
    (htsupp : ∀ i τ x, 601 ≤ x → tc i τ x = 0)
    (hok : tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) t
      (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) μ = true) :
    let pa := psiModel D row0 row1 cwOf A0Of A1Of a
    (∀ I x, |pa I x| ≤ 2 ^ 57) ∧ (∀ i τ x, |tc i τ x| ≤ 2 ^ 60) ∧
      (∀ i τ x, |rowCoeff isSin Qc pa tc i τ x| ≤ 2 ^ 55) ∧
      (∀ i τ x, |tgCoeff (rowCoeff isSin Qc pa tc i τ) μc x| ≤ 2 ^ 57) ∧
      uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) = zPack 128 597 (uCoeff pa) ∧
      tuRow (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) =
        zPack 128 4794 (tuCoeff (rowCoeff isSin Qc pa tc)) ∧
      tvRow (forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) μ =
        zPack 128 14382 (tvCoeff (rowCoeff isSin Qc pa tc) μc) := by
  intro pa
  have hp : ∀ J, tri (psiRows D.F a (gramPsiSums D row0 row1).1) J = zPack 128 199 (pa J) :=
    fun J ↦ by rw [tri_psiRows]; exact fieldRow_node_eq hin hg ha J
  simp only [tableFieldOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hw0⟩, hw1⟩,
    hw2⟩, hw3⟩, hw4⟩, hw5⟩, hg0⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩ := hok
  -- the frame components
  have hfitP : ∀ J, ZFits 128 199 (pa J) := fun J ↦
    zFits_of_abs_le (g := 67) (by norm_num) fun x _ ↦ abs_psiModel_pre_le hin hg ha J x
  have hgP : ∀ J, zGuard 128 199 58 (zPack 128 199 (pa J)) = true :=
    fin3_cases (by rw [← hp 0]; exact hp0) (by rw [← hp 1]; exact hp1) (by rw [← hp 2]; exact hp2)
  have hpb : ∀ J x, |pa J x| ≤ 2 ^ 57 := fun J x ↦ by
    by_cases hx : x < 199
    · exact abs_le_of_zGuard (hfitP J) (hgP J) hx
    · simp only [pa, psiModel, ite_eq_right hx, abs_zero]; positivity
  -- the table rows
  have htg : ∀ i τ, zGuard 128 601 61 (t.get i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
  have htb : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60 := fun i τ x ↦ by
    by_cases hx : x < 601
    · have h := htg i τ
      rw [ht i τ] at h
      exact abs_le_of_zGuard (htfit i τ) h hx
    · rw [htsupp i τ x (by omega)]; simp
  -- the rows `w`
  have hwr : ∀ i τ,
      forcingRow isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ =
        zPack 128 799 (rowCoeff isSin Qc pa tc i τ) := forcingRow_eq hin.q_eq hQ hp hpb ht htb
  have hwfit : ∀ i τ, ZFits 128 799 (rowCoeff isSin Qc pa tc i τ) := fun i τ ↦
    zFits_of_abs_le (g := 72) (by norm_num) fun x _ ↦ by
      unfold rowCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num)
        ((abs_rowPre_le (isSin := isSin) hQ hpb htb i τ x).trans (by norm_num))
  have hwg : ∀ i τ, zGuard 128 799 56
      (forcingRow isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw5
  have hwb : ∀ i τ x, |rowCoeff isSin Qc pa tc i τ x| ≤ 2 ^ 55 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := hwg i τ
      rw [hwr i τ] at h
      exact abs_le_of_zGuard (hwfit i τ) h hx
    · rw [rowCoeff, ite_eq_right hx]; simp
  have hwsupp : ∀ i τ x, 799 ≤ x → rowCoeff isSin Qc pa tc i τ x = 0 := fun i τ x hx ↦ by
    rw [rowCoeff, ite_eq_right (by omega)]
  -- the moment-weighted rows
  have htgr : ∀ i τ,
      tgRow (forcingRow isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) μ =
        zPack 128 799 (tgCoeff (rowCoeff isSin Qc pa tc i τ) μc) := fun i τ ↦
    tgRow_eq (hwr i τ) hin.μ_eq (hwb i τ) hin.μ_le
  have htgfit : ∀ i τ, ZFits 128 799 (tgCoeff (rowCoeff isSin Qc pa tc i τ) μc) := fun i τ ↦
    zFits_of_abs_le (g := 58) (by norm_num) fun x _ ↦ by
      unfold tgCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_zConv_le' (by positivity)
        (hwb i τ) hin.μ_le _).trans (by norm_num))
  have htgg : ∀ i τ, zGuard 128 799 58
      (tgRow (forcingRow isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) μ) =
        true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  have htgb : ∀ i τ x, |tgCoeff (rowCoeff isSin Qc pa tc i τ) μc x| ≤ 2 ^ 57 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := htgg i τ
      rw [htgr i τ] at h
      exact abs_le_of_zGuard (htgfit i τ) h hx
    · rw [tgCoeff, ite_eq_right hx]; simp
  exact ⟨hpb, htb, hwb, htgb, uRow_eq hp,
    tuRow_eq (w := forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true),
    tvRow_eq (w := forcingRows isSin q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true)
      hwb hwsupp hin.μ_eq hin.μ_le⟩

end Node

/-! ### The node -/

/-- **The pairings of a node.** When the flag slot of `forcingNodeOut` is `1`, its slots
`2 pairIdx n a b` and `2 pairIdx n a b + 1` hold the rational part and the part multiplying
`π / 2` of the pairing of the rows `w` of the fields `a ≤ b < n` against their tables. The rows
`w` of a field are the coefficients `rowCoeff` of the entry rows `Qc`, of the frame components
`psiModel` of the field and of its table. -/
theorem nodeOut_pair {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields) :
    signedSlot 128 (2 * pairIdx D.nFields a b)
          (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) =
        tablePairRat
          (fun i τ ↦ rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ)
          (fun i τ ↦ rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) i τ)
          μc ∧
      signedSlot 128 (2 * pairIdx D.nFields a b + 1)
          (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) =
        tablePairPi
          (fun i τ ↦ rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ)
          (fun i τ ↦ rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) i τ) := by
  obtain ⟨hQg, hsums, hfield, -, -, -⟩ := guardsOk_parts (guardsOk_of_flag hflag)
  have hQ := abs_Qc_le hin hQg
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have hFa := field_node hin hQ hsums (ha.trans_le hin.n_le) (htab a) (htfit a) (htsupp a)
    (hfield a ha)
  have hFb := field_node hin hQ hsums (hb.trans_le hin.n_le) (htab b) (htfit b) (htsupp b)
    (hfield b hb)
  simp only at hFa hFb
  obtain ⟨-, -, hwa, -, -, htua, -⟩ := hFa
  obtain ⟨-, -, hwb, htgb, -, -, htvb⟩ := hFb
  set wa := rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) with hwa_def
  set wb := rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) with hwb_def
  have hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55 := abs_tuCoeff_le hwa
  have hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57 := abs_tvCoeff_le hwb htgb
  obtain ⟨hR, hPi⟩ := abs_tablePair_le hu hv
  have henc := tablePairEnc_eq hu hv
  rw [forcingNodeOut_eq_parts]
  set rows := pairRowList isSin D q μ row0 row1 tab with hrows
  have hlen : rows.length = D.nFields := length_pairRowList isSin D q μ row0 row1 tab
  have hP2 : (tablePairsPackedFrom rows (0, 0)).2 = D.nFields * (D.nFields + 1) := by
    rw [tablePairsPacked_snd, hlen]
  have hpair := pairList_getD_pairIdx rows hab (by rw [hlen]; exact hb)
  rw [hlen, pairRowList_getD isSin D q μ row0 row1 tab ha,
    pairRowList_getD isSin D q μ row0 row1 tab hb, htua, htvb] at hpair
  have hj0 : 2 * pairIdx D.nFields a b < (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hj1 : 2 * pairIdx D.nFields a b + 1 < (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hpacked := tablePairsPacked_eq rows
  have hlenP : 2 * (pairList rows).length = (tablePairsPackedFrom rows (0, 0)).2 := by
    rw [hpacked]
  have hlt : ∀ j < 2 * (pairList rows).length, (if j % 2 = 0 then (tablePairEnc ((pairList
      rows).getD (j / 2) default).1.1 ((pairList rows).getD (j / 2) default).2.2).1 else
      (tablePairEnc ((pairList rows).getD (j / 2) default).1.1
        ((pairList rows).getD (j / 2) default).2.2).2) < 2 ^ 128 := fun j _ ↦ by
    split_ifs <;> exact slot_lt _ _ _
  have hm0 : (2 * pairIdx D.nFields a b) % 2 = 0 := Nat.mul_mod_right 2 _
  have hm1 : ¬ (2 * pairIdx D.nFields a b + 1) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  have hd0 : 2 * pairIdx D.nFields a b / 2 = pairIdx D.nFields a b :=
    Nat.mul_div_cancel_left _ (by norm_num)
  have hd1 : (2 * pairIdx D.nFields a b + 1) / 2 = pairIdx D.nFields a b := by
    rw [Nat.add_div_of_dvd_right (Dvd.intro _ rfl), hd0]; norm_num
  have hj0' : 2 * pairIdx D.nFields a b < 2 * (pairList rows).length := hlenP ▸ hj0
  have hj1' : 2 * pairIdx D.nFields a b + 1 < 2 * (pairList rows).length := hlenP ▸ hj1
  constructor
  · refine signedSlot_toNat hR _ _ ?_
    rw [slot_below_flag _ (tablePairsPacked_lt rows) _ hj0, hpacked, slot_packed_eq hlt,
      ite_eq_left hj0', ite_eq_left hm0, hd0, hpair, henc]
  · refine signedSlot_toNat hPi _ _ ?_
    rw [slot_below_flag _ (tablePairsPacked_lt rows) _ hj1, hpacked, slot_packed_eq hlt,
      ite_eq_left hj1', ite_eq_right hm1, hd1, hpair, henc]

/-- **The bounds at a node.** For inputs with `NodeInputs` and tables that pack the coefficients
`tcOf`, when the flag slot of `forcingNodeOut` is `1`, the rows `w`, their moment-weighted rows,
the frame components and the table rows of every field are bounded by `2 ^ 55`, `2 ^ 57`,
`2 ^ 57` and `2 ^ 60`, and the sums of absolute values of the entry rows, of the pairing rows
`[ψ_0 | ψ_1 | ψ_2]` and of the rows `w` are at most `gc`, `ac` and `wc`. -/
theorem nodeOut_bounds {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1) :
    (∀ a < D.nFields, ∀ i τ x,
      |rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ x| ≤ 2 ^ 55 ∧
      |tgCoeff (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ) μc x| ≤
        2 ^ 57 ∧
      |tcOf a i τ x| ≤ 2 ^ 60) ∧
    (∀ a < D.nFields, ∀ I x, |psiModel D row0 row1 cwOf A0Of A1Of a I x| ≤ 2 ^ 57) ∧
    (∀ s, ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ)) ∧
    (∀ a < D.nFields,
      ∑ x ∈ range 597, |uCoeff (psiModel D row0 row1 cwOf A0Of A1Of a) x| ≤ (ac : ℤ)) ∧
    (∀ a < D.nFields, ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799,
      |rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ x| ≤ (wc : ℤ)) := by
  obtain ⟨hQg, hsums, hfield, hel, hul, hwl⟩ := guardsOk_parts (guardsOk_of_flag hflag)
  have hQ := abs_Qc_le hin hQg
  have hF := fun a (ha : a < D.nFields) ↦ field_node hin hQ hsums (ha.trans_le hin.n_le)
    (htab a) (htfit a) (htsupp a) (hfield a ha)
  refine ⟨fun a ha i τ x ↦ ?_, fun a ha ↦ (hF a ha).1, fun s ↦ ?_, fun a ha ↦ ?_,
    fun a ha ↦ ?_⟩
  · obtain ⟨-, htb, hwb, htgb, -⟩ := hF a ha
    exact ⟨hwb i τ x, htgb i τ x, htb i τ x⟩
  · have hle : zAbsSum 128 601 (q.get s) ≤ gc := by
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
  · obtain ⟨hpb, -, -, -, hu, -⟩ := hF a ha
    have hle := hul a ha
    rw [hu] at hle
    rw [← zAbsSum_zPack (W := 128) (n := 597) (g := 57) (by norm_num)
      (fun x _ ↦ abs_uCoeff_le hpb x) (by norm_num)]
    exact Nat.cast_le.mpr hle
  · obtain ⟨-, -, hwb, -, -, htu, -⟩ := hF a ha
    have hle := hwl a ha
    rw [htu] at hle
    rw [← sum_abs_tuCoeff, ← zAbsSum_zPack (W := 128) (n := 4794) (g := 55) (by norm_num)
      (fun x _ ↦ abs_tuCoeff_le hwb x) (by norm_num)]
    exact Nat.cast_le.mpr hle

/-! ### Level 8 is the case of its own types

The three definitions of level 8 are those here at `isSin = entryIsSin`. Each `example` after
them says that a theorem of level 8 and the theorem here at `isSin = entryIsSin` prove the same
statement: the two statements unfold to the same term, and this is all that `rfl` has to check,
since two proofs of one statement are equal. -/

/-- Level 8's `tableFields` is `nodeFieldList` for the types `entryIsSin`. -/
theorem nodeFieldList_entryIsSin : nodeFieldList entryIsSin = tableFields := rfl

/-- Level 8's `tableRowList` is `pairRowList` for the types `entryIsSin`. -/
theorem pairRowList_entryIsSin : pairRowList entryIsSin = tableRowList := rfl

/-- Level 8's `tableOk` is `guardsOk` for the types `entryIsSin`. -/
theorem guardsOk_entryIsSin : guardsOk entryIsSin = tableOk := rfl

/-- Level 8's `qPart_eq` is `forcingPart_eq` at `isSin = entryIsSin`. -/
example : @qPart_eq = @forcingPart_eq entryIsSin := rfl

/-- Level 8's `abs_qPartCoeff_le` is `abs_forcingCoeff_le` at `isSin = entryIsSin`. -/
example : @abs_qPartCoeff_le = @abs_forcingCoeff_le entryIsSin := rfl

/-- Level 8's `abs_wPre_le` is `abs_rowPre_le` at `isSin = entryIsSin`. -/
example : @abs_wPre_le = @abs_rowPre_le entryIsSin := rfl

/-- Level 8's `wRow_eq` is `forcingRow_eq` at `isSin = entryIsSin`. -/
example : @wRow_eq = @forcingRow_eq entryIsSin := rfl

/-- Level 8's `tableNodeOut_eq_parts` is `forcingNodeOut_eq_parts` at `isSin = entryIsSin`. -/
example : @tableNodeOut_eq_parts = forcingNodeOut_eq_parts entryIsSin := rfl

/-- Level 8's `length_tableRowList` is `length_pairRowList` at `isSin = entryIsSin`. -/
example : @length_tableRowList = length_pairRowList entryIsSin := rfl

/-- Level 8's `tableRowList_getD` is `pairRowList_getD` at `isSin = entryIsSin`. -/
example : @tableRowList_getD = @pairRowList_getD entryIsSin := rfl

/-- Level 8's `tableNodeOut_ok` is `guardsOk_of_flag` at `isSin = entryIsSin`. -/
example : @tableNodeOut_ok = @guardsOk_of_flag entryIsSin := rfl

/-- Level 8's `tableOk_parts` is `guardsOk_parts` at `isSin = entryIsSin`. -/
example : @tableOk_parts = @guardsOk_parts entryIsSin := rfl

/-- Level 8's `tableField_node` is `field_node` at `isSin = entryIsSin`. -/
example : @tableField_node = @field_node entryIsSin := rfl

/-- Level 8's `tableNodeOut_pair` is `nodeOut_pair` at `isSin = entryIsSin`. -/
example : @tableNodeOut_pair = @nodeOut_pair entryIsSin := rfl

/-- Level 8's `tableNodeOut_bounds` is `nodeOut_bounds` at `isSin = entryIsSin`. -/
example : @tableNodeOut_bounds = @nodeOut_bounds entryIsSin := rfl

end NavierStokes.Nonuniqueness.Exact.Forcing
