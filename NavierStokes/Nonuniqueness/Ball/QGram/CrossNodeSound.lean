/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.CrossKernel
public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeSound

/-!
# The output of a node of the cross kernel

The slots of `crossNodeOut` (`QGram/CrossKernel`) in terms of the coefficients of
`QGram/TableModel`. The packing `crossPairsPackedFrom` places the pair `(a, b)` at the slots
`2 (a n + b)` and `2 (a n + b) + 1`, where `n` is the number of fields of the second family
(`crossPairsPacked_eq`). The fields of `D` are those of the table kernel against the zero table
(`crossField_node_left`, from `tableField_node`), and the fields of the second family have zero
frame components (`crossField_node`).

At a node, the flag slot of `crossNodeOut` is the conjunction of its guards (`crossNodeOut_ok`).
When it is `1`, the slots of every pair `(a, b)` hold the two parts of the pairing of their rows
`w` (`crossNodeOut_pair`), and the rows, their entries and the sums of absolute values satisfy
the bounds of the guards (`crossNodeOut_bounds`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-! ### The packed pairings -/

/-- The cross packing with any packing function of the pairs. -/
def crossPackedWith (pr : ℤ → ℤ → ℕ → ℕ) (vs : List ℤ) : List ℤ → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | U :: us, st => crossPackedWith pr vs us (vs.foldl (fun (st' : ℕ × ℕ) V ↦
      (Nat.add st'.1 (pr U V st'.2), Nat.add st'.2 2)) st)

/-- The cross-pair collector is the generic rectangular collector specialized to table pairing
digits, preserving any initial accumulator and slot offset. -/
theorem crossPairsPackedFrom_eq_with (vs us : List ℤ) (st : ℕ × ℕ) :
    crossPairsPackedFrom vs us st = crossPackedWith tablePairSlots vs us st := by
  induction us generalizing st with
  | nil => rfl
  | cons U us ih => exact ih _

/-- Pairing one forward row with a list of reverse rows adds one two-digit encoding per list entry,
in list order, and advances the slot offset by twice the list length. -/
theorem foldl_crossStep (pr : ℤ → ℤ → ℕ → ℕ) (U : ℤ) (vs : List ℤ) (acc k : ℕ) :
    vs.foldl (fun (st' : ℕ × ℕ) V ↦ (Nat.add st'.1 (pr U V st'.2), Nat.add st'.2 2)) (acc, k) =
      (acc + ∑ j ∈ range vs.length, pr U (vs.getD j 0) (k + 2 * j), k + 2 * vs.length) := by
  induction vs generalizing acc k with
  | nil => simp
  | cons V vs ih =>
    rw [List.foldl_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Prod.mk.injEq, mul_zero,
      add_zero]
    constructor
    · rw [add_assoc, add_comm (pr U V k)]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show k + 2 + 2 * j = k + 2 * (j + 1) by ring]
    · ring

/-- **The cross packing.** The pair `(a, b)` is the term `a n + b` of the sum. -/
theorem crossPackedWith_eq (pr : ℤ → ℤ → ℕ → ℕ) (vs us : List ℤ) (acc k : ℕ) :
    crossPackedWith pr vs us (acc, k) =
      (acc + ∑ p ∈ range (us.length * vs.length),
          pr (us.getD (p / vs.length) 0) (vs.getD (p % vs.length) 0) (k + 2 * p),
        k + 2 * (us.length * vs.length)) := by
  induction us generalizing acc k with
  | nil => simp [crossPackedWith]
  | cons U us ih =>
    unfold crossPackedWith
    rw [foldl_crossStep, ih, List.length_cons,
      show (us.length + 1) * vs.length = vs.length + us.length * vs.length by ring, sum_range_add]
    set n := vs.length
    simp only [Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    have e1 : ∑ j ∈ range n, pr U (vs.getD j 0) (k + 2 * j) =
        ∑ p ∈ range n, pr ((U :: us).getD (p / n) 0) (vs.getD (p % n) 0) (k + 2 * p) :=
      sum_congr rfl fun p hp ↦ by
        rw [Nat.div_eq_of_lt (mem_range.mp hp), Nat.mod_eq_of_lt (mem_range.mp hp),
          List.getD_cons_zero]
    have e2 : ∑ p ∈ range (us.length * n),
          pr (us.getD (p / n) 0) (vs.getD (p % n) 0) (k + 2 * n + 2 * p) =
        ∑ p ∈ range (us.length * n),
          pr ((U :: us).getD ((n + p) / n) 0) (vs.getD ((n + p) % n) 0) (k + 2 * (n + p)) :=
      sum_congr rfl fun p hp ↦ by
        have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
          rw [h, mul_zero] at hp
          simp at hp
        rw [Nat.add_div_left _ hn, Nat.add_mod_left, List.getD_cons_succ,
          show k + 2 * n + 2 * p = k + 2 * (n + p) by ring]
    rw [e1, e2, add_assoc]

/-- The packed pairings of every row of `us` with every row of `vs` as slots of width `128`. -/
theorem crossPairsPacked_eq (vs us : List ℤ) :
    crossPairsPackedFrom vs us (0, 0) = (packSlots 128 (2 * (us.length * vs.length)) (fun j ↦
        if j % 2 = 0 then
          (tablePairEnc (us.getD (j / 2 / vs.length) 0) (vs.getD (j / 2 % vs.length) 0)).1
        else (tablePairEnc (us.getD (j / 2 / vs.length) 0) (vs.getD (j / 2 % vs.length) 0)).2),
      2 * (us.length * vs.length)) := by
  rw [crossPairsPackedFrom_eq_with, crossPackedWith_eq]
  simp only [zero_add, Prod.mk.injEq, and_true]
  rw [← packSlots_pairs 128 _
      (fun p ↦ (tablePairEnc (us.getD (p / vs.length) 0) (vs.getD (p % vs.length) 0)).1)
      (fun p ↦ (tablePairEnc (us.getD (p / vs.length) 0) (vs.getD (p % vs.length) 0)).2),
    packSlots_eq_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [tablePairSlots_eq_enc, show 128 * (2 * p + 1) = 128 * (2 * p) + 128 by ring, pow_add,
    show 2 * 128 * p = 128 * (2 * p) by ring]
  ring

/-- The rectangular cross-pair packing fits below its reported slot count, including either empty
family, so the following flag is disjoint from its digits. -/
theorem crossPairsPacked_lt (vs us : List ℤ) :
    (crossPairsPackedFrom vs us (0, 0)).1 <
      2 ^ (128 * (crossPairsPackedFrom vs us (0, 0)).2) := by
  rw [crossPairsPacked_eq]
  exact packSlots_lt fun j _ ↦ by split_ifs <;> exact slot_lt _ _ _

/-- The cross collector uses two slots for each ordered pair from the two families, with no
triangular restriction. -/
theorem crossPairsPacked_snd (vs us : List ℤ) :
    (crossPairsPackedFrom vs us (0, 0)).2 = 2 * (us.length * vs.length) := by
  rw [crossPairsPackedFrom_eq_with, crossPackedWith_eq]
  exact Nat.zero_add _

/-! ### The parts of `crossNodeOut` -/

/-- The fields of `D` at a node of the cross kernel: the frame components and the rows `w`
against the zero table. -/
def crossFields (D : GramData) (q : Six) (row0 row1 : ℕ) : List ((ℤ × ℤ × ℤ) × Six) :=
  (List.range D.nFields).map fun a ↦
    (psiRows D.F a (gramPsiSums D row0 row1).1,
      wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable)

/-- The table rows and the rows `w` of the fields of the second family at a node of the cross
kernel. -/
def crossOthers (q : Six) (phi : ℕ → TableRows) (nPhi : ℕ) : List (TableRows × Six) :=
  (List.range nPhi).map fun b ↦ (phi b, wRows q (fun _ ↦ 0) (phi b))

/-- The pairing rows of the fields of `D` at a node of the cross kernel. -/
def crossUs (D : GramData) (q : Six) (row0 row1 : ℕ) : List ℤ :=
  (crossFields D q row0 row1).map fun f ↦ tuRow f.2

/-- The paired rows of the fields of the second family at a node of the cross kernel. -/
def crossVs (q : Six) (μ : ℤ) (phi : ℕ → TableRows) (nPhi : ℕ) : List ℤ :=
  (crossOthers q phi nPhi).map fun o ↦ tvRow o.2 μ

/-- The guards of a node of the cross kernel. -/
def crossOk (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) (phi : ℕ → TableRows) (nPhi : ℕ)
    (ac gc wc : ℕ) : Bool :=
  zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    (gramPsiSums D row0 row1).2 &&
    (crossFields D q row0 row1).all (fun f ↦ tableFieldOk f.1 zeroTable f.2 μ) &&
    (crossOthers q phi nPhi).all (fun o ↦ crossFieldOk o.1 o.2 μ) &&
    entryL1Ok q gc &&
    (crossFields D q row0 row1).all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    (crossFields D q row0 row1).all (fun f ↦ Nat.ble (zAbsSum 128 4794 (tuRow f.2)) wc) &&
    (crossOthers q phi nPhi).all (fun o ↦ Nat.ble (zAbsSum 128 4794 (tuRow o.2)) wc)

/-- A cross node output consists of its rectangular pair packing followed by the conjunction of its
guards in one flag slot. -/
theorem crossNodeOut_eq_parts (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (phi : ℕ → TableRows) (nPhi ac gc wc : ℕ) :
    crossNodeOut D q μ row0 row1 phi nPhi ac gc wc =
      Nat.add (crossPairsPackedFrom (crossVs q μ phi nPhi) (crossUs D q row0 row1) (0, 0)).1
        (Nat.shiftLeft (if crossOk D q μ row0 row1 phi nPhi ac gc wc then 1 else 0)
          (Nat.mul 128
            (crossPairsPackedFrom (crossVs q μ phi nPhi) (crossUs D q row0 row1) (0, 0)).2)) :=
  rfl

/-- The left family contributes exactly one forward pairing row per field of the sector data. -/
theorem length_crossUs (D : GramData) (q : Six) (row0 row1 : ℕ) :
    (crossUs D q row0 row1).length = D.nFields := by
  simp [crossUs, crossFields]

/-- The second family contributes exactly `nPhi` reverse pairing rows, each computed from a zero
frame field and its own table. -/
theorem length_crossVs (q : Six) (μ : ℤ) (phi : ℕ → TableRows) (nPhi : ℕ) :
    (crossVs q μ phi nPhi).length = nPhi := by
  simp [crossVs, crossOthers]

/-- A valid left-field index selects its forward residual row against the zero table. -/
theorem crossUs_getD (D : GramData) (q : Six) (row0 row1 : ℕ) {a : ℕ} (ha : a < D.nFields) :
    (crossUs D q row0 row1).getD a 0 =
      tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable) := by
  unfold crossUs crossFields
  rw [List.map_map, getD_map_range _ _ _ ha]
  rfl

/-- A valid second-family index selects the moment/difference reverse row of its table with zero
frame components. -/
theorem crossVs_getD (q : Six) (μ : ℤ) (phi : ℕ → TableRows) {nPhi b : ℕ} (hb : b < nPhi) :
    (crossVs q μ phi nPhi).getD b 0 = tvRow (wRows q (fun _ ↦ 0) (phi b)) μ := by
  unfold crossVs crossOthers
  rw [List.map_map, getD_map_range _ _ _ hb]
  rfl

/-- **The flag of a node of the cross kernel.** -/
theorem crossNodeOut_ok {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ} {phi : ℕ → TableRows}
    {nPhi ac gc wc : ℕ}
    (hflag : slot 128 (2 * (D.nFields * nPhi))
      (crossNodeOut D q μ row0 row1 phi nPhi ac gc wc) = 1) :
    crossOk D q μ row0 row1 phi nPhi ac gc wc = true := by
  rw [crossNodeOut_eq_parts] at hflag
  have hP2 : (crossPairsPackedFrom (crossVs q μ phi nPhi) (crossUs D q row0 row1) (0, 0)).2 =
      2 * (D.nFields * nPhi) := by
    rw [crossPairsPacked_snd, length_crossUs, length_crossVs]
  rw [← hP2, slot_flag_only _ (crossPairsPacked_lt _ _)] at hflag
  by_contra hne
  rw [ite_eq_right hne] at hflag
  exact absurd hflag (by norm_num)

/-- Every valid sector field occurs among the left cross fields together with its residual rows
against the zero table. -/
theorem mem_crossFields {D : GramData} {q : Six} {row0 row1 a : ℕ} (ha : a < D.nFields) :
    (psiRows D.F a (gramPsiSums D row0 row1).1,
      wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable) ∈
      crossFields D q row0 row1 :=
  List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩

/-- The guards of a node of the cross kernel, one by one. -/
theorem crossOk_parts {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ} {phi : ℕ → TableRows}
    {nPhi ac gc wc : ℕ} (h : crossOk D q μ row0 row1 phi nPhi ac gc wc = true) :
    (∀ s, zGuard 128 601 56 (q.get s) = true) ∧ (gramPsiSums D row0 row1).2 = true ∧
      (∀ a < D.nFields, tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) zeroTable
        (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable) μ = true) ∧
      (∀ b < nPhi, crossFieldOk (phi b) (wRows q (fun _ ↦ 0) (phi b)) μ = true) ∧
      entryL1Ok q gc = true ∧
      (∀ a < D.nFields,
        zAbsSum 128 597 (uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1))) ≤ ac) ∧
      (∀ a < D.nFields, zAbsSum 128 4794
        (tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable)) ≤ wc) ∧
      (∀ b < nPhi, zAbsSum 128 4794 (tuRow (wRows q (fun _ ↦ 0) (phi b))) ≤ wc) := by
  simp only [crossOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hsums⟩, hfields⟩, hothers⟩, hel⟩, hul⟩,
    hwl⟩, hvl⟩ := h
  refine ⟨fun s ↦ ?_, hsums, fun a ha ↦ ?_, fun b hb ↦ ?_, hel, fun a ha ↦ ?_, fun a ha ↦ ?_,
    fun b hb ↦ ?_⟩
  · fin_cases s
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
  · have h := List.all_eq_true.mp hfields _ (mem_crossFields ha)
    exact h
  · have hm : (phi b, wRows q (fun _ ↦ 0) (phi b)) ∈ crossOthers q phi nPhi :=
      List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
    have h := List.all_eq_true.mp hothers _ hm
    exact h
  · have h := List.all_eq_true.mp hul _ (mem_crossFields ha)
    exact Nat.le_of_ble_eq_true h
  · have h := List.all_eq_true.mp hwl _ (mem_crossFields ha)
    exact Nat.le_of_ble_eq_true h
  · have hm : (phi b, wRows q (fun _ ↦ 0) (phi b)) ∈ crossOthers q phi nPhi :=
      List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
    have h := List.all_eq_true.mp hvl _ hm
    exact Nat.le_of_ble_eq_true h

/-! ### The fields of a node -/

/-- Every component and trigonometric type of the zero table is the signed packing of 601 zero
coefficients. -/
theorem zeroTable_get (i : Fin 3) (τ : Bool) :
    zeroTable.get i τ = zPack 128 601 (fun _ ↦ 0) := by
  rw [zPack_zero]
  unfold TableRows.get zeroTable
  split_ifs <;> rfl

section Node

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- The rows of field `a` of `D` at a node against the zero table, and their bounds, once the
guards of the field pass. -/
theorem crossField_node_left (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ}
    (ha : a < D.F)
    (hok : tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) zeroTable
      (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable) μ = true) :
    let pa := psiModel D row0 row1 cwOf A0Of A1Of a
    (∀ I x, |pa I x| ≤ 2 ^ 57) ∧
      (∀ i τ x, |wCoeff Qc pa (fun _ _ _ ↦ 0) i τ x| ≤ 2 ^ 55) ∧
      (∀ i τ x, |tgCoeff (wCoeff Qc pa (fun _ _ _ ↦ 0) i τ) μc x| ≤ 2 ^ 57) ∧
      uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) = zPack 128 597 (uCoeff pa) ∧
      tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) zeroTable) =
        zPack 128 4794 (tuCoeff (wCoeff Qc pa (fun _ _ _ ↦ 0))) := by
  intro pa
  obtain ⟨hpb, -, hwb, htgb, hu, htu, -⟩ := tableField_node (tc := fun _ _ _ ↦ 0) hin hQ hg ha
    zeroTable_get (fun _ _ ↦ zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) hok
  exact ⟨hpb, hwb, htgb, hu, htu⟩

/-- The rows of a field of the second family at a node, with zero frame components, against a
table `t` of coefficients `tc`, and their bounds, once the guards of the field pass. -/
theorem crossField_node (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    (ht : ∀ i τ, t.get i τ = zPack 128 601 (tc i τ)) (htfit : ∀ i τ, ZFits 128 601 (tc i τ))
    (htsupp : ∀ i τ x, 601 ≤ x → tc i τ x = 0)
    (hok : crossFieldOk t (wRows q (fun _ ↦ 0) t) μ = true) :
    (∀ i τ x, |tc i τ x| ≤ 2 ^ 60) ∧ (∀ i τ x, |wCoeff Qc (fun _ _ ↦ 0) tc i τ x| ≤ 2 ^ 55) ∧
      (∀ i τ x, |tgCoeff (wCoeff Qc (fun _ _ ↦ 0) tc i τ) μc x| ≤ 2 ^ 57) ∧
      tuRow (wRows q (fun _ ↦ 0) t) = zPack 128 4794 (tuCoeff (wCoeff Qc (fun _ _ ↦ 0) tc)) ∧
      tvRow (wRows q (fun _ ↦ 0) t) μ =
        zPack 128 14382 (tvCoeff (wCoeff Qc (fun _ _ ↦ 0) tc) μc) := by
  have hpb : ∀ (I : Fin 3) (x : ℕ), |(fun (_ : Fin 3) (_ : ℕ) ↦ (0 : ℤ)) I x| ≤ 2 ^ 57 :=
    fun _ _ ↦ by simp
  simp only [crossFieldOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hw0⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩,
    hw5⟩, hg0⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩ := hok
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
  have hwr : ∀ i τ, wRow q (fun _ ↦ 0) t i τ =
      zPack 128 799 (wCoeff Qc (fun _ _ ↦ 0) tc i τ) :=
    wRow_eq (psi := fun _ ↦ 0) (pc := fun _ _ ↦ 0) hin.q_eq hQ
      (fun _ ↦ (zPack_zero 128 199).symm) hpb ht htb
  have hwfit : ∀ i τ, ZFits 128 799 (wCoeff Qc (fun _ _ ↦ 0) tc i τ) := fun i τ ↦
    zFits_of_abs_le (g := 72) (by norm_num) fun x _ ↦ by
      unfold wCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_wPre_le hQ hpb htb i τ x).trans
        (by norm_num))
  have hwg : ∀ i τ, zGuard 128 799 56 (wRow q (fun _ ↦ 0) t i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw5
  have hwb : ∀ i τ x, |wCoeff Qc (fun _ _ ↦ 0) tc i τ x| ≤ 2 ^ 55 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := hwg i τ
      rw [hwr i τ] at h
      exact abs_le_of_zGuard (hwfit i τ) h hx
    · rw [wCoeff, ite_eq_right hx]; simp
  have hwsupp : ∀ i τ x, 799 ≤ x → wCoeff Qc (fun _ _ ↦ 0) tc i τ x = 0 := fun i τ x hx ↦ by
    rw [wCoeff, ite_eq_right (by omega)]
  -- the moment-weighted rows
  have htgr : ∀ i τ, tgRow (wRow q (fun _ ↦ 0) t i τ) μ =
      zPack 128 799 (tgCoeff (wCoeff Qc (fun _ _ ↦ 0) tc i τ) μc) := fun i τ ↦
    tgRow_eq (hwr i τ) hin.μ_eq (hwb i τ) hin.μ_le
  have htgfit : ∀ i τ, ZFits 128 799 (tgCoeff (wCoeff Qc (fun _ _ ↦ 0) tc i τ) μc) := fun i τ ↦
    zFits_of_abs_le (g := 58) (by norm_num) fun x _ ↦ by
      unfold tgCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_zConv_le' (by positivity)
        (hwb i τ) hin.μ_le _).trans (by norm_num))
  have htgg : ∀ i τ, zGuard 128 799 58 (tgRow (wRow q (fun _ ↦ 0) t i τ) μ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  have htgb : ∀ i τ x, |tgCoeff (wCoeff Qc (fun _ _ ↦ 0) tc i τ) μc x| ≤ 2 ^ 57 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := htgg i τ
      rw [htgr i τ] at h
      exact abs_le_of_zGuard (htgfit i τ) h hx
    · rw [tgCoeff, ite_eq_right hx]; simp
  exact ⟨htb, hwb, htgb,
    tuRow_eq (w := wRows q (fun _ ↦ 0) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true),
    tvRow_eq (w := wRows q (fun _ ↦ 0) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true)
      hwb hwsupp hin.μ_eq hin.μ_le⟩

end Node

/-! ### The node -/

/-- **The pairings of a node of the cross kernel.** When the flag slot of `crossNodeOut` is `1`,
its slots `2 (a nPhi + b)` and `2 (a nPhi + b) + 1` hold the rational part and the part
multiplying `π / 2` of the pairing of the rows `w` of field `a < D.nFields` against the zero
table and of field `b < nPhi` of the second family, with zero frame components, against its
table. -/
theorem crossNodeOut_pair {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {phi : ℕ → TableRows} {nPhi : ℕ} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ b i τ, (phi b).get i τ = zPack 128 601 (tcOf b i τ))
    (htfit : ∀ b i τ, ZFits 128 601 (tcOf b i τ))
    (htsupp : ∀ b i τ x, 601 ≤ x → tcOf b i τ x = 0)
    (hflag : slot 128 (2 * (D.nFields * nPhi))
      (crossNodeOut D q μ row0 row1 phi nPhi ac gc wc) = 1)
    {a b : ℕ} (ha : a < D.nFields) (hb : b < nPhi) :
    signedSlot 128 (2 * (a * nPhi + b)) (crossNodeOut D q μ row0 row1 phi nPhi ac gc wc) =
        tablePairRat
          (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) i τ)
          (fun i τ ↦ wCoeff Qc (fun _ _ ↦ 0) (tcOf b) i τ) μc ∧
      signedSlot 128 (2 * (a * nPhi + b) + 1)
          (crossNodeOut D q μ row0 row1 phi nPhi ac gc wc) =
        tablePairPi
          (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) i τ)
          (fun i τ ↦ wCoeff Qc (fun _ _ ↦ 0) (tcOf b) i τ) := by
  obtain ⟨hQg, hsums, hfield, hcross, -, -, -, -⟩ := crossOk_parts (crossNodeOut_ok hflag)
  have hQ := abs_Qc_le hin hQg
  have hFa := crossField_node_left hin hQ hsums (ha.trans_le hin.n_le) (hfield a ha)
  simp only at hFa
  obtain ⟨-, hwa, -, -, htua⟩ := hFa
  obtain ⟨-, hwb, htgb, -, htvb⟩ :=
    crossField_node hin hQ (htab b) (htfit b) (htsupp b) (hcross b hb)
  set wa := wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) with hwa_def
  set wb := wCoeff Qc (fun _ _ ↦ 0) (tcOf b) with hwb_def
  have hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55 := abs_tuCoeff_le hwa
  have hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57 := abs_tvCoeff_le hwb htgb
  obtain ⟨hR, hPi⟩ := abs_tablePair_le hu hv
  have henc := tablePairEnc_eq hu hv
  rw [crossNodeOut_eq_parts]
  set us := crossUs D q row0 row1 with hus
  set vs := crossVs q μ phi nPhi with hvs
  have hlu : us.length = D.nFields := length_crossUs D q row0 row1
  have hlv : vs.length = nPhi := length_crossVs q μ phi nPhi
  have hidx : a * nPhi + b < D.nFields * nPhi :=
    calc a * nPhi + b < a * nPhi + nPhi := Nat.add_lt_add_left hb _
      _ = (a + 1) * nPhi := by ring
      _ ≤ D.nFields * nPhi := Nat.mul_le_mul_right _ ha
  have hP2 : (crossPairsPackedFrom vs us (0, 0)).2 = 2 * (D.nFields * nPhi) := by
    rw [crossPairsPacked_snd, hlu, hlv]
  have hj0 : 2 * (a * nPhi + b) < (crossPairsPackedFrom vs us (0, 0)).2 := by
    rw [hP2]; omega
  have hj1 : 2 * (a * nPhi + b) + 1 < (crossPairsPackedFrom vs us (0, 0)).2 := by
    rw [hP2]; omega
  have hpacked := crossPairsPacked_eq vs us
  have hlenP : 2 * (us.length * vs.length) = (crossPairsPackedFrom vs us (0, 0)).2 := by
    rw [hpacked]
  have hlt : ∀ j < 2 * (us.length * vs.length), (if j % 2 = 0 then
      (tablePairEnc (us.getD (j / 2 / vs.length) 0) (vs.getD (j / 2 % vs.length) 0)).1
      else (tablePairEnc (us.getD (j / 2 / vs.length) 0) (vs.getD (j / 2 % vs.length) 0)).2) <
      2 ^ 128 := fun j _ ↦ by
    split_ifs <;> exact slot_lt _ _ _
  have hm0 : 2 * (a * nPhi + b) % 2 = 0 := Nat.mul_mod_right 2 _
  have hm1 : ¬ (2 * (a * nPhi + b) + 1) % 2 = 0 := by omega
  have hd0 : 2 * (a * nPhi + b) / 2 = a * nPhi + b := Nat.mul_div_cancel_left _ (by norm_num)
  have hd1 : (2 * (a * nPhi + b) + 1) / 2 = a * nPhi + b := by omega
  have hpos : 0 < nPhi := by omega
  have hdiv : (a * nPhi + b) / nPhi = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  have hmod : (a * nPhi + b) % nPhi = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hU : us.getD a 0 = zPack 128 4794 (tuCoeff wa) := by
    rw [hus, crossUs_getD D q row0 row1 ha, htua]
  have hV : vs.getD b 0 = zPack 128 14382 (tvCoeff wb μc) := by
    rw [hvs, crossVs_getD q μ phi hb, htvb]
  have hj0' : 2 * (a * nPhi + b) < 2 * (us.length * vs.length) := hlenP ▸ hj0
  have hj1' : 2 * (a * nPhi + b) + 1 < 2 * (us.length * vs.length) := hlenP ▸ hj1
  constructor
  · refine signedSlot_toNat hR _ _ ?_
    rw [slot_below_flag _ (crossPairsPacked_lt vs us) _ hj0, hpacked, slot_packed_eq hlt,
      ite_eq_left hj0', ite_eq_left hm0, hd0, hlv, hdiv, hmod, hU, hV, henc]
  · refine signedSlot_toNat hPi _ _ ?_
    rw [slot_below_flag _ (crossPairsPacked_lt vs us) _ hj1, hpacked, slot_packed_eq hlt,
      ite_eq_left hj1', ite_eq_right hm1, hd1, hlv, hdiv, hmod, hU, hV, henc]

/-- **The bounds at a node of the cross kernel.** When the flag slot of `crossNodeOut` is `1`,
the rows `w` and their moment-weighted rows of the fields of both families, the frame
components of the fields of `D` and the table rows of the second family are bounded, and the
sums of absolute values of the entry rows, of the pairing rows `[ψ_0 | ψ_1 | ψ_2]` and of the
rows `w` of both families are at most `gc`, `ac` and `wc`. -/
theorem crossNodeOut_bounds {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {phi : ℕ → TableRows} {nPhi : ℕ} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ b i τ, (phi b).get i τ = zPack 128 601 (tcOf b i τ))
    (htfit : ∀ b i τ, ZFits 128 601 (tcOf b i τ))
    (htsupp : ∀ b i τ x, 601 ≤ x → tcOf b i τ x = 0)
    (hflag : slot 128 (2 * (D.nFields * nPhi))
      (crossNodeOut D q μ row0 row1 phi nPhi ac gc wc) = 1) :
    (∀ a < D.nFields, ∀ i τ x,
      |wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) i τ x| ≤ 2 ^ 55 ∧
      |tgCoeff (wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) i τ) μc x| ≤
        2 ^ 57) ∧
    (∀ b < nPhi, ∀ i τ x,
      |wCoeff Qc (fun _ _ ↦ 0) (tcOf b) i τ x| ≤ 2 ^ 55 ∧
      |tgCoeff (wCoeff Qc (fun _ _ ↦ 0) (tcOf b) i τ) μc x| ≤ 2 ^ 57 ∧
      |tcOf b i τ x| ≤ 2 ^ 60) ∧
    (∀ a < D.nFields, ∀ I x, |psiModel D row0 row1 cwOf A0Of A1Of a I x| ≤ 2 ^ 57) ∧
    (∀ s, ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ)) ∧
    (∀ a < D.nFields,
      ∑ x ∈ range 597, |uCoeff (psiModel D row0 row1 cwOf A0Of A1Of a) x| ≤ (ac : ℤ)) ∧
    (∀ a < D.nFields, ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799,
      |wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (fun _ _ _ ↦ 0) i τ x| ≤ (wc : ℤ)) ∧
    (∀ b < nPhi, ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799,
      |wCoeff Qc (fun _ _ ↦ 0) (tcOf b) i τ x| ≤ (wc : ℤ)) := by
  obtain ⟨hQg, hsums, hfield, hcross, hel, hul, hwl, hvl⟩ :=
    crossOk_parts (crossNodeOut_ok hflag)
  have hQ := abs_Qc_le hin hQg
  have hF := fun a (ha : a < D.nFields) ↦
    crossField_node_left hin hQ hsums (ha.trans_le hin.n_le) (hfield a ha)
  have hG := fun b (hb : b < nPhi) ↦
    crossField_node hin hQ (htab b) (htfit b) (htsupp b) (hcross b hb)
  refine ⟨fun a ha i τ x ↦ ?_, fun b hb i τ x ↦ ?_, fun a ha ↦ (hF a ha).1, fun s ↦ ?_,
    fun a ha ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨-, hwb, htgb, -⟩ := hF a ha
    exact ⟨hwb i τ x, htgb i τ x⟩
  · obtain ⟨htb, hwb, htgb, -⟩ := hG b hb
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
  · obtain ⟨hpb, -, -, hu, -⟩ := hF a ha
    have hle := hul a ha
    rw [hu] at hle
    rw [← zAbsSum_zPack (W := 128) (n := 597) (g := 57) (by norm_num)
      (fun x _ ↦ abs_uCoeff_le hpb x) (by norm_num)]
    exact Nat.cast_le.mpr hle
  · obtain ⟨-, hwb, -, -, htu⟩ := hF a ha
    have hle := hwl a ha
    rw [htu] at hle
    rw [← sum_abs_tuCoeff, ← zAbsSum_zPack (W := 128) (n := 4794) (g := 55) (by norm_num)
      (fun x _ ↦ abs_tuCoeff_le hwb x) (by norm_num)]
    exact Nat.cast_le.mpr hle
  · obtain ⟨-, hwb, -, htu, -⟩ := hG b hb
    have hle := hvl b hb
    rw [htu] at hle
    rw [← sum_abs_tuCoeff, ← zAbsSum_zPack (W := 128) (n := 4794) (g := 55) (by norm_num)
      (fun x _ ↦ abs_tuCoeff_le hwb x) (by norm_num)]
    exact Nat.cast_le.mpr hle

end NavierStokes.Nonuniqueness.Ball
