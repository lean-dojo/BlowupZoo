/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.KernelStages

/-!
# The output of a node of the Gram kernel

`gramNodeOut` packs the pairings of the pairs of fields in the order of `pairList`, two slots
per pair, and one flag slot above them. The flag is the conjunction `nodeOk` of the guards
(`gramNodeOut_eq_parts`, `slot_flag`), the pair slots are the slots of the packed pairs
(`slot_below_flag`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The two slots of `pairSlots U V k`. -/
def pairEnc (U V : ℤ) : ℕ × ℕ :=
  let P := Int.toNat (Int.add (Int.mul U V) (zBias 128 2388))
  (slot 128 596 P, slot 128 1790 P)

/-- A pair contributes its rational and `π/2` encodings to two consecutive 128-bit slots starting at
`k`; both digits are extracted from the same biased product. -/
theorem pairSlots_eq_enc (U V : ℤ) (k : ℕ) :
    pairSlots U V k = (pairEnc U V).1 * 2 ^ (128 * k) + (pairEnc U V).2 * 2 ^ (128 * (k + 1)) := by
  unfold pairSlots pairEnc
  simp only [Nat.mul_eq, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

/-- The packed pairs of a list of rows as slots of width `128`. -/
theorem pairsPacked_eq (rows : List (ℤ × ℤ)) :
    pairsPacked rows = (packSlots 128 (2 * (pairList rows).length) (fun j ↦
        if j % 2 = 0 then (pairEnc ((pairList rows).getD (j / 2) default).1.1
          ((pairList rows).getD (j / 2) default).2.2).1
        else (pairEnc ((pairList rows).getD (j / 2) default).1.1
          ((pairList rows).getD (j / 2) default).2.2).2),
      2 * (pairList rows).length) := by
  unfold pairsPacked
  rw [pairsPackedFrom_eq_with, pairsPackedWith_eq]
  simp only [zero_add, Prod.mk.injEq, and_true]
  rw [← packSlots_pairs 128 _ (fun p ↦ (pairEnc ((pairList rows).getD p default).1.1
      ((pairList rows).getD p default).2.2).1) (fun p ↦ (pairEnc ((pairList rows).getD p
      default).1.1 ((pairList rows).getD p default).2.2).2), packSlots_eq_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [pairSlots_eq_enc, show 128 * (2 * p + 1) = 128 * (2 * p) + 128 by ring, pow_add,
    show 2 * 128 * p = 128 * (2 * p) by ring]
  ring

/-- The packed pair list fits below its reported number of 128-bit slots, including the empty list.
Thus the following flag slot cannot alter any pair digit. -/
theorem pairsPacked_lt (rows : List (ℤ × ℤ)) :
    (pairsPacked rows).1 < 2 ^ (128 * (pairsPacked rows).2) := by
  rw [pairsPacked_eq]
  exact packSlots_lt fun j _ ↦ by split_ifs <;> exact slot_lt _ _ _

/-- **The flag of a node.** -/
theorem slot_flag (P : ℕ × ℕ) (hP : P.1 < 2 ^ (128 * P.2)) (ok : Bool) (X : ℕ) :
    slot 128 P.2 (Nat.add P.1 (Nat.shiftLeft (Nat.add (if ok then 1 else 0)
      (Nat.shiftLeft X 128)) (Nat.mul 128 P.2))) = if ok then 1 else 0 := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  rw [slot_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add,
    Nat.add_mul_mod_self_right]
  split_ifs <;> norm_num

/-- The slots below the flag are those of the packed pairs. -/
theorem slot_below_flag (P : ℕ × ℕ) (hP : P.1 < 2 ^ (128 * P.2)) (H : ℕ) {j : ℕ}
    (hj : j < P.2) :
    slot 128 j (Nat.add P.1 (Nat.shiftLeft H (Nat.mul 128 P.2))) = slot 128 j P.1 := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  rw [slot_add_mul_pow hP, ite_eq_left hj]

/-- The position of the pair `(a, b)`, `a ≤ b`, of `n` rows in `pairList`. -/
def pairIdx : ℕ → ℕ → ℕ → ℕ
  | _, 0, b => b
  | n, a + 1, b => n + pairIdx (n - 1) a (b - 1)

/-- For `a ≤ b` within the row list, the triangular pair index selects exactly rows `a` and `b`,
including diagonal pairs. -/
theorem pairList_getD_pairIdx (rows : List (ℤ × ℤ)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < rows.length) :
    (pairList rows).getD (pairIdx rows.length a b) default =
      (rows.getD a (0, 0), rows.getD b (0, 0)) := by
  induction rows generalizing a b with
  | nil => simp at hb
  | cons x xs ih =>
    cases a with
    | zero =>
      rw [pairIdx, pairList_getD_cons_left hb]
      rfl
    | succ a =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [pairIdx, Nat.add_sub_cancel, List.length_cons, Nat.add_sub_cancel]
      rw [show xs.length + 1 + pairIdx xs.length a b = (x :: xs).length + pairIdx xs.length a b
        by rw [List.length_cons], pairList_getD_cons_right]
      rw [ih (by omega) (by rw [List.length_cons] at hb; omega)]
      rfl

/-- The upper-triangular pair list contains `n*(n+1)/2` pairs, including its diagonal and including
the empty case. -/
theorem length_pairList (rows : List (ℤ × ℤ)) :
    (pairList rows).length = rows.length * (rows.length + 1) / 2 := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [length_pairList_cons, ih, List.length_cons]
    have h : (xs.length + 1) * (xs.length + 1 + 1) = 2 * (xs.length + 1) +
        xs.length * (xs.length + 1) := by ring
    rw [h, Nat.mul_add_div (by norm_num)]

/-- Every valid upper-triangular row pair has an index below the triangular pair count, so its two
encoded digits occur before the node flag. -/
theorem pairIdx_lt {n a b : ℕ} (hab : a ≤ b) (hb : b < n) : pairIdx n a b < n * (n + 1) / 2 := by
  induction a generalizing n b with
  | zero =>
    simp only [pairIdx]
    have : n ≤ n * (n + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    omega
  | succ a ih =>
    rw [pairIdx]
    have h := ih (n := n - 1) (b := b - 1) (by omega) (by omega)
    have h2 : (n - 1) * (n - 1 + 1) / 2 + n = n * (n + 1) / 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + m * (m + 1) := by ring
      rw [this, Nat.mul_add_div (by norm_num)]
      omega
    omega

/-! ### The model of a node -/

/-- The inputs of a node: the sector data `D` with group rows of coefficients `cwOf` and angular
rows `A0Of`, `A1Of`, node rows below `2 ^ (80 N)`, the entry rows of coefficients `Qc` (zero past
`601`) and the moment row of coefficients `μc` (zero past `1597`). -/
structure NodeInputs (D : GramData) (N : ℕ) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ) (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) : Prop where
  /-- The 80-bit node stride S and the 256-bit coefficient stride F have the same bit length. -/
  sf : 80 * D.S = 256 * D.F
  /-- The coefficient stride F is positive. -/
  f_pos : 0 < D.F
  /-- The coefficient stride F is strictly less than 100. -/
  f_lt : D.F < 100
  /-- The number of trial fields is at most the coefficient stride F. -/
  n_le : D.nFields ≤ D.F
  /-- The first node word fits in N slots of 80 bits. -/
  rows0 : row0 < 2 ^ (80 * N)
  /-- The second node word fits in N slots of 80 bits. -/
  rows1 : row1 < 2 ^ (80 * N)
  /-- Each listed group has the coefficient and angular rows of GroupRowsOk and has size below
  S. -/
  groups : ∀ gc ∈ D.groups, GroupRowsOk D.F N (cwOf gc.1) (A0Of gc.1) (A1Of gc.1) gc ∧
    gc.1.size < D.S
  /-- At most 128 mode groups contribute to the node. -/
  ngroups : D.groups.length ≤ 128
  /-- Each of the six compensation words packs exactly 601 signed 128-bit coefficients Qc. -/
  q_eq : ∀ s, q.get s = zPack 128 601 (Qc s)
  /-- For each of the six entries, coefficients Qc at indices below 601 lie in [-2^127, 2^127). -/
  q_fits : ∀ s, ZFits 128 601 (Qc s)
  /-- All six compensation coefficient sequences vanish at every index at least 601. -/
  q_supp : ∀ s x, 601 ≤ x → Qc s x = 0
  /-- The moment word is the signed 128-bit packing of the first 1597 coefficients μc. -/
  μ_eq : μ = zPack 128 1597 μc
  /-- Every integer moment coefficient μc x has absolute value at most 2^49. -/
  μ_le : ∀ x, |μc x| ≤ 2 ^ 49

/-- The rounded frame components of field `a` (`199` slots, grid `2 ^ (-56)`). -/
def psiModel (D : GramData) (row0 row1 : ℕ) (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ) (a : ℕ)
    (I : Fin 3) (q : ℕ) : ℤ :=
  if q < 199 then zShift 56 (psiCoeff D.groups D.F row0 row1 cwOf A0Of A1Of I a q) else 0

/-- The rounded parts of `M` (grid `2 ^ (-56)`). -/
def mModel (Qc : Fin 6 → ℕ → ℤ) (τ : Bool) (I J : Fin 3) (x : ℕ) : ℤ :=
  zShift 48 (mCoeff Qc I J τ x)

/-- The rational kernel rows (`397` slots, grid `2 ^ (-48)`). -/
def nModel (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (I J : Fin 3) (y : ℕ) : ℤ :=
  if y < 397 then nRatCoeff (mModel Qc) μc I J y else 0

/-- The kernel rows of the part multiplying `π / 2` (`397` slots, grid `2 ^ (-48)`). -/
def npModel (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) (y : ℕ) : ℤ :=
  if y < 397 then nPiCoeff (mModel Qc) I J y else 0

/-- The rows `h` and `h^π` of field `b` (`199` slots, grid `2 ^ (-48)`). -/
def hModel (nc : Fin 3 → Fin 3 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (I : Fin 3) (r : ℕ) : ℤ :=
  if r < 199 then hCoeff nc pc I r else 0

/-- The rational part and the part multiplying `π / 2` of the pairing of the fields `a`, `b` at a
node, from the models of its rows. -/
def pairModel (D : GramData) (row0 row1 : ℕ) (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ)
    (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (a b : ℕ) : ℤ × ℤ :=
  let pa := psiModel D row0 row1 cwOf A0Of A1Of a
  let pb := psiModel D row0 row1 cwOf A0Of A1Of b
  let vb := vCoeff (hModel (nModel Qc μc) pb) (hModel (npModel Qc) pb)
  (pairRat (uCoeff pa) vb, pairPi (uCoeff pa) vb)

/-! ### The parts of `gramNodeOut` -/

/-- The rounded parts of `M` of a node. -/
def nodeMR (q : Six) (τ : Bool) : Nine :=
  if τ then Nine.ofFun fun I J ↦ zRound 128 1201 48 (mPart q.get I J true)
  else Nine.ofFun fun I J ↦ zRound 128 1201 48 (mPart q.get I J false)

/-- The rows of the fields of a node. -/
def nodeFields (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) : List FieldRows :=
  (List.range D.nFields).map fun a ↦ fieldRows D.F a (gramPsiSums D row0 row1).1
    (Nine.ofFun (nRat (nodeMR q) μ)) (Nine.ofFun (nPi (nodeMR q)))

/-- The pairing rows of the fields of a node. -/
def nodeRows (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) : List (ℤ × ℤ) :=
  (nodeFields D q μ row0 row1).map fun f ↦ (uRow (tri f.psi), vRow (tri f.h) (tri f.hp))

/-- The guards of a node. -/
def nodeOk (D : GramData) (q : Six) (μ : ℤ) (row0 row1 ac gc : ℕ) : Bool :=
  zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    (nodeMR q false).all (zGuard 128 1201 63) && (nodeMR q true).all (zGuard 128 1201 63) &&
    (Nine.ofFun (nRat (nodeMR q) μ)).all (zGuard 128 397 56) &&
    (Nine.ofFun (nPi (nodeMR q))).all (zGuard 128 397 56) &&
    (gramPsiSums D row0 row1).2 && (nodeFields D q μ row0 row1).all FieldRows.ok &&
    entryL1Ok q gc && fieldL1Ok (nodeRows D q μ row0 row1) ac

/-- A node output consists of packed pair digits, one guard flag, and the field-norm data above that
flag. This decomposition holds even when a guard fails. -/
theorem gramNodeOut_eq_parts (D : GramData) (q : Six) (μ : ℤ) (row0 row1 ac gc : ℕ) :
    gramNodeOut D q μ row0 row1 ac gc =
      Nat.add (pairsPacked (nodeRows D q μ row0 row1)).1
        (Nat.shiftLeft (Nat.add (if nodeOk D q μ row0 row1 ac gc then 1 else 0)
          (Nat.shiftLeft (fieldNormsPacked (nodeFields D q μ row0 row1)) 128))
          (Nat.mul 128 (pairsPacked (nodeRows D q μ row0 row1)).2)) := by
  have hmr : (fun τ : Bool ↦ if τ then Nine.ofFun (fun I J ↦ zRound 128 1201 48
      (mPart q.get I J true)) else Nine.ofFun fun I J ↦ zRound 128 1201 48
        (mPart q.get I J false)) = nodeMR q := by
    funext τ; rfl
  unfold gramNodeOut
  simp only []
  rw [hmr]
  rfl

/-- For 597 forward coefficients bounded by `2^57` and 1,791 reverse coefficients bounded by `2^53`,
the extracted digits are the two exact convolution pairings biased by `2^127`. The bounds rule
out carries into either selected slot. -/
theorem pairEnc_eq {uc vc : ℕ → ℤ} (hu : ∀ x, |uc x| ≤ 2 ^ 57) (hv : ∀ x, |vc x| ≤ 2 ^ 53) :
    pairEnc (zPack 128 597 uc) (zPack 128 1791 vc) =
      ((pairRat uc vc + 2 ^ 127).toNat, (pairPi uc vc + 2 ^ 127).toNat) := by
  have hb : ∀ x, |zConv 597 1791 uc vc x| ≤ 2 ^ 120 := fun x ↦ by
    calc _ ≤ ((597 : ℕ) : ℤ) * (2 ^ 57 * 2 ^ 53) := abs_zConv_le' (by positivity)
          hu hv x
      _ ≤ 2 ^ 120 := by norm_num
  have hext : zPack 128 2387 (zConv 597 1791 uc vc) = zPack 128 2388 (zConv 597 1791 uc vc) :=
    (zPack_extend (by norm_num) fun x hx hx' ↦ zConv_eq_zero_of_le uc vc (by omega)).symm
  have hfit : ZFits 128 2388 (zConv 597 1791 uc vc) :=
    zFits_of_abs_le (g := 120) (by norm_num) fun x _ ↦ hb x
  unfold pairEnc
  simp only [Int.add_def, Int.mul_def]
  rw [zPack_mul' 128 597 1791, show (597 + 1791 - 1 : ℕ) = 2387 by rfl,
    hext, zPack_add_zBias (by norm_num) hfit, Int.toNat_natCast,
    slot_packed_eq (toNat_slots_lt (by norm_num) hfit), slot_packed_eq
      (toNat_slots_lt (by norm_num) hfit), ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  rfl

/-- The signed value of a biased slot. -/
theorem signedSlot_toNat {v : ℤ} (hv : |v| ≤ 2 ^ 126) (x k : ℕ) (hx : slot 128 k x =
    (v + 2 ^ 127).toNat) : signedSlot 128 k x = v := by
  unfold signedSlot
  rw [hx, slotBias_eq, Int.toNat_of_nonneg (by rw [abs_le] at hv; linarith [hv.1])]
  norm_num

/-- Products of two 601-slot entry rows vanish from position 1,201 onward, independently of any
support assumptions on the input functions outside their convolution windows. -/
theorem mCoeff_eq_zero {Qc : Fin 6 → ℕ → ℤ} {x : ℕ} (hx : 1201 ≤ x) (I J : Fin 3) (τ : Bool) :
    mCoeff Qc I J τ x = 0 := by
  unfold mCoeff
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs
  · rw [zConv_eq_zero_of_le _ _ (by omega), mul_zero]
  · rfl

/-- Rounding zero by a positive number of bits is exact, so zero extensions of coefficient rows
remain zero after rounding. -/
theorem zShift_zero {g : ℕ} (hg : 1 ≤ g) : zShift g 0 = 0 := by
  rw [zShift_eq, zero_add]
  exact Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- The conjunction over a packed three by three matrix is equivalent to the predicate holding at
every pair of finite component indices. -/
theorem Nine.all_iff (x : Nine) (p : ℤ → Bool) :
    x.all p = true ↔ ∀ I J, p (x.get I J) = true := by
  constructor
  · intro h I J
    simp only [Nine.all, Bool.and_eq_true] at h
    fin_cases I <;> fin_cases J <;> simp [Nine.get, h]
  · intro h
    have h' := fun I J ↦ h I J
    simp only [Nine.all, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h' 0 0, h' 0 1⟩, h' 0 2⟩, h' 1 0⟩, h' 1 1⟩, h' 1 2⟩, h' 2 0⟩, h' 2 1⟩, h' 2 2⟩

/-- Rounding from `2 ^ g` keeps a bound `2 ^ (k + g)` as `2 ^ k`. -/
theorem abs_zShift_le_pow {g k : ℕ} (hg : 1 ≤ g) {c : ℤ} (hc : |c| ≤ 2 ^ (k + g)) :
    |zShift g c| ≤ 2 ^ k := by
  rw [zShift_eq]
  rw [abs_le] at hc ⊢
  have hpos : (0 : ℤ) < 2 ^ g := by positivity
  have hkg : (2 : ℤ) ^ (k + g) = 2 ^ k * 2 ^ g := pow_add _ _ _
  have hhalf : (0 : ℤ) < 2 ^ (g - 1) := by positivity
  have hhalf' : (2 : ℤ) ^ (g - 1) < 2 ^ g := pow_lt_pow_right₀ (by norm_num) (by omega)
  constructor
  · have : (-2 ^ k : ℤ) * 2 ^ g ≤ c + 2 ^ (g - 1) := by rw [hkg] at hc; nlinarith [hc.1]
    calc (-2 ^ k : ℤ) = (-2 ^ k * 2 ^ g) / 2 ^ g := by rw [Int.mul_ediv_cancel _ hpos.ne']
      _ ≤ _ := Int.ediv_le_ediv hpos this
  · have : c + 2 ^ (g - 1) < (2 ^ k + 1) * 2 ^ g := by rw [hkg] at hc; nlinarith [hc.2]
    have := (Int.ediv_lt_iff_lt_mul hpos).mpr this
    omega

/-- Within the mapped range, defaulting list lookup recovers the value at the same natural index;
the default is irrelevant there. -/
theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {a : ℕ} (ha : a < n) :
    ((List.range n).map f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]

/-- Component 0 of a three-component row tuple is its first entry. -/
theorem tri_zero (x : ℤ × ℤ × ℤ) : tri x 0 = x.1 := rfl

/-- Component 1 of a three-component row tuple is its middle entry. -/
theorem tri_one (x : ℤ × ℤ × ℤ) : tri x 1 = x.2.1 := rfl

/-- Component 2 of a three-component row tuple is its last entry. -/
theorem tri_two (x : ℤ × ℤ × ℤ) : tri x 2 = x.2.2 := rfl

/-- A property of frame components follows from its radial, polar and azimuthal cases at indices 0,
1 and 2. -/
theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ I, P I := by
  intro I; fin_cases I
  · exact h0
  · exact h1
  · exact h2

/-- Slot `q` of the convolution of rows of `n ≤ q + 1` and more than `q` slots, as a sum over the
first row. -/
theorem zConv_eq_sum_fst {n m q : ℕ} (c d : ℕ → ℤ) (hn : n ≤ q + 1) (hq : q < m) :
    zConv n m c d q = ∑ i ∈ range n, c i * d (q - i) := by
  unfold zConv
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hcond : ∀ j, (i + j = q) ↔ (q - i = j) := fun j ↦ by omega
  simp only [hcond]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]

/-- The rational pairing is the coefficient at position 596 of the 597 by 1,791 convolution, where
the three forward and reverse component blocks align. -/
theorem pairRat_def (uc vc : ℕ → ℤ) : pairRat uc vc = zConv 597 1791 uc vc 596 := rfl

/-- The pairing multiplying `π/2` is the coefficient at position 1,790 of the same convolution,
aligning the forward rows with the upper reverse blocks. -/
theorem pairPi_def (uc vc : ℕ → ℤ) : pairPi uc vc = zConv 597 1791 uc vc 1790 := rfl

/-- Concatenating three field components into the forward coefficient row preserves a common
pointwise magnitude bound, including indices beyond the nominal packing window. -/
theorem abs_uCoeff_le {pc : Fin 3 → ℕ → ℤ} {B : ℤ} (h : ∀ I x, |pc I x| ≤ B) (x : ℕ) :
    |uCoeff pc x| ≤ B := by
  unfold uCoeff; split_ifs
  · exact h _ _
  · exact h _ _
  · exact h _ _

/-- The reverse rational and `π/2` coefficient blocks preserve their common nonnegative magnitude
bound; the separating zero block also satisfies it. -/
theorem abs_vCoeff_le {hc hpc : Fin 3 → ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∀ I x, |hc I x| ≤ B)
    (hp : ∀ I x, |hpc I x| ≤ B) (x : ℕ) : |vCoeff hc hpc x| ≤ B := by
  unfold vCoeff; split_ifs
  · exact h _ _
  · exact h _ _
  · exact h _ _
  · simpa using hB
  · exact hp _ _
  · exact hp _ _
  · exact hp _ _

/-! ### From the guards to the model -/

section Guards

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- Given exact input packings and support, successful 56-bit entry guards bound all coefficient
magnitudes by `2^55`. Outside the 601-slot window the support condition supplies zero. -/
theorem abs_Qc_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hg : ∀ s, zGuard 128 601 56 (q.get s) = true) (s : Fin 6) (x : ℕ) : |Qc s x| ≤ 2 ^ 55 := by
  by_cases hx : x < 601
  · have h := hg s
    rw [hin.q_eq s] at h
    exact abs_le_of_zGuard (hin.q_fits s) h hx
  · rw [hin.q_supp s x (by omega)]; simp

/-- Under the entry magnitude bound, each rounded matrix-product row is exactly the signed
1,201-slot packing of its 56-bit model coefficients. -/
theorem nodeMR_get (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (τ : Bool) (I J : Fin 3) :
    (nodeMR q τ).get I J = zPack 128 1201 (mModel Qc τ I J) := by
  cases τ <;> simp only [nodeMR, Bool.false_eq_true, ↓reduceIte, Nine.get_ofFun] <;>
    exact mRound_eq hin.q_eq hQ I J _

/-- The 63-bit guards on the rounded matrix rows sharpen their magnitude bound to `2^62`, including
the zero extension beyond slot 1,200. -/
theorem abs_mModel_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55)
    (hg : ∀ τ I J, zGuard 128 1201 63 ((nodeMR q τ).get I J) = true) (τ : Bool) (I J : Fin 3)
    (x : ℕ) : |mModel Qc τ I J x| ≤ 2 ^ 62 := by
  by_cases hx : x < 1201
  · have h := hg τ I J
    rw [nodeMR_get hin hQ] at h
    have hfit : ZFits 128 1201 (mModel Qc τ I J) := zFits_of_abs_le (g := 73) (by norm_num)
      fun y _ ↦ abs_zShift_le_pow (k := 73) (by norm_num) (by
        have := abs_mCoeff_le hQ I J τ y
        exact this.trans (by norm_num))
    exact abs_le_of_zGuard hfit h hx
  · rw [mModel, mCoeff_eq_zero (by omega), zShift_zero (by norm_num)]; simp

/-- With valid node inputs and bounded entry products, each rational kernel row is the signed
397-slot packing of the moment-contraction model. -/
theorem nRat_get (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hmt : ∀ τ I J x, |mModel Qc τ I J x| ≤ 2 ^ 62)
    (I J : Fin 3) :
    (Nine.ofFun (nRat (nodeMR q) μ)).get I J = zPack 128 397 (nModel Qc μc I J) := by
  rw [Nine.get_ofFun, nRat_eq (nodeMR_get hin hQ) hmt hin.μ_eq hin.μ_le I J]
  exact zPack_congr fun y hy ↦ by rw [nModel, ite_eq_left hy]

/-- With valid node inputs and bounded entry products, each kernel row multiplying `π/2` is the
signed 397-slot packing of the two-coefficient-difference model. -/
theorem nPi_get (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hmt : ∀ τ I J x, |mModel Qc τ I J x| ≤ 2 ^ 62)
    (I J : Fin 3) :
    (Nine.ofFun (nPi (nodeMR q))).get I J = zPack 128 397 (npModel Qc I J) := by
  rw [Nine.get_ofFun, nPi_eq (nodeMR_get hin hQ) hmt I J]
  exact zPack_congr fun y hy ↦ by rw [npModel, ite_eq_left hy]

/-- Successful 56-bit guards bound rational kernel-model numerators by `2^55`, using a preliminary
bound to justify the signed slot interpretation before applying the guard. -/
theorem abs_nModel_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hmt : ∀ τ I J x, |mModel Qc τ I J x| ≤ 2 ^ 62)
    (hg : ∀ I J, zGuard 128 397 56 ((Nine.ofFun (nRat (nodeMR q) μ)).get I J) = true)
    (I J : Fin 3) (y : ℕ) : |nModel Qc μc I J y| ≤ 2 ^ 55 := by
  by_cases hy : y < 397
  · have h := hg I J
    rw [nRat_get hin hQ hmt] at h
    have hfit : ZFits 128 397 (nModel Qc μc I J) := zFits_of_abs_le (g := 66) (by norm_num)
      fun z _ ↦ by
        unfold nModel
        split_ifs
        · refine abs_zShift_le_pow (k := 66) (by norm_num) ?_
          rw [abs_mul, abs_tripleSign, one_mul]
          calc _ ≤ ((1201 : ℕ) : ℤ) * (2 ^ 62 * 2 ^ 49) :=
                abs_zConv_le' (by positivity) (hmt _ I J) hin.μ_le _
            _ ≤ 2 ^ (66 + 56) := by norm_num
    exact abs_le_of_zGuard hfit h hy
  · rw [nModel, ite_eq_right hy]; simp

/-- Successful 56-bit guards bound the `π/2` kernel-model numerators by `2^55`, with zero values
outside the 397-slot model window. -/
theorem abs_npModel_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hmt : ∀ τ I J x, |mModel Qc τ I J x| ≤ 2 ^ 62)
    (hg : ∀ I J, zGuard 128 397 56 ((Nine.ofFun (nPi (nodeMR q))).get I J) = true)
    (I J : Fin 3) (y : ℕ) : |npModel Qc I J y| ≤ 2 ^ 55 := by
  by_cases hy : y < 397
  · have h := hg I J
    rw [nPi_get hin hQ hmt] at h
    have hfit : ZFits 128 397 (npModel Qc I J) := zFits_of_abs_le (g := 56) (by norm_num)
      fun z _ ↦ by
        unfold npModel
        split_ifs
        · refine abs_zShift_le_pow (k := 56) (by norm_num) ?_
          rw [abs_mul, abs_tripleSign, one_mul]
          calc _ ≤ |mModel Qc (!ratType I J) I J (403 + z)| +
                |mModel Qc (!ratType I J) I J (401 + z)| := abs_sub _ _
            _ ≤ 2 ^ 62 + 2 ^ 62 := add_le_add (hmt _ _ _ _) (hmt _ _ _ _)
            _ ≤ 2 ^ (56 + 8) := by norm_num
    exact abs_le_of_zGuard hfit h hy
  · rw [npModel, ite_eq_right hy]; simp

/-- The three accumulated group sums are signed packings of the unrounded field-row coefficients.
The stride identity separates field positions from the 199-slot angular windows. -/
theorem psiSums_eq (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc) :
    (gramPsiSums D row0 row1).1 =
      (zPack 128 (200 * D.F + 199) (psiRowCoeff D.groups D.F row0 row1 cwOf A0Of A1Of 0),
        zPack 128 (200 * D.F + 199) (psiRowCoeff D.groups D.F row0 row1 cwOf A0Of A1Of 1),
        zPack 128 (200 * D.F + 199) (psiRowCoeff D.groups D.F row0 row1 cwOf A0Of A1Of 2)) := by
  unfold gramPsiSums
  rw [foldl_psiStep hin.sf hin.f_pos hin.f_lt hin.rows0 hin.rows1 D.groups hin.groups]
  simp

/-- For every field position below the stride, successful group guards bound each unrounded
component coefficient by `2^123`. At most 128 groups contribute, each bounded by `2^116`. -/
theorem abs_psiCoeff_node_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hg : (gramPsiSums D row0 row1).2 = true) (I : Fin 3) {a : ℕ} (ha : a < D.F) (x : ℕ) :
    |psiCoeff D.groups D.F row0 row1 cwOf A0Of A1Of I a x| ≤ 2 ^ 123 := by
  have hgu := (foldl_psiStep_guard (D := D) (row0 := row0) (row1 := row1) D.groups _ hg).2
  have h := abs_psiCoeff_le (F := D.F) (row0 := row0) (row1 := row1) (cwOf := cwOf)
    (A0Of := A0Of) (A1Of := A1Of) (a := a) D.groups (fun gc hgc ↦ ⟨
      abs_uRound_le_of_guard hin.sf hin.rows0 (hin.groups gc hgc).1
        (hin.groups gc hgc).2 (hgu gc hgc).1 ha,
      fun hk ↦ abs_uRound_le_of_guard hin.sf hin.rows1 (hin.groups gc hgc).1
        (hin.groups gc hgc).2 ((hgu gc hgc).2 hk) ha⟩)
    (fun gc hgc q ↦ ⟨(hin.groups gc hgc).1.a0_le q, (hin.groups gc hgc).1.a1_le q⟩) I x
  calc _ ≤ (D.groups.length : ℤ) * 2 ^ 116 := h
    _ ≤ 128 * 2 ^ 116 := by gcongr; exact_mod_cast hin.ngroups
    _ = 2 ^ 123 := by norm_num

/-- Extracting a valid field position from the guarded group sums gives its signed 199-slot model
row, rounded from 112 to 56 fractional bits. -/
theorem fieldRow_node_eq (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ} (ha : a < D.F) (I : Fin 3) :
    fieldRow D.F a (tri (gramPsiSums D row0 row1).1 I) =
      zPack 128 199 (psiModel D row0 row1 cwOf A0Of A1Of a I) := by
  have hI : tri (gramPsiSums D row0 row1).1 I =
      zPack 128 (200 * D.F + 199) (psiRowCoeff D.groups D.F row0 row1 cwOf A0Of A1Of I) := by
    rw [psiSums_eq hin]
    fin_cases I <;> rfl
  rw [hI, fieldRow_eq ha rfl
    (fun b hb x ↦ (abs_psiCoeff_node_le hin hg I hb x).trans (by norm_num))]
  exact zPack_congr fun x hx ↦ by rw [psiModel, ite_eq_left hx]

/-- The empty rows of a field. -/
def FieldRows.zero : FieldRows := ⟨(0, 0, 0), (0, 0, 0), (0, 0, 0)⟩

/-- Before the final field guard, the group-sum bound gives rounded field-model numerators of
magnitude at most `2^67`. This preliminary estimate justifies signed decoding. -/
theorem abs_psiModel_pre_le (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ} (ha : a < D.F) (I : Fin 3) (x : ℕ) :
    |psiModel D row0 row1 cwOf A0Of A1Of a I x| ≤ 2 ^ 67 := by
  unfold psiModel
  split_ifs
  · exact abs_zShift_le_pow (by norm_num) ((abs_psiCoeff_node_le hin hg I ha x).trans (by norm_num))
  · simp

/-- Contracting three 397-slot matrix rows bounded by `2^55` with field coefficients bounded by
`2^57`, then rounding by 56 bits, gives the preliminary bound `2^67`. -/
theorem abs_hCoeff_le {nc : Fin 3 → Fin 3 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hnc : ∀ I J x, |nc I J x| ≤ 2 ^ 55) (hpc : ∀ J x, |pc J x| ≤ 2 ^ 57) (I : Fin 3)
    (r : ℕ) : |hCoeff nc pc I r| ≤ 2 ^ 67 := by
  unfold hCoeff
  refine abs_zShift_le_pow (by norm_num) ?_
  rw [Fin.sum_univ_three]
  have hJ : ∀ J, |zConv 397 199 (nc I J) (pc J) (198 + r)| ≤ 397 * (2 ^ 55 * 2 ^ 57) := fun J ↦
    abs_zConv_le' (by positivity) (hnc I J) (hpc J) _
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hJ 0) (hJ 1)) (hJ 2)).trans ?_
  norm_num

/-- The rows of field `a` at a node. -/
theorem fieldRows_node (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hmt : ∀ τ I J x, |mModel Qc τ I J x| ≤ 2 ^ 62)
    (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ} (ha : a < D.F)
    (hok : (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
      (Nine.ofFun (nPi (nodeMR q)))).ok = true)
    (hN : ∀ I J y, |nModel Qc μc I J y| ≤ 2 ^ 55) (hNp : ∀ I J y, |npModel Qc I J y| ≤ 2 ^ 55) :
    let pa := psiModel D row0 row1 cwOf A0Of A1Of a
    (∀ I x, |pa I x| ≤ 2 ^ 57) ∧
    (∀ I x, |hModel (nModel Qc μc) pa I x| ≤ 2 ^ 53) ∧
    (∀ I x, |hModel (npModel Qc) pa I x| ≤ 2 ^ 53) ∧
    uRow (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
      (Nine.ofFun (nPi (nodeMR q)))).psi) = zPack 128 597 (uCoeff pa) ∧
    vRow (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
        (Nine.ofFun (nPi (nodeMR q)))).h)
      (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
        (Nine.ofFun (nPi (nodeMR q)))).hp) =
      zPack 128 1791 (vCoeff (hModel (nModel Qc μc) pa) (hModel (npModel Qc) pa)) := by
  intro pa
  set sums := (gramPsiSums D row0 row1).1
  have hp : ∀ J, fieldRow D.F a (tri sums J) = zPack 128 199 (pa J) :=
    fun J ↦ fieldRow_node_eq hin hg ha J
  set p0 := fieldRow D.F a sums.1
  set p1 := fieldRow D.F a sums.2.1
  set p2 := fieldRow D.F a sums.2.2
  have hp0 : p0 = zPack 128 199 (pa 0) := by rw [← hp 0, tri_zero]
  have hp1 : p1 = zPack 128 199 (pa 1) := by rw [← hp 1, tri_one]
  have hp2 : p2 = zPack 128 199 (pa 2) := by rw [← hp 2, tri_two]
  have hpsi : ∀ J, tri (p0, p1, p2) J = zPack 128 199 (pa J) :=
    fin3_cases (by rw [tri_zero]; exact hp0) (by rw [tri_one]; exact hp1)
      (by rw [tri_two]; exact hp2)
  simp only [fieldRows, FieldRows.ok, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hg2⟩, hh0⟩, hh1⟩, hh2⟩, hq0⟩, hq1⟩, hq2⟩ := hok
  have hfitP : ∀ J, ZFits 128 199 (pa J) := fun J ↦
    zFits_of_abs_le (g := 67) (by norm_num) fun x _ ↦ abs_psiModel_pre_le hin hg ha J x
  have hgP : ∀ J, zGuard 128 199 58 (zPack 128 199 (pa J)) = true :=
    fin3_cases (by rw [← hp0]; exact hg0) (by rw [← hp1]; exact hg1) (by rw [← hp2]; exact hg2)
  have hpb : ∀ J x, |pa J x| ≤ 2 ^ 57 := fun J x ↦ by
    by_cases hx : x < 199
    · exact abs_le_of_zGuard (hfitP J) (hgP J) hx
    · simp only [pa, psiModel, ite_eq_right hx, abs_zero]; positivity
  have hNg : ∀ I J, (Nine.ofFun (nRat (nodeMR q) μ)).get I J = zPack 128 397 (nModel Qc μc I J) :=
    nRat_get hin hQ hmt
  have hNpg : ∀ I J, (Nine.ofFun (nPi (nodeMR q))).get I J = zPack 128 397 (npModel Qc I J) :=
    nPi_get hin hQ hmt
  have hrow : ∀ I, hRow (Nine.ofFun (nRat (nodeMR q) μ)) (tri (p0, p1, p2)) I =
      zPack 128 199 (hModel (nModel Qc μc) pa I) := fun I ↦ by
    rw [hRow_eq hNg (fun I J y ↦ (hN I J y).trans (by norm_num)) hpsi hpb I]
    exact zPack_congr fun r hr ↦ by rw [hModel, ite_eq_left hr]
  have hrowp : ∀ I, hRow (Nine.ofFun (nPi (nodeMR q))) (tri (p0, p1, p2)) I =
      zPack 128 199 (hModel (npModel Qc) pa I) := fun I ↦ by
    rw [hRow_eq hNpg hNp hpsi hpb I]
    exact zPack_congr fun r hr ↦ by rw [hModel, ite_eq_left hr]
  have hfitH : ∀ nc : Fin 3 → Fin 3 → ℕ → ℤ, (∀ I J x, |nc I J x| ≤ 2 ^ 55) →
      ∀ I, ZFits 128 199 (hModel nc pa I) := fun nc hnc I ↦
    zFits_of_abs_le (g := 67) (by norm_num) fun x _ ↦ by
      unfold hModel; split_ifs
      exact abs_hCoeff_le hnc hpb I x
  have hhb : ∀ nc : Fin 3 → Fin 3 → ℕ → ℤ, (∀ I J x, |nc I J x| ≤ 2 ^ 55) →
      (∀ I, zGuard 128 199 54 (zPack 128 199 (hModel nc pa I)) = true) →
      ∀ I x, |hModel nc pa I x| ≤ 2 ^ 53 := fun nc hnc hgd I x ↦ by
    by_cases hx : x < 199
    · exact abs_le_of_zGuard (hfitH nc hnc I) (hgd I) hx
    · simp only [hModel, ite_eq_right hx, abs_zero]; positivity
  have hN55 : ∀ I J x, |nModel Qc μc I J x| ≤ 2 ^ 55 := fun I J x ↦ (hN I J x).trans (by norm_num)
  have hgH : ∀ I, zGuard 128 199 54 (zPack 128 199 (hModel (nModel Qc μc) pa I)) = true :=
    fin3_cases (by rw [← hrow 0]; exact hh0) (by rw [← hrow 1]; exact hh1)
      (by rw [← hrow 2]; exact hh2)
  have hgHp : ∀ I, zGuard 128 199 54 (zPack 128 199 (hModel (npModel Qc) pa I)) = true :=
    fin3_cases (by rw [← hrowp 0]; exact hq0) (by rw [← hrowp 1]; exact hq1)
      (by rw [← hrowp 2]; exact hq2)
  have htH : ∀ J, tri (hRow (Nine.ofFun (nRat (nodeMR q) μ)) (tri (p0, p1, p2)) 0,
      hRow (Nine.ofFun (nRat (nodeMR q) μ)) (tri (p0, p1, p2)) 1,
      hRow (Nine.ofFun (nRat (nodeMR q) μ)) (tri (p0, p1, p2)) 2) J =
      zPack 128 199 (hModel (nModel Qc μc) pa J) :=
    fin3_cases (by rw [tri_zero]; exact hrow 0) (by rw [tri_one]; exact hrow 1)
      (by rw [tri_two]; exact hrow 2)
  have htHp : ∀ J, tri (hRow (Nine.ofFun (nPi (nodeMR q))) (tri (p0, p1, p2)) 0,
      hRow (Nine.ofFun (nPi (nodeMR q))) (tri (p0, p1, p2)) 1,
      hRow (Nine.ofFun (nPi (nodeMR q))) (tri (p0, p1, p2)) 2) J =
      zPack 128 199 (hModel (npModel Qc) pa J) :=
    fin3_cases (by rw [tri_zero]; exact hrowp 0) (by rw [tri_one]; exact hrowp 1)
      (by rw [tri_two]; exact hrowp 2)
  exact ⟨hpb, hhb _ hN55 hgH, hhb _ hNp hgHp, uRow_eq hpsi, vRow_eq htH htHp⟩

/-- A valid field index selects the field rows built from the common group sums and the rational and
`π/2` kernel matrices; the zero default is unused. -/
theorem nodeFields_getD (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) {a : ℕ}
    (ha : a < D.nFields) :
    (nodeFields D q μ row0 row1).getD a FieldRows.zero =
      fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
        (Nine.ofFun (nPi (nodeMR q))) :=
  getD_map_range _ _ _ ha

/-- A valid field index selects the forward field packing and the combined reverse contracted
packing used in node pair multiplication. -/
theorem nodeRows_getD (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) {a : ℕ}
    (ha : a < D.nFields) :
    (nodeRows D q μ row0 row1).getD a (0, 0) =
      (uRow (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
          (Nine.ofFun (nPi (nodeMR q)))).psi),
        vRow (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
          (Nine.ofFun (nPi (nodeMR q)))).h)
          (tri (fieldRows D.F a (gramPsiSums D row0 row1).1 (Nine.ofFun (nRat (nodeMR q) μ))
            (Nine.ofFun (nPi (nodeMR q)))).hp)) := by
  unfold nodeRows
  rw [List.getD_eq_getElem _ _ (by simpa [nodeFields] using ha), List.getElem_map]
  have h := nodeFields_getD D q μ row0 row1 ha
  rw [List.getD_eq_getElem _ _ (by simpa [nodeFields] using ha)] at h
  rw [h]

/-- A node has exactly one forward/reverse row pair per field, regardless of guards, coefficient
values or the number of mode groups. -/
theorem length_nodeRows (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) :
    (nodeRows D q μ row0 row1).length = D.nFields := by
  simp [nodeRows, nodeFields]

attribute [local irreducible] pairRat pairPi zConv in
/-- **The pairings of a node.** When the flag slot of `gramNodeOut` is `1`, its slots
`2 pairIdx n a b` and `2 pairIdx n a b + 1` hold the two parts of `pairModel` for every pair
`a ≤ b < n` of the fields. -/
theorem gramNodeOut_pair {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 ac gc : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hflag : slot 128 (D.nFields * (D.nFields + 1)) (gramNodeOut D q μ row0 row1 ac gc) = 1)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields) :
    signedSlot 128 (2 * pairIdx D.nFields a b) (gramNodeOut D q μ row0 row1 ac gc) =
        (pairModel D row0 row1 cwOf A0Of A1Of Qc μc a b).1 ∧
      signedSlot 128 (2 * pairIdx D.nFields a b + 1) (gramNodeOut D q μ row0 row1 ac gc) =
        (pairModel D row0 row1 cwOf A0Of A1Of Qc μc a b).2 := by
  rw [gramNodeOut_eq_parts] at hflag ⊢
  set rows := nodeRows D q μ row0 row1 with hrows
  have hlen : rows.length = D.nFields := length_nodeRows D q μ row0 row1
  have hP2 : (pairsPacked rows).2 = D.nFields * (D.nFields + 1) := by
    rw [pairsPacked_eq, length_pairList, hlen]
    have : D.nFields * (D.nFields + 1) % 2 = 0 := by
      rcases Nat.even_or_odd D.nFields with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega
    simp only
    omega
  have hok : nodeOk D q μ row0 row1 ac gc = true := by
    have h := slot_flag (pairsPacked rows) (pairsPacked_lt rows) (nodeOk D q μ row0 row1 ac gc)
      (fieldNormsPacked (nodeFields D q μ row0 row1))
    rw [← hP2, h] at hflag
    by_contra hne
    rw [ite_eq_right hne] at hflag
    exact absurd hflag (by norm_num)
  simp only [nodeOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hm0⟩, hm1⟩, hNg⟩, hNpg⟩, hsums⟩,
    hfields⟩, -⟩, -⟩ := hok
  have hQg : ∀ s, zGuard 128 601 56 (q.get s) = true := fun s ↦ by
    fin_cases s
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
  have hQ := abs_Qc_le hin hQg
  have hmg : ∀ τ I J, zGuard 128 1201 63 ((nodeMR q τ).get I J) = true := fun τ ↦ by
    cases τ
    · exact (Nine.all_iff _ _).mp hm0
    · exact (Nine.all_iff _ _).mp hm1
  have hmt := abs_mModel_le hin hQ hmg
  have hN := abs_nModel_le hin hQ hmt ((Nine.all_iff _ _).mp hNg)
  have hNp := abs_npModel_le hin hQ hmt ((Nine.all_iff _ _).mp hNpg)
  have hfa : ∀ c < D.nFields, (fieldRows D.F c (gramPsiSums D row0 row1).1
      (Nine.ofFun (nRat (nodeMR q) μ)) (Nine.ofFun (nPi (nodeMR q)))).ok = true := fun c hc ↦ by
    rw [← nodeFields_getD D q μ row0 row1 hc]
    rw [List.getD_eq_getElem _ _ (by simpa [nodeFields] using hc)]
    exact List.all_eq_true.mp hfields _ (List.getElem_mem _)
  have hj0 : 2 * pairIdx D.nFields a b < (pairsPacked rows).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hj1 : 2 * pairIdx D.nFields a b + 1 < (pairsPacked rows).2 := by
    rw [hP2]; have := pairIdx_lt hab hb; omega
  have hlenP : 2 * (pairList rows).length = (pairsPacked rows).2 := by
    rw [pairsPacked_eq]
  have hFa := fieldRows_node hin hQ hmt hsums (lt_of_le_of_lt hab hb |>.trans_le hin.n_le)
    (hfa a (by omega)) hN hNp
  have hFb := fieldRows_node hin hQ hmt hsums (hb.trans_le hin.n_le) (hfa b hb) hN hNp
  simp only at hFa hFb
  set uc := uCoeff (psiModel D row0 row1 cwOf A0Of A1Of a) with huc
  set vc := vCoeff (hModel (nModel Qc μc) (psiModel D row0 row1 cwOf A0Of A1Of b))
    (hModel (npModel Qc) (psiModel D row0 row1 cwOf A0Of A1Of b)) with hvc
  have hu : ∀ x, |uc x| ≤ 2 ^ 57 := abs_uCoeff_le hFa.1
  have hvv : ∀ x, |vc x| ≤ 2 ^ 53 := abs_vCoeff_le (by positivity) hFb.2.1 hFb.2.2.1
  have hR : |pairRat uc vc| ≤ 2 ^ 126 := by
    rw [pairRat_def]
    exact (abs_zConv_le' (n := 597) (m := 1791) (by positivity) hu hvv 596).trans
      (by norm_num)
  have hPi : |pairPi uc vc| ≤ 2 ^ 126 := by
    rw [pairPi_def]
    exact (abs_zConv_le' (n := 597) (m := 1791) (by positivity) hu hvv 1790).trans
      (by norm_num)
  have henc := pairEnc_eq hu hvv
  have hpair := pairList_getD_pairIdx rows hab (by rw [hlen]; exact hb)
  rw [hlen, nodeRows_getD D q μ row0 row1 (by omega), nodeRows_getD D q μ row0 row1 hb,
    hFa.2.2.2.1, hFa.2.2.2.2, hFb.2.2.2.1, hFb.2.2.2.2] at hpair
  have hread : ∀ j, j < (pairsPacked rows).2 → slot 128 j (Nat.add (pairsPacked rows).1
      (Nat.shiftLeft (Nat.add (if nodeOk D q μ row0 row1 ac gc = true then 1 else 0)
        (Nat.shiftLeft (fieldNormsPacked (nodeFields D q μ row0 row1)) 128))
        (Nat.mul 128 (pairsPacked rows).2))) = slot 128 j (pairsPacked rows).1 :=
    fun j hj ↦ slot_below_flag _ (pairsPacked_lt rows) _ hj
  have hlt : ∀ j < 2 * (pairList rows).length, (if j % 2 = 0 then (pairEnc ((pairList
      rows).getD (j / 2) default).1.1 ((pairList rows).getD (j / 2) default).2.2).1 else
      (pairEnc ((pairList rows).getD (j / 2) default).1.1
        ((pairList rows).getD (j / 2) default).2.2).2) < 2 ^ 128 := fun j _ ↦ by
    split_ifs <;> exact slot_lt _ _ _
  have hpacked := pairsPacked_eq rows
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
    rw [hread _ hj0, hpacked, slot_packed_eq hlt, ite_eq_left hj0', ite_eq_left hm0, hd0, hpair,
      henc]
  · refine signedSlot_toNat hPi _ _ ?_
    rw [hread _ hj1, hpacked, slot_packed_eq hlt, ite_eq_left hj1', ite_eq_right hm1, hd1, hpair,
      henc]

/-- **The sums of absolute values at a node.** When the flag slot of `gramNodeOut` is `1`, every
entry row has `∑_x |P_s(x)| ≤ gc` and every field `∑_x |uCoeff ψ^a x| ≤ ac`. -/
theorem gramNodeOut_l1 {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 ac gc : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hflag : slot 128 (D.nFields * (D.nFields + 1)) (gramNodeOut D q μ row0 row1 ac gc) = 1) :
    (∀ s, ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ)) ∧
      ∀ a < D.nFields,
        ∑ x ∈ range 597, |uCoeff (psiModel D row0 row1 cwOf A0Of A1Of a) x| ≤ (ac : ℤ) := by
  rw [gramNodeOut_eq_parts] at hflag
  set rows := nodeRows D q μ row0 row1 with hrows
  have hlen : rows.length = D.nFields := length_nodeRows D q μ row0 row1
  have hP2 : (pairsPacked rows).2 = D.nFields * (D.nFields + 1) := by
    rw [pairsPacked_eq, length_pairList, hlen]
    have : D.nFields * (D.nFields + 1) % 2 = 0 := by
      rcases Nat.even_or_odd D.nFields with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega
    simp only
    omega
  have hok : nodeOk D q μ row0 row1 ac gc = true := by
    have h := slot_flag (pairsPacked rows) (pairsPacked_lt rows) (nodeOk D q μ row0 row1 ac gc)
      (fieldNormsPacked (nodeFields D q μ row0 row1))
    rw [← hP2, h] at hflag
    by_contra hne
    rw [ite_eq_right hne] at hflag
    exact absurd hflag (by norm_num)
  simp only [nodeOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hm0⟩, hm1⟩, hNg⟩, hNpg⟩, hsums⟩,
    hfields⟩, hel⟩, hfl⟩ := hok
  have hQg : ∀ s, zGuard 128 601 56 (q.get s) = true := fun s ↦ by
    fin_cases s
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
  have hQ := abs_Qc_le hin hQg
  refine ⟨fun s ↦ ?_, fun a ha ↦ ?_⟩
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
  · have hmg : ∀ τ I J, zGuard 128 1201 63 ((nodeMR q τ).get I J) = true := fun τ ↦ by
      cases τ
      · exact (Nine.all_iff _ _).mp hm0
      · exact (Nine.all_iff _ _).mp hm1
    have hmt := abs_mModel_le hin hQ hmg
    have hN := abs_nModel_le hin hQ hmt ((Nine.all_iff _ _).mp hNg)
    have hNp := abs_npModel_le hin hQ hmt ((Nine.all_iff _ _).mp hNpg)
    have hfa : (fieldRows D.F a (gramPsiSums D row0 row1).1
        (Nine.ofFun (nRat (nodeMR q) μ)) (Nine.ofFun (nPi (nodeMR q)))).ok = true := by
      rw [← nodeFields_getD D q μ row0 row1 ha]
      rw [List.getD_eq_getElem _ _ (by simpa [nodeFields] using ha)]
      exact List.all_eq_true.mp hfields _ (List.getElem_mem _)
    have hFa := fieldRows_node hin hQ hmt hsums (ha.trans_le hin.n_le) hfa hN hNp
    simp only at hFa
    have hrow := nodeRows_getD D q μ row0 row1 ha
    have hmem : (rows.getD a (0, 0)) ∈ rows := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ha)]
      exact List.getElem_mem _
    have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hfl _ hmem)
    rw [hrow, hFa.2.2.2.1] at hle
    dsimp only at hle
    rw [← zAbsSum_zPack (W := 128) (n := 597) (g := 57) (by norm_num)
      (fun x _ ↦ abs_uCoeff_le hFa.1 x) (by norm_num)]
    exact Nat.cast_le.mpr hle

end Guards

end NavierStokes.Nonuniqueness.Ball
