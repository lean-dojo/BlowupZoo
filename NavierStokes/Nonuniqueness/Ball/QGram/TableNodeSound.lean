/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableModel

/-!
# The output of a node of the table kernel

The stages of `QGram/TableKernel` as signed packed rows of the coefficients of
`QGram/TableModel`: the parts of `∑_I P_iI ψ_I` (`qPart_eq`), the rows `w` (`wRow_eq`), the
moment-weighted rows (`tgRow_eq`), the difference rows (`tdRow_eq`) and the pairing rows
(`tuRow_eq`, `tvRow_eq`, with coefficients `tuCoeff` and `tvCoeff`). The two parts of the pairing
of two fields are the coefficients `4793` and `14381` of the product of their pairing rows
(`zConv_tablePairRat`, `zConv_tablePairPi`), which `tablePairSlots` holds, biased by `2 ^ 127`.

At a node, the flag slot of `tableNodeOut` is the conjunction of its guards
(`tableNodeOut_ok`). When it is `1`, the slots of every pair `a ≤ b` of the fields hold the two
parts of the pairing of their rows `w` (`tableNodeOut_pair`), and the rows, their entries and
the sums of absolute values satisfy the bounds of the guards (`tableNodeOut_bounds`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-! ### The rows `w` -/

/-- The selected part of a matrix-field product is the signed 799-slot packing of its three matching
entry-field convolutions. This identity is polynomial and requires no magnitude guards. -/
theorem qPart_eq {q : Six} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q.get s = zPack 128 601 (Qc s))
    {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ} (hpsi : ∀ I, psi I = zPack 128 199 (pc I))
    (i : Fin 3) (τ : Bool) : qPart q psi i τ = zPack 128 799 (qPartCoeff Qc pc i τ) := by
  have hterm : ∀ I : Fin 3, (if (entryIsSin (compensationSlot i I) != compIsSin I) = τ then
      zSigned (entryIsSin (compensationSlot i I)) (compIsSin I)
        (Int.mul (q.get (compensationSlot i I)) (psi I)) else 0) =
      zPack 128 799 fun x ↦ if (entryIsSin (compensationSlot i I) != compIsSin I) = τ then
        zSign (entryIsSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x
      else 0 := fun I ↦ by
    split_ifs
    · rw [zSigned_eq, Int.mul_def, hq, hpsi, zPack_mul' 128 601 199,
        show (601 + 199 - 1 : ℕ) = 799 from rfl, zPack_smul]
    · simp
  unfold qPart
  simp only [Int.add_def]
  rw [hterm 0, hterm 1, hterm 2, zPack_add, zPack_add]
  refine zPack_congr fun x _ ↦ ?_
  simp only [qPartCoeff, Fin.sum_univ_three]

/-- Entry coefficients bounded by `2^55` and field coefficients bounded by `2^57` give the
preliminary bound `2^123` for each selected product coefficient. -/
theorem abs_qPartCoeff_le {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) (i : Fin 3) (τ : Bool)
    (x : ℕ) : |qPartCoeff Qc pc i τ x| ≤ 2 ^ 123 := by
  unfold qPartCoeff
  rw [Fin.sum_univ_three]
  have hterm : ∀ I : Fin 3, |(if (entryIsSin (compensationSlot i I) != compIsSin I) = τ then
      zSign (entryIsSin (compensationSlot i I)) (compIsSin I) *
        zConv 601 199 (Qc (compensationSlot i I)) (pc I) x else 0)| ≤
      601 * (2 ^ 55 * 2 ^ 57) := fun I ↦ by
    split_ifs
    · rw [abs_mul, abs_zSign, one_mul]
      exact_mod_cast abs_zConv_le' (by positivity) (hQ _) (hpc _) x
    · simp
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)).trans ?_
  norm_num

/-- Moving a 601-slot table row up by 99 positions embeds it in the common 799-slot window,
preserving its frequency center and adding zero padding on both sides. -/
theorem zUp_table_eq {t : ℤ} {tc : Fin 3 → Bool → ℕ → ℤ} {i : Fin 3} {τ : Bool}
    (ht : t = zPack 128 601 (tc i τ)) : zUp 128 99 t = zPack 128 799 (tableShift tc i τ) := by
  rw [ht, zUp_zPack, zPack_truncate (n := 601 + 99) (N := 799) (by norm_num)]
  refine zPack_congr fun x _ ↦ ?_
  unfold tableShift
  split_ifs <;> first | rfl | omega

/-- The entries of `w` before rounding. -/
theorem abs_wPre_le {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ} {tc : Fin 3 → Bool → ℕ → ℤ}
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57)
    (htc : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) (x : ℕ) :
    |qPartCoeff Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x| ≤ 2 ^ 124 := by
  have h1 := abs_qPartCoeff_le hQ hpc i τ x
  have h2 : |sqrtTwoPiFixed * tableShift tc i τ x| ≤ 2 ^ 62 * 2 ^ 60 := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · unfold sqrtTwoPiFixed; norm_num
    · unfold tableShift
      split_ifs
      · exact htc _ _ _
      · simp
  calc _ ≤ |qPartCoeff Qc pc i τ x| + |sqrtTwoPiFixed * tableShift tc i τ x| := abs_sub _ _
    _ ≤ 2 ^ 123 + 2 ^ 62 * 2 ^ 60 := add_le_add h1 h2
    _ ≤ 2 ^ 124 := by norm_num

/-- **The rows `w`.** -/
theorem wRow_eq {q : Six} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q.get s = zPack 128 601 (Qc s))
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hpsi : ∀ I, psi I = zPack 128 199 (pc I)) (hpc : ∀ I x, |pc I x| ≤ 2 ^ 57) {t : TableRows}
    {tc : Fin 3 → Bool → ℕ → ℤ} (ht : ∀ i τ, t.get i τ = zPack 128 601 (tc i τ))
    (htc : ∀ i τ x, |tc i τ x| ≤ 2 ^ 60) (i : Fin 3) (τ : Bool) :
    wRow q psi t i τ = zPack 128 799 (wCoeff Qc pc tc i τ) := by
  unfold wRow
  simp only [Int.Internal.Linear.sub_fold, Int.mul_def]
  rw [qPart_eq hq hpsi, zUp_table_eq (ht i τ), zPack_smul, zPack_sub,
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := abs_wPre_le hQ hpc htc i τ x
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun x hx ↦ ?_
  rw [wCoeff, ite_eq_left hx, zShift_eq]

/-! ### The moment-weighted rows and the difference rows -/

/-- **The moment-weighted rows.** -/
theorem tgRow_eq {w μ : ℤ} {wc μc : ℕ → ℤ} (hw : w = zPack 128 799 wc)
    (hμ : μ = zPack 128 1597 μc) (hwc : ∀ x, |wc x| ≤ 2 ^ 55) (hμc : ∀ x, |μc x| ≤ 2 ^ 49) :
    tgRow w μ = zPack 128 799 (tgCoeff wc μc) := by
  have hb : ∀ x, |zConv 799 1597 wc μc x| ≤ 2 ^ 114 := fun x ↦
    (abs_zConv_le' (by positivity) hwc hμc x).trans (by norm_num)
  unfold tgRow
  rw [hw, hμ, Int.mul_def, zPack_mul' 128 799 1597,
    show (799 + 1597 - 1 : ℕ) = 2395 from rfl,
    zRestrict_zPack (by norm_num) (zFits_of_abs_le (g := 114) (by norm_num) fun x _ ↦ hb x)
      (by norm_num),
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := hb (798 + x)
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun x hx ↦ ?_
  rw [tgCoeff, ite_eq_left hx, zShift_eq]

/-- **The difference rows.** -/
theorem tdRow_eq {w : ℤ} {wc : ℕ → ℤ} (hw : w = zPack 128 799 wc) (hwc : ∀ x, |wc x| ≤ 2 ^ 55)
    (hw0 : ∀ x, 799 ≤ x → wc x = 0) : tdRow w = zPack 128 799 (tdCoeff wc) := by
  have hup : zUp 128 1 w = zPack 128 801 fun x ↦ if 1 ≤ x then wc (x - 1) else 0 := by
    rw [hw, zUp_zPack]
    exact (zPack_extend (by norm_num) fun x hx hx' ↦ by
      rw [ite_eq_left (show 1 ≤ x by omega), hw0 _ (by omega)]).symm
  have hfit : ZFits 128 801 fun x ↦ if 1 ≤ x then wc (x - 1) else 0 :=
    zFits_of_abs_le (g := 55) (by norm_num) fun x _ ↦ by
      split_ifs
      · exact hwc _
      · simp
  unfold tdRow
  rw [hup, zRestrict_zPack (by norm_num) hfit (by norm_num),
    zRestrict_zPack (by norm_num) hfit (by norm_num), Int.Internal.Linear.sub_fold, zPack_sub]
  refine zPack_congr fun x hx ↦ ?_
  simp only [Nat.zero_add]
  rw [tdCoeff, ite_eq_left hx, ite_eq_left (show 1 ≤ 2 + x by omega),
    show 2 + x - 1 = x + 1 by omega]
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [ite_eq_left (show 1 ≤ x by omega), ite_eq_right h0]

/-! ### The pairing rows -/

/-- Six rows indexed by the blocks `0, …, 5`. -/
def sixFun (f0 f1 f2 f3 f4 f5 : ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  if k = 0 then f0 else if k = 1 then f1 else if k = 2 then f2 else if k = 3 then f3
  else if k = 4 then f4 else f5

section SixFun

variable (f0 f1 f2 f3 f4 f5 : ℕ → ℤ) (x : ℕ)

/-- Block 0 of the six-row selector is its first supplied row. -/
theorem sixFun_zero : sixFun f0 f1 f2 f3 f4 f5 0 x = f0 x := rfl
/-- Block 1 of the six-row selector is its second supplied row. -/
theorem sixFun_one : sixFun f0 f1 f2 f3 f4 f5 1 x = f1 x := rfl
/-- Block 2 of the six-row selector is its third supplied row. -/
theorem sixFun_two : sixFun f0 f1 f2 f3 f4 f5 2 x = f2 x := rfl
/-- Block 3 of the six-row selector is its fourth supplied row. -/
theorem sixFun_three : sixFun f0 f1 f2 f3 f4 f5 3 x = f3 x := rfl
/-- Block 4 of the six-row selector is its fifth supplied row. -/
theorem sixFun_four : sixFun f0 f1 f2 f3 f4 f5 4 x = f4 x := rfl
/-- Block 5 of the six-row selector is its sixth supplied row, also used as the selector's fallback
beyond these blocks. -/
theorem sixFun_five : sixFun f0 f1 f2 f3 f4 f5 5 x = f5 x := rfl

end SixFun

/-- A row followed by a row moved up past it. -/
theorem zPack_append (W n L N : ℕ) (hN : n + L = N) (c d : ℕ → ℤ) :
    zPack W n c + zUp W n (zPack W L d) =
      zPack W N fun x ↦ if x < n then c x else d (x - n) := by
  rw [zUp_zPack, zPack_truncate (n := n) (N := N) (by omega),
    zPack_truncate (n := L + n) (N := N) (by omega), zPack_add]
  refine zPack_congr fun x hx ↦ ?_
  split_ifs <;> omega

/-- **Six blocks of `799` slots.** -/
theorem sixBlocks_eq {b0 b1 b2 b3 b4 b5 : ℤ} {f0 f1 f2 f3 f4 f5 : ℕ → ℤ}
    (h0 : b0 = zPack 128 799 f0) (h1 : b1 = zPack 128 799 f1) (h2 : b2 = zPack 128 799 f2)
    (h3 : b3 = zPack 128 799 f3) (h4 : b4 = zPack 128 799 f4) (h5 : b5 = zPack 128 799 f5) :
    Int.add (Int.add (Int.add (Int.add (Int.add b0 (zUp 128 799 b1)) (zUp 128 1598 b2))
      (zUp 128 2397 b3)) (zUp 128 3196 b4)) (zUp 128 3995 b5) =
      zPack 128 4794 fun x ↦ sixFun f0 f1 f2 f3 f4 f5 (x / 799) (x % 799) := by
  simp only [Int.add_def]
  rw [h0, h1, zPack_append 128 799 799 1598 rfl, h2, zPack_append 128 1598 799 2397 rfl, h3,
    zPack_append 128 2397 799 3196 rfl, h4, zPack_append 128 3196 799 3995 rfl, h5,
    zPack_append 128 3995 799 4794 rfl]
  refine zPack_congr fun x hx ↦ ?_
  simp only [sixFun]
  split_ifs <;> first | omega | exact congrArg _ (by omega)

/-- The blocks of the pairing row of a field with rows of coefficients `wc`. -/
def tuBlock (wc : Fin 3 → Bool → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  sixFun (wc 0 false) (wc 0 true) (wc 1 false) (wc 1 true) (wc 2 false) (wc 2 true)

/-- The coefficients of the pairing row `tuRow` (`4794` slots). -/
def tuCoeff (wc : Fin 3 → Bool → ℕ → ℤ) (x : ℕ) : ℤ := tuBlock wc (x / 799) (x % 799)

/-- The blocks of the rational part of the paired row. -/
def tvRatBlock (wc : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) : ℕ → ℕ → ℤ :=
  sixFun (fun x ↦ -tgCoeff (wc 2 true) μc x) (tgCoeff (wc 2 false) μc)
    (fun x ↦ -tgCoeff (wc 1 true) μc x) (tgCoeff (wc 1 false) μc)
    (fun x ↦ -tgCoeff (wc 0 true) μc x) (tgCoeff (wc 0 false) μc)

/-- The blocks of the part multiplying `π / 2` of the paired row. -/
def tvPiBlock (wc : Fin 3 → Bool → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  sixFun (tdCoeff (wc 2 false)) (tdCoeff (wc 2 true)) (tdCoeff (wc 1 false))
    (tdCoeff (wc 1 true)) (tdCoeff (wc 0 false)) (tdCoeff (wc 0 true))

/-- The coefficients of the paired row `tvRow` (`14382` slots): the rational part on the slots
`0, …, 4793` and the part multiplying `π / 2` on the slots `9588, …, 14381`. -/
def tvCoeff (wc : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < 4794 then tvRatBlock wc μc (x / 799) (x % 799)
  else if 9588 ≤ x then tvPiBlock wc ((x - 9588) / 799) ((x - 9588) % 799) else 0

/-- **The pairing row of a field.** -/
theorem tuRow_eq {w : Six} {wc : Fin 3 → Bool → ℕ → ℤ}
    (h0 : w.r0 = zPack 128 799 (wc 0 false)) (h1 : w.r1 = zPack 128 799 (wc 0 true))
    (h2 : w.r2 = zPack 128 799 (wc 1 false)) (h3 : w.r3 = zPack 128 799 (wc 1 true))
    (h4 : w.r4 = zPack 128 799 (wc 2 false)) (h5 : w.r5 = zPack 128 799 (wc 2 true)) :
    tuRow w = zPack 128 4794 (tuCoeff wc) := by
  unfold tuRow
  exact sixBlocks_eq h0 h1 h2 h3 h4 h5

/-- **The paired row of a field.** -/
theorem tvRow_eq {w : Six} {wc : Fin 3 → Bool → ℕ → ℤ} {μ : ℤ} {μc : ℕ → ℤ}
    (h0 : w.r0 = zPack 128 799 (wc 0 false)) (h1 : w.r1 = zPack 128 799 (wc 0 true))
    (h2 : w.r2 = zPack 128 799 (wc 1 false)) (h3 : w.r3 = zPack 128 799 (wc 1 true))
    (h4 : w.r4 = zPack 128 799 (wc 2 false)) (h5 : w.r5 = zPack 128 799 (wc 2 true))
    (hwc : ∀ i τ x, |wc i τ x| ≤ 2 ^ 55) (hw0 : ∀ i τ x, 799 ≤ x → wc i τ x = 0)
    (hμ : μ = zPack 128 1597 μc) (hμc : ∀ x, |μc x| ≤ 2 ^ 49) :
    tvRow w μ = zPack 128 14382 (tvCoeff wc μc) := by
  have hg : ∀ {r : ℤ} {i : Fin 3} {τ : Bool}, r = zPack 128 799 (wc i τ) →
      tgRow r μ = zPack 128 799 (tgCoeff (wc i τ) μc) := fun hr ↦
    tgRow_eq hr hμ (hwc _ _) hμc
  have hgn : ∀ {r : ℤ} {i : Fin 3} {τ : Bool}, r = zPack 128 799 (wc i τ) →
      Int.neg (tgRow r μ) = zPack 128 799 fun x ↦ -tgCoeff (wc i τ) μc x := fun hr ↦ by
    rw [← zPack_neg, ← hg hr]; rfl
  have hd : ∀ {r : ℤ} {i : Fin 3} {τ : Bool}, r = zPack 128 799 (wc i τ) →
      tdRow r = zPack 128 799 (tdCoeff (wc i τ)) := fun hr ↦
    tdRow_eq hr (hwc _ _) (hw0 _ _)
  have hR := sixBlocks_eq (hgn h5) (hg h4) (hgn h3) (hg h2) (hgn h1) (hg h0)
  have hP := sixBlocks_eq (hd h4) (hd h5) (hd h2) (hd h3) (hd h0) (hd h1)
  unfold tvRow
  dsimp only
  rw [hR, hP, zUp_zPack, Int.add_def, zPack_truncate (n := 4794) (N := 14382) (by norm_num),
    show (4794 + 9588 : ℕ) = 14382 from rfl, zPack_add]
  refine zPack_congr fun x hx ↦ ?_
  unfold tvCoeff tvRatBlock tvPiBlock
  by_cases h1 : x < 4794
  · rw [ite_eq_left h1, ite_eq_right (show ¬ 9588 ≤ x by omega), ite_eq_left h1, add_zero]
  · rw [ite_eq_right h1, ite_eq_right h1, zero_add]

/-! ### The two parts of the pairing -/

/-- A six-block sum expands in increasing block order in any additive commutative monoid. -/
theorem sum_range_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]

/-- Each 799-slot block of the forward table pairing row selects its component/type row at the
within-block position; the selector convention also determines blocks beyond the nominal six. -/
theorem tuCoeff_block (wc : Fin 3 → Bool → ℕ → ℤ) {k x : ℕ} (hx : x < 799) :
    tuCoeff wc (x + 799 * k) = tuBlock wc k x := by
  unfold tuCoeff
  rw [show (x + 799 * k) / 799 = k by omega, show (x + 799 * k) % 799 = x by omega]

/-- At convolution target 4,793, forward block `k < 6` meets rational reverse block `5-k` at the
reflected position `798-x`. -/
theorem tvCoeff_rat (wc : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) {k x : ℕ} (hk : k < 6)
    (hx : x < 799) :
    tvCoeff wc μc (4793 - (x + 799 * k)) = tvRatBlock wc μc (5 - k) (798 - x) := by
  unfold tvCoeff
  rw [ite_eq_left (show 4793 - (x + 799 * k) < 4794 by omega),
    show (4793 - (x + 799 * k)) / 799 = 5 - k by omega,
    show (4793 - (x + 799 * k)) % 799 = 798 - x by omega]

/-- At convolution target 14,381, forward block `k < 6` meets the upper difference-row block `5-k`
at position `798-x`. -/
theorem tvCoeff_pi (wc : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) {k x : ℕ} (hk : k < 6)
    (hx : x < 799) :
    tvCoeff wc μc (14381 - (x + 799 * k)) = tvPiBlock wc (5 - k) (798 - x) := by
  unfold tvCoeff
  rw [ite_eq_right (show ¬ 14381 - (x + 799 * k) < 4794 by omega),
    ite_eq_left (show 9588 ≤ 14381 - (x + 799 * k) by omega),
    show (14381 - (x + 799 * k) - 9588) / 799 = 5 - k by omega,
    show (14381 - (x + 799 * k) - 9588) % 799 = 798 - x by omega]

/-- **The rational part of the pairing** is coefficient `4793` of the product. -/
theorem zConv_tablePairRat (wa wb : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) :
    zConv 4794 14382 (tuCoeff wa) (tvCoeff wb μc) 4793 = tablePairRat wa wb μc := by
  rw [zConv_eq_sum_fst _ _ (by norm_num) (by norm_num), show (4794 : ℕ) = 799 * 6 from rfl,
    sum_range_mul_eq]
  have h : ∀ k ∈ range 6, ∑ x ∈ range 799, tuCoeff wa (x + 799 * k) *
      tvCoeff wb μc (4793 - (x + 799 * k)) =
      ∑ x ∈ range 799, tuBlock wa k x * tvRatBlock wb μc (5 - k) (798 - x) :=
    fun k hk ↦ sum_congr rfl fun x hx ↦ by
      rw [tuCoeff_block wa (mem_range.mp hx), tvCoeff_rat wb μc (mem_range.mp hk)
        (mem_range.mp hx)]
  rw [sum_congr rfl h]
  simp only [sum_range_six, Nat.reduceSub, tuBlock, tvRatBlock,
    sixFun_zero, sixFun_one, sixFun_two, sixFun_three, sixFun_four, sixFun_five]
  simp only [tablePairRat, Fin.sum_univ_three, sum_sub_distrib, mul_neg, sum_neg_distrib]
  ring

/-- **The part multiplying `π / 2` of the pairing** is coefficient `14381` of the product. -/
theorem zConv_tablePairPi (wa wb : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) :
    zConv 4794 14382 (tuCoeff wa) (tvCoeff wb μc) 14381 = tablePairPi wa wb := by
  rw [zConv_eq_sum_fst _ _ (by norm_num) (by norm_num), show (4794 : ℕ) = 799 * 6 from rfl,
    sum_range_mul_eq]
  have h : ∀ k ∈ range 6, ∑ x ∈ range 799, tuCoeff wa (x + 799 * k) *
      tvCoeff wb μc (14381 - (x + 799 * k)) =
      ∑ x ∈ range 799, tuBlock wa k x * tvPiBlock wb (5 - k) (798 - x) :=
    fun k hk ↦ sum_congr rfl fun x hx ↦ by
      rw [tuCoeff_block wa (mem_range.mp hx), tvCoeff_pi wb μc (mem_range.mp hk)
        (mem_range.mp hx)]
  rw [sum_congr rfl h]
  simp only [sum_range_six, Nat.reduceSub, tuBlock, tvPiBlock,
    sixFun_zero, sixFun_one, sixFun_two, sixFun_three, sixFun_four, sixFun_five]
  simp only [tablePairPi, Fin.sum_univ_three, sum_add_distrib]
  ring

/-- The two slots of `tablePairSlots U V k`. -/
def tablePairEnc (U V : ℤ) : ℕ × ℕ :=
  let P := Int.toNat (Int.add (Int.mul U V) (zBias 128 19175))
  (slot 128 4793 P, slot 128 14381 P)

/-- The two selected digits of a biased table pairing product occupy consecutive 128-bit slots
starting at `k`. -/
theorem tablePairSlots_eq_enc (U V : ℤ) (k : ℕ) :
    tablePairSlots U V k =
      (tablePairEnc U V).1 * 2 ^ (128 * k) + (tablePairEnc U V).2 * 2 ^ (128 * (k + 1)) := by
  unfold tablePairSlots tablePairEnc
  simp only [Nat.mul_eq, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

/-- Selecting among six rows preserves their common magnitude bound, including the sixth-row
fallback at larger selector indices. -/
theorem abs_sixFun_le {f0 f1 f2 f3 f4 f5 : ℕ → ℤ} {B : ℤ} (h0 : ∀ x, |f0 x| ≤ B)
    (h1 : ∀ x, |f1 x| ≤ B) (h2 : ∀ x, |f2 x| ≤ B) (h3 : ∀ x, |f3 x| ≤ B)
    (h4 : ∀ x, |f4 x| ≤ B) (h5 : ∀ x, |f5 x| ≤ B) (k x : ℕ) :
    |sixFun f0 f1 f2 f3 f4 f5 k x| ≤ B := by
  unfold sixFun
  split_ifs
  · exact h0 x
  · exact h1 x
  · exact h2 x
  · exact h3 x
  · exact h4 x
  · exact h5 x

/-- The forward table pairing row inherits the common magnitude bound of its six component/type
rows. -/
theorem abs_tuCoeff_le {wc : Fin 3 → Bool → ℕ → ℤ} {B : ℤ} (h : ∀ i τ x, |wc i τ x| ≤ B)
    (x : ℕ) : |tuCoeff wc x| ≤ B :=
  abs_sixFun_le (h 0 false) (h 0 true) (h 1 false) (h 1 true) (h 2 false) (h 2 true) _ _

/-- The difference row of coefficients bounded by `2^55` has magnitude at most `2^56`, with its
special first position and zero tail included. -/
theorem abs_tdCoeff_le {w : ℕ → ℤ} (h : ∀ x, |w x| ≤ 2 ^ 55) (x : ℕ) :
    |tdCoeff w x| ≤ 2 ^ 56 := by
  unfold tdCoeff
  split_ifs
  · simpa using (h (x + 1)).trans (by norm_num)
  · calc _ ≤ |w (x + 1)| + |w (x - 1)| := abs_sub _ _
      _ ≤ 2 ^ 55 + 2 ^ 55 := add_le_add (h _) (h _)
      _ = 2 ^ 56 := by norm_num
  · simp

/-- The reverse table pairing row has magnitude at most `2^57` when its moment-weighted rows satisfy
that bound and its underlying residual rows are bounded by `2^55`. -/
theorem abs_tvCoeff_le {wc : Fin 3 → Bool → ℕ → ℤ} {μc : ℕ → ℤ}
    (hw : ∀ i τ x, |wc i τ x| ≤ 2 ^ 55) (hg : ∀ i τ x, |tgCoeff (wc i τ) μc x| ≤ 2 ^ 57)
    (x : ℕ) : |tvCoeff wc μc x| ≤ 2 ^ 57 := by
  have hd : ∀ i τ y, |tdCoeff (wc i τ) y| ≤ 2 ^ 57 := fun i τ y ↦
    (abs_tdCoeff_le (hw i τ) y).trans (by norm_num)
  have hn : ∀ i τ y, |-tgCoeff (wc i τ) μc y| ≤ 2 ^ 57 := fun i τ y ↦ by
    rw [abs_neg]; exact hg i τ y
  unfold tvCoeff
  split_ifs
  · exact abs_sixFun_le (hn 2 true) (hg 2 false) (hn 1 true) (hg 1 false) (hn 0 true)
      (hg 0 false) _ _
  · exact abs_sixFun_le (hd 2 false) (hd 2 true) (hd 1 false) (hd 1 true) (hd 0 false)
      (hd 0 true) _ _
  · simp

/-- The two slots of the pairing of two fields from the bounds of their coefficient rows. -/
theorem tablePairEnc_eq {wa wb : Fin 3 → Bool → ℕ → ℤ} {μc : ℕ → ℤ}
    (hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55) (hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57) :
    tablePairEnc (zPack 128 4794 (tuCoeff wa)) (zPack 128 14382 (tvCoeff wb μc)) =
      ((tablePairRat wa wb μc + 2 ^ 127).toNat, (tablePairPi wa wb + 2 ^ 127).toNat) := by
  have hb : ∀ x, |zConv 4794 14382 (tuCoeff wa) (tvCoeff wb μc) x| ≤ 2 ^ 125 := fun x ↦
    (abs_zConv_le' (by positivity) hu hv x).trans (by norm_num)
  have hfit : ZFits 128 19175 (zConv 4794 14382 (tuCoeff wa) (tvCoeff wb μc)) :=
    zFits_of_abs_le (g := 125) (by norm_num) fun x _ ↦ hb x
  unfold tablePairEnc
  simp only [Int.add_def, Int.mul_def]
  rw [zPack_mul' 128 4794 14382,
    show (4794 + 14382 - 1 : ℕ) = 19175 from rfl, zPack_add_zBias (by norm_num) hfit,
    Int.toNat_natCast, slot_packed_eq (toNat_slots_lt (by norm_num) hfit),
    slot_packed_eq (toNat_slots_lt (by norm_num) hfit), ite_eq_left (by norm_num),
    ite_eq_left (by norm_num), zConv_tablePairRat, zConv_tablePairPi]

/-- The bound of both parts of the pairing. -/
theorem abs_tablePair_le {wa wb : Fin 3 → Bool → ℕ → ℤ} {μc : ℕ → ℤ}
    (hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55) (hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57) :
    |tablePairRat wa wb μc| ≤ 2 ^ 126 ∧ |tablePairPi wa wb| ≤ 2 ^ 126 := by
  rw [← zConv_tablePairRat, ← zConv_tablePairPi wa wb μc]
  exact ⟨(abs_zConv_le' (by positivity) hu hv _).trans (by norm_num),
    (abs_zConv_le' (by positivity) hu hv _).trans (by norm_num)⟩

/-! ### The sum of absolute values of a pairing row -/

/-- The absolute mass of the 4,794-slot forward pairing row is exactly the total absolute mass of
all six 799-slot residual rows. -/
theorem sum_abs_tuCoeff (wc : Fin 3 → Bool → ℕ → ℤ) :
    ∑ x ∈ range 4794, |tuCoeff wc x| = ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |wc i τ x| := by
  rw [show (4794 : ℕ) = 799 * 6 from rfl, sum_range_mul_eq]
  have h : ∀ k ∈ range 6, ∑ x ∈ range 799, |tuCoeff wc (x + 799 * k)| =
      ∑ x ∈ range 799, |tuBlock wc k x| := fun k _ ↦ sum_congr rfl fun x hx ↦ by
    rw [tuCoeff_block wc (mem_range.mp hx)]
  rw [sum_congr rfl h, sum_range_six]
  simp only [tuBlock, sixFun_zero, sixFun_one, sixFun_two, sixFun_three, sixFun_four,
    sixFun_five, Fin.sum_univ_three, Fintype.sum_bool]
  ring

/-! ### The packed pairings -/

/-- The table-pair collector is the generic triangular collector specialized to the table pairing
digits, for any initial accumulator and slot offset. -/
theorem tablePairsPackedFrom_eq_with (rows : List (ℤ × ℤ)) (st : ℕ × ℕ) :
    tablePairsPackedFrom rows st = pairsPackedWith tablePairSlots rows st := by
  induction rows generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- The packed pairings of a list of rows as slots of width `128`. -/
theorem tablePairsPacked_eq (rows : List (ℤ × ℤ)) :
    tablePairsPackedFrom rows (0, 0) = (packSlots 128 (2 * (pairList rows).length) (fun j ↦
        if j % 2 = 0 then (tablePairEnc ((pairList rows).getD (j / 2) default).1.1
          ((pairList rows).getD (j / 2) default).2.2).1
        else (tablePairEnc ((pairList rows).getD (j / 2) default).1.1
          ((pairList rows).getD (j / 2) default).2.2).2),
      2 * (pairList rows).length) := by
  rw [tablePairsPackedFrom_eq_with, pairsPackedWith_eq]
  simp only [zero_add, Prod.mk.injEq, and_true]
  rw [← packSlots_pairs 128 _ (fun p ↦ (tablePairEnc ((pairList rows).getD p default).1.1
      ((pairList rows).getD p default).2.2).1) (fun p ↦ (tablePairEnc ((pairList rows).getD p
      default).1.1 ((pairList rows).getD p default).2.2).2), packSlots_eq_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [tablePairSlots_eq_enc, show 128 * (2 * p + 1) = 128 * (2 * p) + 128 by ring, pow_add,
    show 2 * 128 * p = 128 * (2 * p) by ring]
  ring

/-- The collected table pairs fit below their reported 128-bit slot count, so appending the guard
flag cannot change any pair digit. -/
theorem tablePairsPacked_lt (rows : List (ℤ × ℤ)) :
    (tablePairsPackedFrom rows (0, 0)).1 < 2 ^ (128 * (tablePairsPackedFrom rows (0, 0)).2) := by
  rw [tablePairsPacked_eq]
  exact packSlots_lt fun j _ ↦ by split_ifs <;> exact slot_lt _ _ _

/-- For `n` fields the table collector uses `n*(n+1)` slots: two per upper-triangular pair including
the diagonal. -/
theorem tablePairsPacked_snd (rows : List (ℤ × ℤ)) :
    (tablePairsPackedFrom rows (0, 0)).2 = rows.length * (rows.length + 1) := by
  rw [tablePairsPacked_eq, length_pairList]
  have : rows.length * (rows.length + 1) % 2 = 0 := by
    rcases Nat.even_or_odd rows.length with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega
  simp only
  omega

/-- The flag slot of the table kernel. -/
theorem slot_flag_only (P : ℕ × ℕ) (hP : P.1 < 2 ^ (128 * P.2)) (ok : Bool) :
    slot 128 P.2 (Nat.add P.1 (Nat.shiftLeft (if ok then 1 else 0) (Nat.mul 128 P.2))) =
      if ok then 1 else 0 := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  rw [slot_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add]
  split_ifs <;> norm_num

/-! ### The parts of `tableNodeOut` -/

/-- The fields of a node of the table kernel: the frame components, the table rows and the
rows `w`. -/
def tableFields (D : GramData) (q : Six) (row0 row1 : ℕ) (tab : ℕ → TableRows) :
    List ((ℤ × ℤ × ℤ) × TableRows × Six) :=
  (List.range D.nFields).map fun a ↦
    (psiRows D.F a (gramPsiSums D row0 row1).1, tab a,
      wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a))

/-- The pairing rows of the fields of a node of the table kernel. -/
def tableRowList (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) (tab : ℕ → TableRows) :
    List (ℤ × ℤ) :=
  (tableFields D q row0 row1 tab).map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)

/-- The guards of a node of the table kernel. -/
def tableOk (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) (tab : ℕ → TableRows)
    (ac gc wc : ℕ) : Bool :=
  zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    (gramPsiSums D row0 row1).2 &&
    (tableFields D q row0 row1 tab).all (fun f ↦ tableFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    (tableFields D q row0 row1 tab).all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    (tableRowList D q μ row0 row1 tab).all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)

/-- A table node output is its packed triangular pair list followed by the conjunction of its guards
in one flag slot; the identity holds for either flag value. -/
theorem tableNodeOut_eq_parts (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) (ac gc wc : ℕ) :
    tableNodeOut D q μ row0 row1 tab ac gc wc =
      Nat.add (tablePairsPackedFrom (tableRowList D q μ row0 row1 tab) (0, 0)).1
        (Nat.shiftLeft (if tableOk D q μ row0 row1 tab ac gc wc then 1 else 0)
          (Nat.mul 128 (tablePairsPackedFrom (tableRowList D q μ row0 row1 tab) (0, 0)).2)) :=
  rfl

/-- The table node creates exactly one forward/reverse pairing row per field, independently of its
guards and table contents. -/
theorem length_tableRowList (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) : (tableRowList D q μ row0 row1 tab).length = D.nFields := by
  simp [tableRowList, tableFields]

/-- A valid field index selects the forward residual row and the moment/difference reverse row
computed from that field and its own table. -/
theorem tableRowList_getD (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) {a : ℕ} (ha : a < D.nFields) :
    (tableRowList D q μ row0 row1 tab).getD a (0, 0) =
      (tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)),
        tvRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)) μ) := by
  unfold tableRowList tableFields
  rw [List.map_map, getD_map_range _ _ _ ha]
  rfl

/-- **The flag of a node of the table kernel.** -/
theorem tableNodeOut_ok {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {tab : ℕ → TableRows} {ac gc wc : ℕ}
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (tableNodeOut D q μ row0 row1 tab ac gc wc) = 1) :
    tableOk D q μ row0 row1 tab ac gc wc = true := by
  rw [tableNodeOut_eq_parts] at hflag
  have hP2 : (tablePairsPackedFrom (tableRowList D q μ row0 row1 tab) (0, 0)).2 =
      D.nFields * (D.nFields + 1) := by
    rw [tablePairsPacked_snd, length_tableRowList]
  rw [← hP2, slot_flag_only _ (tablePairsPacked_lt _)] at hflag
  by_contra hne
  rw [ite_eq_right hne] at hflag
  exact absurd hflag (by norm_num)

/-- The guards of a node of the table kernel, one by one. -/
theorem tableOk_parts {D : GramData} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {tab : ℕ → TableRows} {ac gc wc : ℕ} (h : tableOk D q μ row0 row1 tab ac gc wc = true) :
    (∀ s, zGuard 128 601 56 (q.get s) = true) ∧ (gramPsiSums D row0 row1).2 = true ∧
      (∀ a < D.nFields, tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) (tab a)
        (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)) μ = true) ∧
      entryL1Ok q gc = true ∧
      (∀ a < D.nFields,
        zAbsSum 128 597 (uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1))) ≤ ac) ∧
      (∀ a < D.nFields, zAbsSum 128 4794
        (tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a))) ≤ wc) := by
  simp only [tableOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hsums⟩, hfields⟩, hel⟩, hul⟩, hwl⟩ := h
  have hmem : ∀ a < D.nFields, (psiRows D.F a (gramPsiSums D row0 row1).1, tab a,
      wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) (tab a)) ∈
      tableFields D q row0 row1 tab := fun a ha ↦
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

/-- Extracting one component after field-row construction equals constructing that field row from
the corresponding component of the group sums. -/
theorem tri_psiRows (F a : ℕ) (x : ℤ × ℤ × ℤ) (I : Fin 3) :
    tri (psiRows F a x) I = fieldRow F a (tri x I) := by
  fin_cases I <;> rfl

/-- The rows of field `a` at a node against a table `t` of coefficients `tc`, and their
bounds, once the guards of the field pass. -/
theorem tableField_node (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ}
    (ha : a < D.F) {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    (ht : ∀ i τ, t.get i τ = zPack 128 601 (tc i τ)) (htfit : ∀ i τ, ZFits 128 601 (tc i τ))
    (htsupp : ∀ i τ x, 601 ≤ x → tc i τ x = 0)
    (hok : tableFieldOk (psiRows D.F a (gramPsiSums D row0 row1).1) t
      (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) μ = true) :
    let pa := psiModel D row0 row1 cwOf A0Of A1Of a
    (∀ I x, |pa I x| ≤ 2 ^ 57) ∧ (∀ i τ x, |tc i τ x| ≤ 2 ^ 60) ∧
      (∀ i τ x, |wCoeff Qc pa tc i τ x| ≤ 2 ^ 55) ∧
      (∀ i τ x, |tgCoeff (wCoeff Qc pa tc i τ) μc x| ≤ 2 ^ 57) ∧
      uRow (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) = zPack 128 597 (uCoeff pa) ∧
      tuRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) =
        zPack 128 4794 (tuCoeff (wCoeff Qc pa tc)) ∧
      tvRow (wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t) μ =
        zPack 128 14382 (tvCoeff (wCoeff Qc pa tc) μc) := by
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
  have hwr : ∀ i τ, wRow q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ =
      zPack 128 799 (wCoeff Qc pa tc i τ) := wRow_eq hin.q_eq hQ hp hpb ht htb
  have hwfit : ∀ i τ, ZFits 128 799 (wCoeff Qc pa tc i τ) := fun i τ ↦
    zFits_of_abs_le (g := 72) (by norm_num) fun x _ ↦ by
      unfold wCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_wPre_le hQ hpb htb i τ x).trans
        (by norm_num))
  have hwg : ∀ i τ, zGuard 128 799 56
      (wRow q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw5
  have hwb : ∀ i τ x, |wCoeff Qc pa tc i τ x| ≤ 2 ^ 55 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := hwg i τ
      rw [hwr i τ] at h
      exact abs_le_of_zGuard (hwfit i τ) h hx
    · rw [wCoeff, ite_eq_right hx]; simp
  have hwsupp : ∀ i τ x, 799 ≤ x → wCoeff Qc pa tc i τ x = 0 := fun i τ x hx ↦ by
    rw [wCoeff, ite_eq_right (by omega)]
  -- the moment-weighted rows
  have htgr : ∀ i τ, tgRow (wRow q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) μ =
      zPack 128 799 (tgCoeff (wCoeff Qc pa tc i τ) μc) := fun i τ ↦
    tgRow_eq (hwr i τ) hin.μ_eq (hwb i τ) hin.μ_le
  have htgfit : ∀ i τ, ZFits 128 799 (tgCoeff (wCoeff Qc pa tc i τ) μc) := fun i τ ↦
    zFits_of_abs_le (g := 58) (by norm_num) fun x _ ↦ by
      unfold tgCoeff
      split_ifs
      exact abs_zShift_le_pow (by norm_num) ((abs_zConv_le' (by positivity)
        (hwb i τ) hin.μ_le _).trans (by norm_num))
  have htgg : ∀ i τ, zGuard 128 799 58
      (tgRow (wRow q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t i τ) μ) = true := by
    intro i τ
    fin_cases i <;> cases τ
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  have htgb : ∀ i τ x, |tgCoeff (wCoeff Qc pa tc i τ) μc x| ≤ 2 ^ 57 := fun i τ x ↦ by
    by_cases hx : x < 799
    · have h := htgg i τ
      rw [htgr i τ] at h
      exact abs_le_of_zGuard (htgfit i τ) h hx
    · rw [tgCoeff, ite_eq_right hx]; simp
  exact ⟨hpb, htb, hwb, htgb, uRow_eq hp,
    tuRow_eq (w := wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true),
    tvRow_eq (w := wRows q (tri (psiRows D.F a (gramPsiSums D row0 row1).1)) t)
      (hwr 0 false) (hwr 0 true) (hwr 1 false) (hwr 1 true) (hwr 2 false) (hwr 2 true)
      hwb hwsupp hin.μ_eq hin.μ_le⟩

end Node

/-! ### The node -/

/-- **The pairings of a node of the table kernel.** When the flag slot of `tableNodeOut` is `1`,
its slots `2 pairIdx n a b` and `2 pairIdx n a b + 1` hold the rational part and the part
multiplying `π / 2` of the pairing of the rows `w` of the fields `a ≤ b < n` against their
tables. -/
theorem tableNodeOut_pair {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (tableNodeOut D q μ row0 row1 tab ac gc wc) = 1)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields) :
    signedSlot 128 (2 * pairIdx D.nFields a b) (tableNodeOut D q μ row0 row1 tab ac gc wc) =
        tablePairRat (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ)
          (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) i τ) μc ∧
      signedSlot 128 (2 * pairIdx D.nFields a b + 1)
          (tableNodeOut D q μ row0 row1 tab ac gc wc) =
        tablePairPi (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ)
          (fun i τ ↦ wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) i τ) := by
  obtain ⟨hQg, hsums, hfield, -, -, -⟩ := tableOk_parts (tableNodeOut_ok hflag)
  have hQ := abs_Qc_le hin hQg
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have hFa := tableField_node hin hQ hsums (ha.trans_le hin.n_le) (htab a) (htfit a) (htsupp a)
    (hfield a ha)
  have hFb := tableField_node hin hQ hsums (hb.trans_le hin.n_le) (htab b) (htfit b) (htsupp b)
    (hfield b hb)
  simp only at hFa hFb
  obtain ⟨-, -, hwa, -, -, htua, -⟩ := hFa
  obtain ⟨-, -, hwb, htgb, -, -, htvb⟩ := hFb
  set wa := wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) with hwa_def
  set wb := wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b) with hwb_def
  have hu : ∀ x, |tuCoeff wa x| ≤ 2 ^ 55 := abs_tuCoeff_le hwa
  have hv : ∀ x, |tvCoeff wb μc x| ≤ 2 ^ 57 := abs_tvCoeff_le hwb htgb
  obtain ⟨hR, hPi⟩ := abs_tablePair_le hu hv
  have henc := tablePairEnc_eq hu hv
  rw [tableNodeOut_eq_parts]
  set rows := tableRowList D q μ row0 row1 tab with hrows
  have hlen : rows.length = D.nFields := length_tableRowList D q μ row0 row1 tab
  have hP2 : (tablePairsPackedFrom rows (0, 0)).2 = D.nFields * (D.nFields + 1) := by
    rw [tablePairsPacked_snd, hlen]
  have hpair := pairList_getD_pairIdx rows hab (by rw [hlen]; exact hb)
  rw [hlen, tableRowList_getD D q μ row0 row1 tab ha, tableRowList_getD D q μ row0 row1 tab hb,
    htua, htvb] at hpair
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

/-- **The bounds at a node of the table kernel.** When the flag slot of `tableNodeOut` is `1`,
the rows `w`, their moment-weighted rows, the frame components and the table rows of every field
are bounded, and the sums of absolute values of the entry rows, of the pairing rows
`[ψ_0 | ψ_1 | ψ_2]` and of the rows `w` are at most `gc`, `ac` and `wc`. -/
theorem tableNodeOut_bounds {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (tableNodeOut D q μ row0 row1 tab ac gc wc) = 1) :
    (∀ a < D.nFields, ∀ i τ x,
      |wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ x| ≤ 2 ^ 55 ∧
      |tgCoeff (wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ) μc x| ≤
        2 ^ 57 ∧
      |tcOf a i τ x| ≤ 2 ^ 60) ∧
    (∀ a < D.nFields, ∀ I x, |psiModel D row0 row1 cwOf A0Of A1Of a I x| ≤ 2 ^ 57) ∧
    (∀ s, ∑ x ∈ range 601, |Qc s x| ≤ (gc : ℤ)) ∧
    (∀ a < D.nFields,
      ∑ x ∈ range 597, |uCoeff (psiModel D row0 row1 cwOf A0Of A1Of a) x| ≤ (ac : ℤ)) ∧
    (∀ a < D.nFields, ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799,
      |wCoeff Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a) i τ x| ≤ (wc : ℤ)) := by
  obtain ⟨hQg, hsums, hfield, hel, hul, hwl⟩ := tableOk_parts (tableNodeOut_ok hflag)
  have hQ := abs_Qc_le hin hQg
  have hF := fun a (ha : a < D.nFields) ↦ tableField_node hin hQ hsums (ha.trans_le hin.n_le)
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

end NavierStokes.Nonuniqueness.Ball
