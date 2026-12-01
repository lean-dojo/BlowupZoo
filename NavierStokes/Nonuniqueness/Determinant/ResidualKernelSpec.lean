/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernel
public import CAS.Numerics.PackedRowSums
public import CAS.Numerics.PackedSpread
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The first half of the residual kernel as integer arithmetic

The biased natural mode values `modeNat` are the signed mode values `mode` plus `α`, with the
stored trigonometric words `trigWord` (`mode_zero` to `mode_six`), all at most `2^73` when `α` is
`2^82` (`natAbs_mode_le`). With data rows of slots at most `2^44` (`DataSpec`), the slots of the
first-stage vectors are the combinations of the data slots with the mode values
(`signedSlot_stageComb`, `stageVal_stage1`), at most `302 · 2^117`. The scalars of a pass group
are these values combined with the coefficients of the group and rounded from `2^99`
(`slot_groupScalars`, `groupScal`); with family rows of entries at most `2^70` (`FamSpec`) the
slots of a group row are the combinations of the family rows with the scalars
(`signedSlot_groupRow`), and the slots of a field series the sums over its groups
(`signedSlot_fieldSeriesOf`, under `SeriesSpec`: at most three groups whose coefficients add to
at most `2^55`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-- The difference of two mapped sums of integers is the sum of the differences. -/
theorem sum_map_sub_sum_map {α : Type*} (L : List α) (f g : α → ℤ) :
    (L.map f).sum - (L.map g).sum = (L.map fun x ↦ f x - g x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- The mapped sum of a constant integer is the length times the constant. -/
theorem sum_map_const_eq {α : Type*} (L : List α) (c : ℤ) :
    (L.map fun _ ↦ c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- A mapped sum of integers whose terms are at most `M` in absolute value is at most the length
times `M` in absolute value. -/
theorem abs_sum_map_le {α : Type*} (L : List α) (f : α → ℤ) {M : ℤ}
    (h : ∀ x ∈ L, |f x| ≤ M) : |(L.map f).sum| ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    push_cast
    linarith [abs_add_le (f x) (L.map f).sum]

/-- A sum of integers over a list is at most the sum of termwise bounds in absolute
value. -/
theorem abs_list_sum_le_int {β : Type*} (L : List β) (f g : β → ℤ) (h : ∀ x ∈ L, |f x| ≤ g x) :
    |(L.map f).sum| ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

namespace ResidualKernel

variable (K : ResidualKernel)

/-- The signed stored word of frequency `f` at the node `j`: cosine (`i = 0`) or sine (`i = 1`)
at `2^62`. -/
def trigWord (i f j : ℕ) : ℤ := (K.rawTrig i f j : ℤ) - 2 ^ 63

/-- The signed mode values. -/
def mode (tr j m : ℕ) : ℤ := (K.modeNat tr j m : ℤ) - K.α

/-- Each raw trigonometric value occupies one unsigned 64-bit slot, independently of the frequency
and node selectors. -/
theorem rawTrig_lt (i f j : ℕ) : K.rawTrig i f j < 2 ^ 64 := slot_lt _ _ _

/-- Removing bias `2^63` from a 64-bit raw trigonometric slot gives a signed word of magnitude at
most `2^63`. -/
theorem natAbs_trigWord_le (i f j : ℕ) : (K.trigWord i f j).natAbs ≤ 2 ^ 63 := by
  have := K.rawTrig_lt i f j
  unfold trigWord
  omega

variable {K}

/-- If the mode offset covers `2^63`, transform 0 decodes exactly to the stored odd-frequency cosine
word. -/
theorem mode_zero (hα : 2 ^ 63 ≤ K.α) (j m : ℕ) : K.mode 0 j m = K.trigWord 0 (2 * m + 1) j := by
  have h : K.modeNat 0 j m = K.rawTrig 0 (2 * m + 1) j + (K.α - 2 ^ 63) := by
    unfold modeNat
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    rfl
  unfold mode trigWord
  rw [h]
  omega

/-- Under the frequency-dependent offset bound, transform 1 decodes to the negative odd-frequency
sine word multiplied by `2*m+1`, with no truncated natural subtraction. -/
theorem mode_one {m : ℕ} (hα : (2 * m + 1) * 2 ^ 63 ≤ K.α) (j : ℕ) :
    K.mode 1 j m = -(2 * m + 1) * K.trigWord 1 (2 * m + 1) j := by
  have hr := K.rawTrig_lt 1 (2 * m + 1) j
  have hle : (2 * m + 1) * K.rawTrig 1 (2 * m + 1) j ≤ (2 * m + 1) * 2 ^ 63 + K.α := by
    nlinarith
  have h : K.modeNat 1 j m =
      (2 * m + 1) * 2 ^ 63 + K.α - (2 * m + 1) * K.rawTrig 1 (2 * m + 1) j := by
    unfold modeNat
    rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false, show Nat.beq 1 1 = true from rfl,
      Bool.cond_true]
    rfl
  unfold mode trigWord
  rw [h, Nat.cast_sub hle]
  push_cast
  ring

/-- Under its offset bound, transform 2 is the negative squared odd-frequency cosine word rounded by
adding `2^11` and dividing by `2^12`. -/
theorem mode_two {m : ℕ} (hα : (2 * m + 1) ^ 2 * 2 ^ 63 ≤ K.α * 2 ^ 12) (j : ℕ) :
    K.mode 2 j m = (-(2 * m + 1) ^ 2 * K.trigWord 0 (2 * m + 1) j + 2 ^ 11) / 2 ^ 12 := by
  have hr := K.rawTrig_lt 0 (2 * m + 1) j
  have hle : (2 * m + 1) ^ 2 * K.rawTrig 0 (2 * m + 1) j ≤
      (2 * m + 1) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) := by nlinarith
  have h : K.modeNat 2 j m = ((2 * m + 1) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) -
      (2 * m + 1) ^ 2 * K.rawTrig 0 (2 * m + 1) j) / 2 ^ 12 := by
    unfold modeNat
    rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false, show Nat.beq 2 1 = false from rfl,
      Bool.cond_false, show Nat.beq 2 2 = true from rfl, Bool.cond_true]
    rfl
  unfold mode trigWord
  rw [h, Int.natCast_div, Nat.cast_sub hle]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [show ((2 * m + 1 : ℤ) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) -
      (2 * m + 1) ^ 2 * K.rawTrig 0 (2 * m + 1) j) =
      (-(2 * m + 1) ^ 2 * ((K.rawTrig 0 (2 * m + 1) j : ℤ) - 2 ^ 63) + 2 ^ 11) + K.α * 2 ^ 12 by
    ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

/-- With an offset covering the trigonometric range, transform 3 is exactly the stored sine word at
frequency `2*m+2`. -/
theorem mode_three (hα : 2 ^ 63 ≤ K.α) (j m : ℕ) :
    K.mode 3 j m = K.trigWord 1 (2 * m + 2) j := by
  have h : K.modeNat 3 j m = K.rawTrig 1 (2 * m + 2) j + (K.α - 2 ^ 63) := by
    unfold modeNat
    rw [show Nat.beq 3 0 = false from rfl, Bool.cond_false, show Nat.beq 3 1 = false from rfl,
      Bool.cond_false, show Nat.beq 3 2 = false from rfl, Bool.cond_false,
      show Nat.beq 3 3 = true from rfl, Bool.cond_true]
    rfl
  unfold mode trigWord
  rw [h]
  omega

/-- With the stated offset bound, transform 4 is the even-frequency cosine word multiplied by
`2*m+2`, representing the pressure-mode derivative. -/
theorem mode_four {m : ℕ} (hα : (2 * m + 2) * 2 ^ 63 ≤ K.α) (j : ℕ) :
    K.mode 4 j m = (2 * m + 2) * K.trigWord 0 (2 * m + 2) j := by
  have hle : (2 * m + 2) * 2 ^ 63 ≤ (2 * m + 2) * K.rawTrig 0 (2 * m + 2) j + K.α := by omega
  have h : K.modeNat 4 j m =
      (2 * m + 2) * K.rawTrig 0 (2 * m + 2) j + K.α - (2 * m + 2) * 2 ^ 63 := by
    unfold modeNat
    rw [show Nat.beq 4 0 = false from rfl, Bool.cond_false, show Nat.beq 4 1 = false from rfl,
      Bool.cond_false, show Nat.beq 4 2 = false from rfl, Bool.cond_false,
      show Nat.beq 4 3 = false from rfl, Bool.cond_false, show Nat.beq 4 4 = true from rfl,
      Bool.cond_true]
    rfl
  unfold mode trigWord
  rw [h, Nat.cast_sub hle]
  push_cast
  ring

/-- Transform 5 selects the natural recurrence for the regularized even-sine quotient by `cos β`. -/
theorem modeNat_five (j m : ℕ) : K.modeNat 5 j m = modeNat.pressQuotNat K j m := by
  unfold modeNat
  rw [show Nat.beq 5 0 = false from rfl, Bool.cond_false, show Nat.beq 5 1 = false from rfl,
    Bool.cond_false, show Nat.beq 5 2 = false from rfl, Bool.cond_false,
    show Nat.beq 5 3 = false from rfl, Bool.cond_false, show Nat.beq 5 4 = false from rfl,
    Bool.cond_false, show Nat.beq 5 5 = true from rfl, Bool.cond_true]

/-- The quotient recursion of the signed values. -/
theorem mode_five_zero (hα : 2 ^ 64 ≤ K.α) (j : ℕ) :
    K.mode 5 j 0 = 2 * K.trigWord 1 1 j := by
  have h : K.modeNat 5 j 0 = 2 * K.rawTrig 1 1 j + K.α - 2 ^ 64 := by
    rw [modeNat_five]; rfl
  unfold mode trigWord
  rw [h]
  omega

/-- When the offset prevents subtraction from truncating, the signed pressure-quotient recurrence
reverses the previous value and adds twice the next odd sine word. -/
theorem mode_five_succ {j m : ℕ} (hα : K.mode 5 j m + 2 ^ 64 ≤ K.α) :
    K.mode 5 j (m + 1) = -K.mode 5 j m + 2 * K.trigWord 1 (2 * m + 3) j := by
  have h : K.modeNat 5 j (m + 1) =
      2 * K.α + 2 * K.rawTrig 1 (2 * m + 3) j - (K.modeNat 5 j m + 2 ^ 64) := by
    rw [modeNat_five, modeNat_five]; rfl
  unfold mode at hα ⊢
  unfold trigWord
  rw [h]
  omega

/-- With an offset covering the trigonometric range, transform 6 is exactly the stored odd-frequency
sine word used by table rows. -/
theorem mode_six (hα : 2 ^ 63 ≤ K.α) (j m : ℕ) :
    K.mode 6 j m = K.trigWord 1 (2 * m + 1) j := by
  have h : K.modeNat 6 j m = K.rawTrig 1 (2 * m + 1) j + (K.α - 2 ^ 63) := by
    unfold modeNat
    rw [show Nat.beq 6 0 = false from rfl, Bool.cond_false, show Nat.beq 6 1 = false from rfl,
      Bool.cond_false, show Nat.beq 6 2 = false from rfl, Bool.cond_false,
      show Nat.beq 6 3 = false from rfl, Bool.cond_false, show Nat.beq 6 4 = false from rfl,
      Bool.cond_false, show Nat.beq 6 5 = false from rfl, Bool.cond_false]
    rfl
  unfold mode trigWord
  rw [h]
  omega

/-- With `α = 2^82`, every mode value of index `m ≤ 301` is at most `2^73`. -/
theorem natAbs_mode_le (hα : K.α = 2 ^ 82) {tr m : ℕ} (htr : tr < 7) (hm : m ≤ 301) (j : ℕ) :
    (K.mode tr j m).natAbs ≤ 2 ^ 73 := by
  have hw : ∀ i f, (K.trigWord i f j).natAbs ≤ 2 ^ 63 := fun i f ↦ K.natAbs_trigWord_le i f j
  interval_cases tr
  · rw [mode_zero (by rw [hα]; norm_num)]
    exact (hw 0 _).trans (by norm_num)
  · rw [mode_one (by rw [hα]; nlinarith), Int.natAbs_mul]
    have h1 : (-(2 * (m : ℤ) + 1)).natAbs = 2 * m + 1 := by omega
    rw [h1]
    calc (2 * m + 1) * (K.trigWord 1 (2 * m + 1) j).natAbs ≤ 603 * 2 ^ 63 :=
          Nat.mul_le_mul (by omega) (hw 1 _)
      _ ≤ 2 ^ 73 := by norm_num
  · rw [mode_two (by rw [hα]; nlinarith)]
    have h1 := hw 0 (2 * m + 1)
    have h2 : ((2 * m + 1) ^ 2 : ℕ) ≤ 603 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : |(-(2 * (m : ℤ) + 1) ^ 2 * K.trigWord 0 (2 * m + 1) j)| ≤ 603 ^ 2 * 2 ^ 63 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * m + 1)]
      have : |K.trigWord 0 (2 * m + 1) j| ≤ 2 ^ 63 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have h2' : ((2 * (m : ℤ) + 1) ^ 2) ≤ 603 ^ 2 := by exact_mod_cast h2
      nlinarith [abs_nonneg (K.trigWord 0 (2 * m + 1) j)]
    have h4 := abs_le.mp h3
    have : |(-(2 * (m : ℤ) + 1) ^ 2 * K.trigWord 0 (2 * m + 1) j + 2 ^ 11) / 2 ^ 12| ≤ 2 ^ 73 := by
      rw [abs_le]
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h4.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h4.2])
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · rw [mode_three (by rw [hα]; norm_num)]
    exact (hw 1 _).trans (by norm_num)
  · rw [mode_four (by rw [hα]; nlinarith), Int.natAbs_mul]
    have h1 : ((2 * (m : ℤ) + 2)).natAbs = 2 * m + 2 := by omega
    rw [h1]
    calc (2 * m + 2) * (K.trigWord 0 (2 * m + 2) j).natAbs ≤ 604 * 2 ^ 63 :=
          Nat.mul_le_mul (by omega) (hw 0 _)
      _ ≤ 2 ^ 73 := by norm_num
  · have key : ∀ n ≤ 301, (K.mode 5 j n).natAbs ≤ 2 * (n + 1) * 2 ^ 63 := by
      intro n hn
      induction n with
      | zero =>
        rw [mode_five_zero (by rw [hα]; norm_num), Int.natAbs_mul]
        have := hw 1 1
        simp only [Int.reduceAbs] at *
        omega
      | succ n ih =>
        have ih' := ih (by omega)
        have hle : K.mode 5 j n + 2 ^ 64 ≤ K.α := by
          rw [hα]
          have : K.mode 5 j n ≤ (2 * (n + 1) * 2 ^ 63 : ℕ) := by
            have := Int.le_natAbs (a := K.mode 5 j n)
            exact this.trans (by exact_mod_cast ih')
          push_cast at this ⊢
          have hn' : (n : ℤ) ≤ 300 := by exact_mod_cast (show n ≤ 300 by omega)
          nlinarith
        rw [mode_five_succ hle]
        have h2 := hw 1 (2 * n + 3)
        have : (-K.mode 5 j n + 2 * K.trigWord 1 (2 * n + 3) j).natAbs ≤
            (K.mode 5 j n).natAbs + 2 * (K.trigWord 1 (2 * n + 3) j).natAbs := by
          have := Int.natAbs_add_le (-K.mode 5 j n) (2 * K.trigWord 1 (2 * n + 3) j)
          rw [Int.natAbs_neg, Int.natAbs_mul] at this
          simpa using this
        nlinarith
    calc (K.mode 5 j m).natAbs ≤ 2 * (m + 1) * 2 ^ 63 := key m hm
      _ ≤ 2 * 302 * 2 ^ 63 := by gcongr; omega
      _ ≤ 2 ^ 73 := by norm_num
  · rw [mode_six (by rw [hα]; norm_num)]
    exact (hw 1 _).trans (by norm_num)

/-- The data row `m` of the source `src` (stored from the last). -/
def dataRow (src m : ℕ) : ℕ := (K.data src).getD (K.nrows src - 1 - m) 0

/-- The data of a source: the right number of rows, the stored sum, every row of `F L` slots of
width `w₁` with entries at most `2^44`. -/
structure DataSpec (src : ℕ) : Prop where
  /-- The stored field source has exactly `nrows src` rows, in reverse radial order. -/
  length : (K.data src).length = K.nrows src
  /-- The cached field-source sum equals the sum of its packed rows. -/
  sum : K.dataSum src = listRowSum (K.data src)
  /-- Each radial data row fits in `F * L` slots of width `w₁`, with no higher slots. -/
  lt : ∀ m < K.nrows src, K.dataRow src m < 2 ^ (K.w₁ * (K.F * K.L))
  /-- Every signed data coefficient has absolute value at most `2^44`. -/
  bound : ∀ m < K.nrows src, ∀ k < K.F * K.L, (signedSlot K.w₁ k (K.dataRow src m)).natAbs ≤ 2 ^ 44

/-- **The first-stage combinations.** The slots of `stageComb src tr j` are the combinations of
the data slots with the mode values, when they fit. -/
theorem signedSlot_stageComb {src tr j : ℕ} (hD : K.DataSpec src)
    (hfit : ∀ k < K.F * K.L, FitsSlot K.w₁
      (∑ m ∈ range (K.nrows src), K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m)))
    {k : ℕ} (hk : k < K.F * K.L) :
    signedSlot K.w₁ k (K.stageComb src tr j) =
      ∑ m ∈ range (K.nrows src), K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m) := by
  unfold stageComb
  rw [hD.sum, packedRevComb_eq _ _ _ _ hD.length]
  exact signedSlot_packedRowCombination hD.lt hfit hk

/-- The combination fits when `w₁ = 128`, `α = 2^82` and there are at most `302` rows. -/
theorem fitsSlot_stage {src tr j : ℕ} (hD : K.DataSpec src) (hw : K.w₁ = 128) (hα : K.α = 2 ^ 82)
    (htr : tr < 7) (hn : K.nrows src ≤ 302) {k : ℕ} (hk : k < K.F * K.L) :
    FitsSlot K.w₁
      (∑ m ∈ range (K.nrows src), K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m)) := by
  rw [hw]
  refine fitsSlot_sum_mul (a := 2 ^ 73) (b := 2 ^ 44)
    (fun m hm ↦ natAbs_mode_le hα htr (by omega) j) (fun m hm ↦ hw ▸ hD.bound m hm k hk) ?_
  calc 2 * K.nrows src * 2 ^ 73 * 2 ^ 44 ≤ 2 * 302 * 2 ^ 73 * 2 ^ 44 := by gcongr
    _ < 2 ^ 128 := by norm_num

/-! ### Spreading -/

/-- A row of `n ≤ 2^p` slots of width `w`, spread to width `W ≥ w`: the packed row of its slots. -/
theorem spread_eq_packSlots {w W p n x : ℕ} (hW : w ≤ W) (hn : n ≤ 2 ^ p)
    (hx : x < 2 ^ (w * n)) : spread w W p x = packSlots W n fun l ↦ slot w l x := by
  have hx' : x < 2 ^ (w * 2 ^ p) :=
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn))
  have hzero : ∀ q, n ≤ q → q < 2 ^ p → slot w q x = 0 := fun q hq _ ↦ by
    rw [slot_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ hq))), Nat.zero_mod]
  conv_lhs => rw [← packSlots_slot hx']
  rw [spread_packSlots hW (fun k ↦ slot_lt w k x), packSlots_of_zero hn hzero]

/-- Spreading a row to a wider slot width preserves its number of occupied slots when the spreading
capacity covers the row length. -/
theorem spread_lt {w W p n x : ℕ} (hW : w ≤ W) (hn : n ≤ 2 ^ p)
    (hx : x < 2 ^ (w * n)) : spread w W p x < 2 ^ (W * n) := by
  rw [spread_eq_packSlots hW hn hx]
  exact packSlots_lt fun k _ ↦ lt_of_lt_of_le (slot_lt w k x)
    (Nat.pow_le_pow_right (by norm_num) hW)

/-- Within the original row length, spreading to wider slots preserves each unsigned slot exactly,
without reordering coefficients. -/
theorem slot_spread {w W p n x : ℕ} (hW : w ≤ W) (hn : n ≤ 2 ^ p)
    (hx : x < 2 ^ (w * n)) {l : ℕ} (hl : l < n) : slot W l (spread w W p x) = slot w l x := by
  rw [spread_eq_packSlots hW hn hx, slot_packed_eq (fun k _ ↦ lt_of_lt_of_le (slot_lt w k x)
    (Nat.pow_le_pow_right (by norm_num) hW)), ite_eq_left hl]

/-- The widths and offsets of the first half of the program. -/
structure ParamSpec : Prop where
  /-- Field data and first-stage values use signed slots of width 128. -/
  w₁ : K.w₁ = 128
  /-- Rounded field scalar rows use slots of width 192. -/
  Ws : K.Ws = 192
  /-- Each field has 150 angular columns. -/
  L : K.L = 150
  /-- Scalar-row spreading has capacity `2^8` slots for the 150 columns. -/
  lg : K.lg = 8
  /-- Rounded field scalars are stored with offset `2^84`. -/
  β₀ : K.β₀ = 2 ^ 84
  /-- Field mode values are biased by `2^82` before the first-stage combination. -/
  α : K.α = 2 ^ 82
  /-- Field family and series rows use slots of width 160. -/
  W : K.W = 160
  /-- The odd residual program carries 25 fields in each data row. -/
  F : K.F = 25

/-- The signed first-stage value of the vector `v` of the field `a` at the column `l`. -/
def stageVal (st : ℕ → ℕ) (a v l : ℕ) : ℤ := signedSlot K.w₁ (K.L * a + l) (st v)

/-! ### The first-stage vectors -/

/-- The source of the first-stage vector `v`. -/
def vSrc (v : ℕ) : ℕ := if v < 9 then v / 3 else if v < 12 then 3 else v - 8

/-- The transform of the first-stage vector `v`. -/
def vTr (v : ℕ) : ℕ := if v < 9 then v % 3 else if v < 12 then v - 6 else 6

/-- Each of the fifteen residual first-stage vectors is the source/transform combination selected by
`vSrc` and `vTr`. -/
theorem stage1_eq {v : ℕ} (hv : v < 15) (j : ℕ) :
    K.stage1 v j = K.stageComb (vSrc v) (vTr v) j := by
  interval_cases v <;> simp [stage1, vSrc, vTr]

/-- Every one of the fifteen named stage vectors selects one of the seven source arrays. -/
theorem vSrc_lt {v : ℕ} (hv : v < 15) : vSrc v < 7 := by unfold vSrc; split_ifs <;> omega

/-- Every one of the fifteen named stage vectors selects one of the seven mode transforms. -/
theorem vTr_lt {v : ℕ} (hv : v < 15) : vTr v < 7 := by unfold vTr; split_ifs <;> omega

/-- The sum of `|mode| |data|` over the rows of a source: at most `302 · 2^73 · 2^44`. -/
theorem natAbs_stageSum_le {src tr j : ℕ} (hD : K.DataSpec src) (hα : K.α = 2 ^ 82)
    (htr : tr < 7) (hn : K.nrows src ≤ 302) {k : ℕ} (hk : k < K.F * K.L) :
    |∑ m ∈ range (K.nrows src), K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m)| ≤
      302 * 2 ^ 73 * 2 ^ 44 := by
  calc |∑ m ∈ range (K.nrows src), K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m)|
      ≤ ∑ m ∈ range (K.nrows src), |K.mode tr j m * signedSlot K.w₁ k (K.dataRow src m)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range (K.nrows src), (2 ^ 73 * 2 ^ 44 : ℤ) := by
        refine sum_le_sum fun m hm ↦ ?_
        have hm' := mem_range.mp hm
        rw [abs_mul]
        have h1 : |K.mode tr j m| ≤ 2 ^ 73 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_mode_le hα htr (by omega) j
        have h2 : |signedSlot K.w₁ k (K.dataRow src m)| ≤ 2 ^ 44 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hD.bound m hm' k hk
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ 302 * 2 ^ 73 * 2 ^ 44 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : (K.nrows src : ℤ) ≤ 302 := by exact_mod_cast hn
        nlinarith

/-- **The first-stage values.** -/
theorem stageVal_stage1 (hP : K.ParamSpec) {v : ℕ} (hv : v < 15) (hD : K.DataSpec (vSrc v))
    (hn : K.nrows (vSrc v) ≤ 302) (j : ℕ) {a l : ℕ} (ha : a < K.F) (hl : l < K.L) :
    K.stageVal (fun v ↦ K.stage1 v j) a v l = ∑ m ∈ range (K.nrows (vSrc v)),
      K.mode (vTr v) j m * signedSlot K.w₁ (K.L * a + l) (K.dataRow (vSrc v) m) := by
  have hk : K.L * a + l < K.F * K.L := by
    calc K.L * a + l < K.L * a + K.L := by omega
      _ = K.L * (a + 1) := by ring
      _ ≤ K.L * K.F := Nat.mul_le_mul_left _ ha
      _ = K.F * K.L := by ring
  unfold stageVal
  simp only
  rw [stage1_eq hv, signedSlot_stageComb hD (fun k hk' ↦ fitsSlot_stage hD hP.w₁ hP.α
    (vTr_lt hv) hn hk') hk]

/-- With valid source data and at most 302 rows, every valid field/column first-stage value has
magnitude at most `302*2^117`, combining the mode and data coefficient bounds. -/
theorem natAbs_stageVal_le (hP : K.ParamSpec) {v : ℕ} (hv : v < 15) (hD : K.DataSpec (vSrc v))
    (hn : K.nrows (vSrc v) ≤ 302) (j : ℕ) {a l : ℕ} (ha : a < K.F) (hl : l < K.L) :
    |K.stageVal (fun v ↦ K.stage1 v j) a v l| ≤ 302 * 2 ^ 117 := by
  have hk : K.L * a + l < K.F * K.L := by
    calc K.L * a + l < K.L * a + K.L := by omega
      _ = K.L * (a + 1) := by ring
      _ ≤ K.L * K.F := Nat.mul_le_mul_left _ ha
      _ = K.F * K.L := by ring
  rw [stageVal_stage1 hP hv hD hn j ha hl]
  exact (natAbs_stageSum_le hD hP.α (vTr_lt hv) hn hk).trans (by norm_num)

/-! ### The scalars of the passes -/

/-- Extracting a field block from one of the fifteen stage vectors and spreading its slots gives
exactly the field vector used by the group-scalar program. -/
theorem fieldVec_eq (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 15) :
    K.fieldVec st a v = spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st v)) := by
  interval_cases v <;> rfl

/-- For a valid angular column, a spread field-vector slot is the original stage slot at index
`L*a+l`. -/
theorem slot_fieldVec (hP : K.ParamSpec) (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 15) {l : ℕ}
    (hl : l < K.L) : slot K.Ws l (K.fieldVec st a v) = slot K.w₁ (K.L * a + l) (st v) := by
  rw [fieldVec_eq st a hv, slot_spread (n := K.L)
    (by rw [hP.w₁, hP.Ws]; norm_num) (by rw [hP.L, hP.lg]; norm_num) (slot_lt _ _ _) hl,
    slot_slot_mul hl]

/-- The spread field vector fits in `L` scalar slots under the residual width and capacity
specification. -/
theorem fieldVec_lt (hP : K.ParamSpec) (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 15) :
    K.fieldVec st a v < 2 ^ (K.Ws * K.L) := by
  rw [fieldVec_eq st a hv]
  exact spread_lt (by rw [hP.w₁, hP.Ws]; norm_num)
    (by rw [hP.L, hP.lg]; norm_num) (slot_lt _ _ _)

/-- The recursive coefficient absolute sum equals the sum of the natural absolute values of the list
coefficients, retaining repeated terms. -/
theorem coefAbsSum_eq (cs : List (ℤ × ℕ)) : coefAbsSum cs = (cs.map fun c ↦ c.1.natAbs).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => change c.1.natAbs + coefAbsSum cs = _; rw [ih]; simp

/-- The positive and negative parts of the coefficients of a program add up to their absolute
sum, whatever the vectors. -/
theorem coefSum_toNat (cs : List (ℤ × ℕ)) (x : ℤ × ℕ → ℕ) :
    coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, x c)) +
      coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, x c)) = coefAbsSum cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c.1.toNat + coefPosSum _) + ((-c.1).toNat + coefNegSum _) = c.1.natAbs + coefAbsSum cs
    rw [← ih]
    omega

/-- **The scalars of a pass group.** Slot `l` of `groupScalars st a cs` is the combination of the
first-stage values of its vectors at the column `l`, rounded from `2^99`, offset by `β₀`. -/
theorem slot_groupScalars (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)}
    (hcs : ∀ c ∈ cs, c.2 < 15) (hc : coefAbsSum cs ≤ 2 ^ 54) {l : ℕ} (hl : l < K.L) :
    (slot K.Ws l (K.groupScalars st a cs) : ℤ) =
      ((cs.map fun c ↦ c.1 * K.stageVal st a c.2 l).sum + 2 ^ 98) / 2 ^ 99 + K.β₀ := by
  have hsum := coefSum_toNat cs (fun c ↦ K.fieldVec st a c.2)
  have hβ : (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2)) +
      coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2))) *
      2 ^ (K.w₁ - 1) ≤ K.β₀ * 2 ^ 99 := by
    rw [hsum, hP.w₁, hP.β₀]
    calc coefAbsSum cs * 2 ^ (128 - 1) ≤ 2 ^ 54 * 2 ^ 127 := by gcongr
      _ ≤ 2 ^ 84 * 2 ^ 99 := by norm_num
  have hfit : 2 ^ (99 - 1) + K.β₀ * 2 ^ 99 +
      (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2)) +
        coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2))) *
      2 ^ K.w₁ < 2 ^ K.Ws := by
    rw [hsum, hP.w₁, hP.β₀, hP.Ws]
    calc 2 ^ (99 - 1) + 2 ^ 84 * 2 ^ 99 + coefAbsSum cs * 2 ^ 128
        ≤ 2 ^ 98 + 2 ^ 84 * 2 ^ 99 + 2 ^ 54 * 2 ^ 128 := by gcongr
      _ < 2 ^ 192 := by norm_num
  unfold groupScalars
  rw [slot_packedRoundComb (by rw [hP.w₁]; norm_num) (by norm_num) (by rw [hP.Ws]; norm_num)
    (fun c hmem ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      exact fieldVec_lt hP st a (hcs c' hc'))
    (fun c hmem l hl ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      rw [slot_fieldVec hP st a (hcs c' hc') hl]; exact slot_lt _ _ _) hβ hfit hl]
  have hcv : combValueN K.w₁ ((cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2)).map
      fun c ↦ (c.1, c.2.1, slot K.Ws l c.2.2)) =
      (cs.map fun c ↦ c.1 * K.stageVal st a c.2 l).sum := by
    unfold combValueN
    simp only [List.map_map]
    refine congrArg (List.sum (α := ℤ)) (List.map_congr_left fun c hc' ↦ ?_)
    simp only [Function.comp_apply]
    rw [slot_fieldVec hP st a (hcs c hc') hl, stageVal, signedSlot, hP.w₁, slotBias_eq]
    have : ((c.1.toNat : ℤ) - ((-c.1).toNat : ℤ)) = c.1 := by omega
    rw [this]
    norm_num
  rw [hcv]
  push_cast
  rfl

/-! ### The rows of the passes -/

/-- The rows of a field family: one per column, of `famLen f + 1` slots of width `W`, entries at
most `2^70`, with their stored sum. -/
structure FamSpec (f : ℕ) : Prop where
  /-- The field family has one packed row for each angular column. -/
  length : (K.fam f).length = K.L
  /-- The cached field-family sum equals the sum of its packed rows. -/
  sum : K.famSum f = listRowSum (K.fam f)
  /-- Each family row has at most `famLen f + 1` slots, including its low slot, of width `W`. -/
  lt : ∀ l < K.L, (K.fam f).getD l 0 < 2 ^ (K.W * (K.famLen f + 1))
  /-- Every signed family-row coefficient, including the low slot, is bounded by `2^70`. -/
  bound : ∀ l < K.L, ∀ t < K.famLen f + 1,
    (signedSlot K.W t ((K.fam f).getD l 0)).natAbs ≤ 2 ^ 70

/-- The signed scalar of a pass group at the column `l`. -/
def groupScal (st : ℕ → ℕ) (a : ℕ) (cs : List (ℤ × ℕ)) (l : ℕ) : ℤ :=
  ((cs.map fun c ↦ c.1 * K.stageVal st a c.2 l).sum + 2 ^ 98) / 2 ^ 99

/-- A uniform magnitude bound on the referenced vector values bounds their integer linear
combination by the total absolute coefficient sum times that bound. -/
theorem abs_sum_coef_mul_le (cs : List (ℤ × ℕ)) (g : ℕ → ℤ) {B : ℤ}
    (h : ∀ c ∈ cs, |g c.2| ≤ B) :
    |(cs.map fun c ↦ c.1 * g c.2).sum| ≤ ((cs.map fun c ↦ c.1.natAbs).sum : ℤ) * B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have hc1 := h c (List.mem_cons_self ..)
    have ih' := ih (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc'))
    refine (abs_add_le _ _).trans (add_le_add ?_ ih')
    rw [abs_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)

/-- Rounding a group combination by `2^99` bounds its scalar magnitude by its absolute coefficient
sum times `302*2^18`, plus one rounding unit. -/
theorem natAbs_groupScal_le {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)} {l : ℕ}
    (hH : ∀ c ∈ cs, |K.stageVal st a c.2 l| ≤ 302 * 2 ^ 117) :
    |K.groupScal st a cs l| ≤ (coefAbsSum cs : ℤ) * (302 * 2 ^ 18) + 1 := by
  have h1 := abs_sum_coef_mul_le cs (fun v ↦ K.stageVal st a v l) hH
  have h2 : (cs.map fun c ↦ (c.1.natAbs : ℤ)).sum = (coefAbsSum cs : ℤ) := by
    rw [coefAbsSum_eq, Nat.cast_list_sum, List.map_map]; rfl
  rw [h2] at h1
  unfold groupScal
  rw [abs_le] at h1 ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h1.1]
  · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h1.2])

/-- With absolute coefficient sum at most `2^54`, the group scalar magnitude is at most `303*2^72`,
using the common first-stage magnitude bound. -/
theorem natAbs_groupScal_le' {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)}
    (hc : coefAbsSum cs ≤ 2 ^ 54) {l : ℕ}
    (hH : ∀ c ∈ cs, |K.stageVal st a c.2 l| ≤ 302 * 2 ^ 117) :
    |K.groupScal st a cs l| ≤ 303 * 2 ^ 72 := by
  have h := K.natAbs_groupScal_le hH
  have hc' : (coefAbsSum cs : ℤ) ≤ 2 ^ 54 := by exact_mod_cast hc
  linarith

/-- The masking in a packed rounded combination always confines it to the requested number of output
slots at positive width, independently of coefficient sizes. -/
theorem packedRoundComb_lt (W w m k β : ℕ) (cs : List (ℕ × ℕ × ℕ)) (hW : 0 < W) :
    packedRoundComb W w m k β cs < 2 ^ (W * m) := by
  unfold packedRoundComb
  refine lt_of_le_of_lt Nat.and_le_right ?_
  rw [constSlots_eq hW]
  exact (packSlots_lt fun _ _ ↦
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le W k)))

/-- For valid vector indices and coefficient sum at most `2^54`, removing the group-scalar offset
yields the signed integer combination rounded by `2^99`. -/
theorem groupScal_eq (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)}
    (hcs : ∀ c ∈ cs, c.2 < 15) (hc : coefAbsSum cs ≤ 2 ^ 54) {l : ℕ} (hl : l < K.L) :
    (slot K.Ws l (K.groupScalars st a cs) : ℤ) - K.β₀ = K.groupScal st a cs l := by
  rw [slot_groupScalars hP hcs hc hl, groupScal]
  ring

/-- The hypotheses on a pass group: vectors among the fifteen, coefficients summing to at most
`2^54`, first-stage values at most `302 * 2^117` on its columns. -/
structure GroupSpec (st : ℕ → ℕ) (a : ℕ) (g : PassGroup) : Prop where
  /-- Every group term selects one of the fifteen field first-stage vectors. -/
  vec : ∀ c ∈ g.1, c.2 < 15
  /-- The sum of the absolute values of the group coefficients is at most `2^54`. -/
  coef : coefAbsSum g.1 ≤ 2 ^ 54
  /-- Every selected signed first-stage value is bounded by `302 * 2^117` on all angular columns. -/
  stage : ∀ l < K.L, ∀ c ∈ g.1, |K.stageVal st a c.2 l| ≤ 302 * 2 ^ 117

private theorem groupRow_eq (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) :
    K.groupRow st a g = packedRowCombination K.W (K.famLen g.2 + 1) K.L K.β₀
      (fun l ↦ slot K.Ws l (K.groupScalars st a g.1)) (fun l ↦ (K.fam g.2).getD l 0) := by
  have hS : K.groupScalars st a g.1 < 2 ^ (K.Ws * K.L) :=
    packedRoundComb_lt _ _ _ _ _ _ (by rw [hP.Ws]; norm_num)
  have hslot : ∀ l < K.L, slot K.Ws l (K.groupScalars st a g.1) ≤ 2 ^ 85 := by
    intro l hl
    have h1 := K.groupScal_eq hP (st := st) (a := a) hG.vec hG.coef hl
    have h2 := K.natAbs_groupScal_le' hG.coef (hG.stage l hl)
    rw [hP.β₀] at h1
    have : (slot K.Ws l (K.groupScalars st a g.1) : ℤ) ≤ 2 ^ 85 := by
      rw [abs_le] at h2; push_cast at h1; linarith [h2.2]
    exact_mod_cast this
  have hsum : ∑ l ∈ range K.L, slot K.Ws l (K.groupScalars st a g.1) < 2 ^ K.Ws - 1 := by
    calc ∑ l ∈ range K.L, slot K.Ws l (K.groupScalars st a g.1)
        ≤ ∑ _l ∈ range K.L, 2 ^ 85 := sum_le_sum fun l hl ↦ hslot l (mem_range.mp hl)
      _ < 2 ^ K.Ws - 1 := by rw [sum_const, card_range, smul_eq_mul, hP.L, hP.Ws]; norm_num
  unfold groupRow
  rw [hF.sum]
  exact packedSlotComb_eq _ _ _ _ hF.length hS hsum

/-- The bound of the slots of a group row from the coefficient sum `C` of the group. -/
def rowBound (C : ℕ) : ℤ := 150 * ((C : ℤ) * (302 * 2 ^ 18) + 1) * 2 ^ 70

private theorem groupRow_fit (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) {t : ℕ} (ht : t < K.famLen g.2 + 1) :
    |∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)| ≤
      rowBound (coefAbsSum g.1) := by
  calc |∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)|
      ≤ ∑ l ∈ range K.L, |K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range K.L, (((coefAbsSum g.1 : ℤ) * (302 * 2 ^ 18) + 1) * 2 ^ 70 : ℤ) := by
        refine sum_le_sum fun l hl ↦ ?_
        have hl' := mem_range.mp hl
        rw [abs_mul]
        have h2 : |signedSlot K.W t ((K.fam g.2).getD l 0)| ≤ 2 ^ 70 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hF.bound l hl' t ht
        exact mul_le_mul (K.natAbs_groupScal_le (hG.stage l hl')) h2 (abs_nonneg _)
          (by positivity)
    _ = rowBound (coefAbsSum g.1) := by
        rw [sum_const, card_range, nsmul_eq_mul, hP.L, rowBound]; push_cast; ring

private theorem groupRow_fits (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) :
    ∀ t < K.famLen g.2 + 1, FitsSlot K.W (∑ l ∈ range K.L,
      ((slot K.Ws l (K.groupScalars st a g.1) : ℕ) - (K.β₀ : ℤ)) *
        signedSlot K.W t ((K.fam g.2).getD l 0)) := by
  intro t ht
  have heq : ∑ l ∈ range K.L, ((slot K.Ws l (K.groupScalars st a g.1) : ℕ) - (K.β₀ : ℤ)) *
      signedSlot K.W t ((K.fam g.2).getD l 0) =
      ∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) :=
    sum_congr rfl fun l hl ↦ by rw [K.groupScal_eq hP hG.vec hG.coef (mem_range.mp hl)]
  have h := K.groupRow_fit hP hF hG ht
  have hc : (coefAbsSum g.1 : ℤ) ≤ 2 ^ 54 := by exact_mod_cast hG.coef
  have hb : rowBound (coefAbsSum g.1) ≤ 150 * (303 * 2 ^ 72) * 2 ^ 70 := by
    unfold rowBound; nlinarith
  rw [heq]
  refine fitsSlot_of_natAbs_le (m := 150 * (303 * 2 ^ 72) * 2 ^ 70) ?_ (by rw [hP.W]; norm_num)
  have h' := h.trans hb
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- **The rows of the pass groups.** Slot `t` of a group row is the combination of slot `t` of
the rows of its family with the scalars of the group. -/
theorem signedSlot_groupRow (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) {t : ℕ} (ht : t < K.famLen g.2 + 1) :
    signedSlot K.W t (K.groupRow st a g) =
      ∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) := by
  rw [K.groupRow_eq hP hF hG, signedSlot_packedRowCombination (fun l hl ↦ hF.lt l hl)
    (K.groupRow_fits hP hF hG) ht]
  exact sum_congr rfl fun l hl ↦ by rw [K.groupScal_eq hP hG.vec hG.coef (mem_range.mp hl)]

/-- A valid residual group row fits in its family length plus one kernel slots; the stage, scalar
and family bounds prevent carries. -/
theorem groupRow_lt (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) :
    K.groupRow st a g < 2 ^ (K.W * (K.famLen g.2 + 1)) := by
  rw [K.groupRow_eq hP hF hG]
  exact packedRowCombination_lt (fun l hl ↦ hF.lt l hl) (K.groupRow_fits hP hF hG)

/-- Every coefficient of a valid group row is bounded by `rowBound` of its coefficient absolute sum,
preserving that dependence for the total-series bound. -/
theorem natAbs_signedSlot_groupRow_le (hP : K.ParamSpec) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : K.GroupSpec st a g) {t : ℕ} (ht : t < K.famLen g.2 + 1) :
    |signedSlot K.W t (K.groupRow st a g)| ≤ rowBound (coefAbsSum g.1) := by
  rw [K.signedSlot_groupRow hP hF hG ht]
  exact K.groupRow_fit hP hF hG ht

/-! ### The field series -/

/-- The signed slot `t` of the series of the groups `prog` from their scalars. -/
def groupSum (st : ℕ → ℕ) (a : ℕ) (prog : List PassGroup) (t : ℕ) : ℤ :=
  (prog.map fun g ↦
    ∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)).sum

/-- The hypotheses on the field series `p` at the node `j`: at most three groups whose coefficient
sums add to at most `2^55`, all on families of the length of the first, every family and group as
in `FamSpec` and `GroupSpec`. -/
structure SeriesSpec (st : ℕ → ℕ) (a j p : ℕ) : Prop where
  /-- The field series combines at most three pass groups. -/
  length : (K.fieldProgram j p).length ≤ 3
  /-- Across all groups, the sum of absolute coefficient sums is at most `2^55`. -/
  coefTotal : ((K.fieldProgram j p).map fun g ↦ coefAbsSum g.1).sum ≤ 2 ^ 55
  /-- Every selected family has the coefficient count of the series family. -/
  famLen : ∀ g ∈ K.fieldProgram j p, K.famLen g.2 = K.famLen (K.seriesFam j p)
  /-- Every selected family satisfies the packed-row length, sum and coefficient bounds of
  `FamSpec`. -/
  fam : ∀ g ∈ K.fieldProgram j p, K.FamSpec g.2
  /-- Each pass group satisfies the fifteen-vector, coefficient-sum and first-stage bounds. -/
  group : ∀ g ∈ K.fieldProgram j p, K.GroupSpec st a g

private theorem sum_rowBound {α : Type*} (xs : List α) (C : α → ℕ) :
    (xs.map fun x ↦ rowBound (C x)) =
      xs.map fun x ↦ 150 * 2 ^ 70 * (302 * 2 ^ 18) * (C x : ℤ) + 150 * 2 ^ 70 := by
  refine List.map_congr_left fun x _ ↦ ?_
  unfold rowBound; ring

private theorem list_sum_affine {α : Type*} (xs : List α) (C : α → ℕ) (u v : ℤ) :
    (xs.map fun x ↦ u * (C x : ℤ) + v).sum = u * ((xs.map C).sum : ℕ) + xs.length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

private theorem seriesRows (hP : K.ParamSpec) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : K.SeriesSpec st a j p) {t : ℕ} (ht : t < K.famLen (K.seriesFam j p) + 1) :
    (∀ r ∈ (K.fieldProgram j p).map (K.groupRow st a),
      r < 2 ^ (K.W * (K.famLen (K.seriesFam j p) + 1))) ∧
    ((K.fieldProgram j p).map (K.groupRow st a)).map (signedSlot K.W t) =
      (K.fieldProgram j p).map fun g ↦
        ∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    rw [← hS.famLen g hg]
    exact K.groupRow_lt hP (hS.fam g hg) (hS.group g hg)
  · rw [List.map_map]
    refine List.map_congr_left fun g hg ↦ ?_
    exact K.signedSlot_groupRow hP (hS.fam g hg) (hS.group g hg) (by rw [hS.famLen g hg]; exact ht)

/-- The bound of the slots of a field series. -/
def seriesBound : ℤ := 150 * 2 ^ 70 * (302 * 2 ^ 18) * 2 ^ 55 + 3 * (150 * 2 ^ 70)

private theorem series_fits (hP : K.ParamSpec) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : K.SeriesSpec st a j p) {t : ℕ} (ht : t < K.famLen (K.seriesFam j p) + 1) :
    |K.groupSum st a (K.fieldProgram j p) t| ≤ seriesBound := by
  have h := abs_list_sum_le_int (K.fieldProgram j p) (fun g ↦
    ∑ l ∈ range K.L, K.groupScal st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0))
    (fun g ↦ rowBound (coefAbsSum g.1)) fun g hg ↦ by
      have := K.natAbs_signedSlot_groupRow_le hP (hS.fam g hg) (hS.group g hg)
        (by rw [hS.famLen g hg]; exact ht)
      rwa [K.signedSlot_groupRow hP (hS.fam g hg) (hS.group g hg)
        (by rw [hS.famLen g hg]; exact ht)] at this
  rw [sum_rowBound, list_sum_affine] at h
  have hl : ((K.fieldProgram j p).length : ℤ) ≤ 3 := by exact_mod_cast hS.length
  have hc : (((K.fieldProgram j p).map fun g ↦ coefAbsSum g.1).sum : ℤ) ≤ 2 ^ 55 := by
    exact_mod_cast hS.coefTotal
  refine h.trans ?_
  unfold seriesBound
  nlinarith

private theorem series_fitsSlot (hP : K.ParamSpec) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : K.SeriesSpec st a j p) : ∀ t < K.famLen (K.seriesFam j p) + 1,
      FitsSlot K.W (((K.fieldProgram j p).map (K.groupRow st a)).map (signedSlot K.W t)).sum := by
  intro t ht
  rw [(K.seriesRows hP hS ht).2]
  refine fitsSlot_of_natAbs_le (m := seriesBound.toNat) ?_ (by rw [hP.W, seriesBound]; norm_num)
  have h := K.series_fits hP hS ht
  unfold groupSum at h
  rw [Int.abs_eq_natAbs] at h
  have hB : ((seriesBound.toNat : ℕ) : ℤ) = seriesBound :=
    Int.toNat_of_nonneg (by unfold seriesBound; norm_num)
  rw [← hB] at h
  exact_mod_cast h

/-- **The field series.** Slot `t` of the field series is the sum over its groups of the
combinations of the rows of their families with their scalars. -/
theorem signedSlot_fieldSeriesOf (hP : K.ParamSpec) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : K.SeriesSpec st a j p) {t : ℕ} (ht : t < K.famLen (K.seriesFam j p) + 1) :
    signedSlot K.W t (K.fieldSeriesOf st a j p) = K.groupSum st a (K.fieldProgram j p) t := by
  unfold fieldSeriesOf
  rw [signedSlot_biasedRowsSum (K.seriesRows hP hS ht).1 (K.series_fitsSlot hP hS) ht,
    (K.seriesRows hP hS ht).2]
  rfl

/-- A valid field series fits in its family length plus one slots, using its compatible groups, at
most three rounding allowances and total coefficient sum at most `2^55`. -/
theorem fieldSeriesOf_lt (hP : K.ParamSpec) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : K.SeriesSpec st a j p) :
    K.fieldSeriesOf st a j p < 2 ^ (K.W * (K.famLen (K.seriesFam j p) + 1)) :=
  biasedRowsSum_lt (K.seriesRows hP hS (t := 0) (by omega)).1 (K.series_fitsSlot hP hS)

end ResidualKernel

end NavierStokes.Nonuniqueness.Determinant
