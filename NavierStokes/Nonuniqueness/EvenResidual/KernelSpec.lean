/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Kernel
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The field half of the even residual kernel as integer arithmetic

The biased natural mode values `evModeNat` are the signed values `evMode` plus `α`, with the
stored trigonometric words `trigWord`: the even sines and `(2m+2)` times the even cosines (the
modes `3` and `4` of the residual kernel), minus `(2m+2)²` times the even sines rounded to `2^50`,
the recursions of the quotients `sin ((2m+2)β) / sin β` and `cos ((2m+1)β) / cos β`, minus
`(2m+1)` times the odd sines (the mode `1`) and the cosines `cos (2mβ)` (`evMode_zero` to
`evMode_six`), all at most `2^73` when `α = 2^82` (`natAbs_evMode_le`). With data rows of slots at
most `2^44` (`EvDataSpec`), the slots of the seventeen first-stage vectors are the combinations of
the data slots with the mode values (`evStageVal_evStage1`). The scalars of a pass group are these
values combined with the coefficients of the group and rounded from `2^83` (`slot_evGroupScalars`,
`evGroupScal`); with scalars within `2^80` of their offset and family rows of entries at most `2^70`
the slots of a group row are the combinations of the family rows with the scalars
(`signedSlot_evGroupRow`), and the slots of a field series the sums over its groups
(`signedSlot_evFieldSeriesOf`, under `EvSeriesSpec`: at most three groups).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualKernel (trigWord mode mode_one mode_three
  mode_four natAbs_trigWord_le rawTrig_lt FamSpec PassGroup coefAbsSum coefAbsSum_eq
  spread_eq_packSlots spread_lt slot_spread abs_sum_coef_mul_le packedRoundComb_lt)

variable {K : ResidualKernel}

/-! ### Mode values -/

/-- The signed mode values of the even transforms. -/
def evMode (K : ResidualKernel) (tr j m : ℕ) : ℤ := (evModeNat K tr j m : ℤ) - K.α

/-- When the mode offset covers the signed trigonometric range, subtracting it from transform 0
recovers the stored sine word at frequency `2*m+2`. -/
theorem evMode_zero (hα : 2 ^ 63 ≤ K.α) (j m : ℕ) :
    evMode K 0 j m = K.trigWord 1 (2 * m + 2) j := by
  have h : evModeNat K 0 j m = K.modeNat 3 j m := by
    unfold evModeNat; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
  unfold evMode; rw [h]; exact mode_three hα j m

/-- With enough offset to prevent natural subtraction from truncating, transform 1 is the stored
cosine at frequency `2*m+2` multiplied by that frequency. -/
theorem evMode_one {m : ℕ} (hα : (2 * m + 2) * 2 ^ 63 ≤ K.α) (j : ℕ) :
    evMode K 1 j m = (2 * m + 2) * K.trigWord 0 (2 * m + 2) j := by
  have h : evModeNat K 1 j m = K.modeNat 4 j m := by
    unfold evModeNat; rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false,
        show Nat.beq 1 1 = true from rfl, Bool.cond_true]
  unfold evMode; rw [h]; exact mode_four hα j

/-- Under the stated offset bound, transform 2 is the negative squared-frequency sine word rounded
by adding `2^11` and dividing by `2^12`. -/
theorem evMode_two {m : ℕ} (hα : (2 * m + 2) ^ 2 * 2 ^ 63 ≤ K.α * 2 ^ 12) (j : ℕ) :
    evMode K 2 j m = (-(2 * m + 2) ^ 2 * K.trigWord 1 (2 * m + 2) j + 2 ^ 11) / 2 ^ 12 := by
  have hr := K.rawTrig_lt 1 (2 * m + 2) j
  have hle : (2 * m + 2) ^ 2 * K.rawTrig 1 (2 * m + 2) j ≤
      (2 * m + 2) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) := by nlinarith
  have h : evModeNat K 2 j m = ((2 * m + 2) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) -
      (2 * m + 2) ^ 2 * K.rawTrig 1 (2 * m + 2) j) / 2 ^ 12 := by
    unfold evModeNat; rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false,
        show Nat.beq 2 1 = false from rfl, Bool.cond_false, show Nat.beq 2 2 = true from rfl,
        Bool.cond_true]; rfl
  unfold evMode trigWord
  rw [h, Int.natCast_div, Nat.cast_sub hle]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show ((2 * m + 2 : ℤ) ^ 2 * 2 ^ 63 + (2 ^ 11 + K.α * 2 ^ 12) -
      (2 * m + 2) ^ 2 * K.rawTrig 1 (2 * m + 2) j) =
      (-(2 * m + 2) ^ 2 * ((K.rawTrig 1 (2 * m + 2) j : ℤ) - 2 ^ 63) + 2 ^ 11) + K.α * 2 ^ 12 by
    ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

/-- Transform 3 selects the natural-number recurrence for the even-sine quotient; its signed
recurrence is obtained after removing the offset. -/
theorem evModeNat_three (j m : ℕ) : evModeNat K 3 j m = evModeNat.sinQuotNat K j m := by
  unfold evModeNat; rw [show Nat.beq 3 0 = false from rfl, Bool.cond_false,
      show Nat.beq 3 1 = false from rfl, Bool.cond_false, show Nat.beq 3 2 = false from rfl,
      Bool.cond_false, show Nat.beq 3 3 = true from rfl, Bool.cond_true]

/-- Transform 5 selects the natural-number recurrence for the odd-cosine quotient, whose initial
signed value represents one at scale `2^62`. -/
theorem evModeNat_five (j m : ℕ) : evModeNat K 5 j m = evModeNat.cosQuotNat K j m := by
  unfold evModeNat; rw [show Nat.beq 5 0 = false from rfl, Bool.cond_false,
      show Nat.beq 5 1 = false from rfl, Bool.cond_false, show Nat.beq 5 2 = false from rfl,
      Bool.cond_false, show Nat.beq 5 3 = false from rfl, Bool.cond_false,
      show Nat.beq 5 4 = false from rfl, Bool.cond_false, show Nat.beq 5 5 = true from rfl,
      Bool.cond_true]

/-- The quotient recursion of the signed values `D_0 = 2 c_1`. -/
theorem evMode_three_zero (hα : 2 ^ 64 ≤ K.α) (j : ℕ) :
    evMode K 3 j 0 = 2 * K.trigWord 0 1 j := by
  have h : evModeNat K 3 j 0 = 2 * K.rawTrig 0 1 j + K.α - 2 ^ 64 := by
    rw [evModeNat_three]; rfl
  unfold evMode trigWord
  rw [h]
  omega

/-- `D_{m+1} = D_m + 2 c_{2m+3}`. -/
theorem evMode_three_succ {j m : ℕ}
    (hα : 2 ^ 64 ≤ (evMode K 3 j m + K.α) + 2 * K.rawTrig 0 (2 * m + 3) j) :
    evMode K 3 j (m + 1) = evMode K 3 j m + 2 * K.trigWord 0 (2 * m + 3) j := by
  have h : evModeNat K 3 j (m + 1) =
      evModeNat K 3 j m + 2 * K.rawTrig 0 (2 * m + 3) j - 2 ^ 64 := by
    rw [evModeNat_three, evModeNat_three]; rfl
  unfold evMode at hα ⊢
  unfold trigWord
  rw [h]
  omega

/-- `Q_0 = 1` at `2^62`. -/
theorem evMode_five_zero (j : ℕ) : evMode K 5 j 0 = 2 ^ 62 := by
  have h : evModeNat K 5 j 0 = K.α + 2 ^ 62 := by
    rw [evModeNat_five]; rfl
  unfold evMode; rw [h]; push_cast; ring

/-- `Q_{m+1} = -Q_m + 2 c_{2m+2}`. -/
theorem evMode_five_succ {j m : ℕ} (hα : evMode K 5 j m + 2 ^ 64 ≤ K.α) :
    evMode K 5 j (m + 1) = -evMode K 5 j m + 2 * K.trigWord 0 (2 * m + 2) j := by
  have h : evModeNat K 5 j (m + 1) =
      2 * K.α + 2 * K.rawTrig 0 (2 * m + 2) j - (evModeNat K 5 j m + 2 ^ 64) := by
    rw [evModeNat_five, evModeNat_five]; rfl
  unfold evMode at hα ⊢
  unfold trigWord
  rw [h]
  omega

/-- Under the frequency-dependent offset bound, transform 4 is the negative odd-frequency sine word
multiplied by `2*m+1`, representing the pressure-mode derivative. -/
theorem evMode_four {m : ℕ} (hα : (2 * m + 1) * 2 ^ 63 ≤ K.α) (j : ℕ) :
    evMode K 4 j m = -(2 * m + 1) * K.trigWord 1 (2 * m + 1) j := by
  have h : evModeNat K 4 j m = K.modeNat 1 j m := by
    unfold evModeNat; rw [show Nat.beq 4 0 = false from rfl, Bool.cond_false,
        show Nat.beq 4 1 = false from rfl, Bool.cond_false, show Nat.beq 4 2 = false from rfl,
        Bool.cond_false, show Nat.beq 4 3 = false from rfl, Bool.cond_false,
        show Nat.beq 4 4 = true from rfl, Bool.cond_true]
  unfold evMode; rw [h]; exact mode_one hα j

/-- When the offset covers a trigonometric word, transform 6 is exactly the stored cosine at the
even frequency `2*m`. -/
theorem evMode_six (hα : 2 ^ 63 ≤ K.α) (j m : ℕ) :
    evMode K 6 j m = K.trigWord 0 (2 * m) j := by
  have h : evModeNat K 6 j m = K.rawTrig 0 (2 * m) j + (K.α - 2 ^ 63) := by
    unfold evModeNat; rw [show Nat.beq 6 0 = false from rfl, Bool.cond_false,
        show Nat.beq 6 1 = false from rfl, Bool.cond_false, show Nat.beq 6 2 = false from rfl,
        Bool.cond_false, show Nat.beq 6 3 = false from rfl, Bool.cond_false,
        show Nat.beq 6 4 = false from rfl, Bool.cond_false, show Nat.beq 6 5 = false from rfl,
        Bool.cond_false]; rfl
  unfold evMode trigWord
  rw [h]
  omega

private theorem natAbs_two_mul_word (w : ℤ) (h : w.natAbs ≤ 2 ^ 63) : (2 * w).natAbs ≤ 2 * 2 ^ 63 :=
  by rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul_left 2 h

/-- With `α = 2^82`, every even mode value of index `m ≤ 301` is at most `2^73`. -/
theorem natAbs_evMode_le (hα : K.α = 2 ^ 82) {tr m : ℕ} (htr : tr < 7) (hm : m ≤ 301) (j : ℕ) :
    (evMode K tr j m).natAbs ≤ 2 ^ 73 := by
  have hw : ∀ i f, (K.trigWord i f j).natAbs ≤ 2 ^ 63 := fun i f ↦ K.natAbs_trigWord_le i f j
  interval_cases tr
  · rw [evMode_zero (by rw [hα]; norm_num)]
    exact (hw 1 _).trans (by norm_num)
  · rw [evMode_one (by rw [hα]; nlinarith), Int.natAbs_mul]
    have h1 : ((2 * (m : ℤ) + 2)).natAbs = 2 * m + 2 := by omega
    rw [h1]
    calc (2 * m + 2) * (K.trigWord 0 (2 * m + 2) j).natAbs ≤ 604 * 2 ^ 63 :=
          Nat.mul_le_mul (by omega) (hw 0 _)
      _ ≤ 2 ^ 73 := by norm_num
  · rw [evMode_two (by rw [hα]; nlinarith)]
    have h1 := hw 1 (2 * m + 2)
    have h2 : ((2 * m + 2) ^ 2 : ℕ) ≤ 604 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : |(-(2 * (m : ℤ) + 2) ^ 2 * K.trigWord 1 (2 * m + 2) j)| ≤ 604 ^ 2 * 2 ^ 63 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * m + 2)]
      have : |K.trigWord 1 (2 * m + 2) j| ≤ 2 ^ 63 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have h2' : ((2 * (m : ℤ) + 2) ^ 2) ≤ 604 ^ 2 := by exact_mod_cast h2
      nlinarith [abs_nonneg (K.trigWord 1 (2 * m + 2) j)]
    have h4 := abs_le.mp h3
    have : |(-(2 * (m : ℤ) + 2) ^ 2 * K.trigWord 1 (2 * m + 2) j + 2 ^ 11) / 2 ^ 12| ≤ 2 ^ 73 := by
      rw [abs_le]
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h4.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h4.2])
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · have key : ∀ n ≤ 301, (evMode K 3 j n).natAbs ≤ 2 * (n + 1) * 2 ^ 63 := by
      intro n hn
      induction n with
      | zero =>
        rw [evMode_three_zero (by rw [hα]; norm_num)]
        have := natAbs_two_mul_word _ (hw 0 1)
        omega
      | succ n ih =>
        have ih' := ih (by omega)
        have hle : 2 ^ 64 ≤ (evMode K 3 j n + K.α) + 2 * K.rawTrig 0 (2 * n + 3) j := by
          rw [hα]
          have h1 : |evMode K 3 j n| ≤ ((2 * (n + 1) * 2 ^ 63 : ℕ) : ℤ) := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast ih'
          have h2 : ((2 * (n + 1) * 2 ^ 63 : ℕ) : ℤ) ≤ 2 * 301 * 2 ^ 63 := by
            have : 2 * (n + 1) * 2 ^ 63 ≤ 2 * 301 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
            exact_mod_cast this
          have h3 : (0 : ℤ) ≤ K.rawTrig 0 (2 * n + 3) j := by positivity
          have h4 := (abs_le.mp h1).1
          push_cast
          linarith
        rw [evMode_three_succ hle]
        have h2 := natAbs_two_mul_word _ (hw 0 (2 * n + 3))
        have := Int.natAbs_add_le (evMode K 3 j n) (2 * K.trigWord 0 (2 * n + 3) j)
        nlinarith
    calc (evMode K 3 j m).natAbs ≤ 2 * (m + 1) * 2 ^ 63 := key m hm
      _ ≤ 2 * 302 * 2 ^ 63 := by gcongr; omega
      _ ≤ 2 ^ 73 := by norm_num
  · rw [evMode_four (by rw [hα]; nlinarith), Int.natAbs_mul]
    have h1 : (-(2 * (m : ℤ) + 1)).natAbs = 2 * m + 1 := by omega
    rw [h1]
    calc (2 * m + 1) * (K.trigWord 1 (2 * m + 1) j).natAbs ≤ 603 * 2 ^ 63 :=
          Nat.mul_le_mul (by omega) (hw 1 _)
      _ ≤ 2 ^ 73 := by norm_num
  · have key : ∀ n ≤ 301, (evMode K 5 j n).natAbs ≤ (2 * n + 1) * 2 ^ 63 := by
      intro n hn
      induction n with
      | zero => rw [evMode_five_zero]; norm_num
      | succ n ih =>
        have ih' := ih (by omega)
        have hle : evMode K 5 j n + 2 ^ 64 ≤ K.α := by
          rw [hα]
          have : evMode K 5 j n ≤ ((2 * n + 1) * 2 ^ 63 : ℕ) := by
            have := Int.le_natAbs (a := evMode K 5 j n)
            exact this.trans (by exact_mod_cast ih')
          push_cast at this ⊢
          have hn' : (n : ℤ) ≤ 300 := by exact_mod_cast (show n ≤ 300 by omega)
          nlinarith
        rw [evMode_five_succ hle]
        have h2 := natAbs_two_mul_word _ (hw 0 (2 * n + 2))
        have : (-evMode K 5 j n + 2 * K.trigWord 0 (2 * n + 2) j).natAbs ≤
            (evMode K 5 j n).natAbs + (2 * K.trigWord 0 (2 * n + 2) j).natAbs := by
          have := Int.natAbs_add_le (-evMode K 5 j n) (2 * K.trigWord 0 (2 * n + 2) j)
          rwa [Int.natAbs_neg] at this
        nlinarith
    calc (evMode K 5 j m).natAbs ≤ (2 * m + 1) * 2 ^ 63 := key m hm
      _ ≤ 603 * 2 ^ 63 := by gcongr; omega
      _ ≤ 2 ^ 73 := by norm_num
  · rw [evMode_six (by rw [hα]; norm_num)]
    exact (hw 0 _).trans (by norm_num)

/-! ### Data rows and the first stage -/

/-- The data row `m` of the source `src` (stored from the last). -/
def evDataRow (K : ResidualKernel) (src m : ℕ) : ℕ := (K.data src).getD (evNrows K src - 1 - m) 0

/-- The data of an even source: the right number of rows, the stored sum, every row of `F L` slots
of width `w₁` with entries at most `2^44`. -/
structure EvDataSpec (K : ResidualKernel) (src : ℕ) : Prop where
  /-- The stored source list has exactly `evNrows K src` rows, in reverse radial order. -/
  length : (K.data src).length = evNrows K src
  /-- The cached source sum is the sum of the stored packed rows. -/
  sum : K.dataSum src = listRowSum (K.data src)
  /-- Each radial row fits in `F * L` slots of width `w₁`, with no higher slots. -/
  lt : ∀ m < evNrows K src, evDataRow K src m < 2 ^ (K.w₁ * (K.F * K.L))
  /-- Every signed data coefficient in those rows has absolute value at most `2^44`. -/
  bound : ∀ m < evNrows K src, ∀ k < K.F * K.L,
    (signedSlot K.w₁ k (evDataRow K src m)).natAbs ≤ 2 ^ 44

/-- **The first-stage combinations.** -/
theorem signedSlot_evStageComb {src tr j : ℕ} (hD : EvDataSpec K src)
    (hfit : ∀ k < K.F * K.L, FitsSlot K.w₁
      (∑ m ∈ range (evNrows K src), evMode K tr j m * signedSlot K.w₁ k (evDataRow K src m)))
    {k : ℕ} (hk : k < K.F * K.L) :
    signedSlot K.w₁ k (evStageComb K src tr j) =
      ∑ m ∈ range (evNrows K src), evMode K tr j m * signedSlot K.w₁ k (evDataRow K src m) := by
  unfold evStageComb
  rw [hD.sum, packedRevComb_eq _ _ _ _ hD.length]
  exact signedSlot_packedRowCombination hD.lt hfit hk

/-- The combination fits when `w₁ = 128`, `α = 2^82` and there are at most `302` rows. -/
theorem fitsSlot_evStage {src tr j : ℕ} (hD : EvDataSpec K src) (hw : K.w₁ = 128)
    (hα : K.α = 2 ^ 82) (htr : tr < 7) (hn : evNrows K src ≤ 302) {k : ℕ} (hk : k < K.F * K.L) :
    FitsSlot K.w₁
      (∑ m ∈ range (evNrows K src), evMode K tr j m * signedSlot K.w₁ k (evDataRow K src m)) := by
  rw [hw]
  refine fitsSlot_sum_mul (a := 2 ^ 73) (b := 2 ^ 44)
    (fun m hm ↦ natAbs_evMode_le hα htr (by omega) j) (fun m hm ↦ hw ▸ hD.bound m hm k hk) ?_
  calc 2 * evNrows K src * 2 ^ 73 * 2 ^ 44 ≤ 2 * 302 * 2 ^ 73 * 2 ^ 44 := by gcongr
    _ < 2 ^ 128 := by norm_num

/-- The widths and offsets of the field half of the even program. -/
structure EvParamSpec (K : ResidualKernel) : Prop where
  /-- Field data and first-stage values use signed slots of width 128. -/
  w₁ : K.w₁ = 128
  /-- Rounded field scalar rows use slots of width 192. -/
  Ws : K.Ws = 192
  /-- Each field has 150 angular columns. -/
  L : K.L = 150
  /-- Scalar-row spreading has capacity `2^8` slots for the 150 columns. -/
  lg : K.lg = 8
  /-- Rounded field scalars are stored with offset `2^98`. -/
  β₀ : K.β₀ = 2 ^ 98
  /-- Field mode values are biased by `2^82` before the first-stage combination. -/
  α : K.α = 2 ^ 82
  /-- Field family and series rows use slots of width 160. -/
  W : K.W = 160
  /-- The even program carries 19 fields in each data row. -/
  F : K.F = 19
  /-- The even field transforms use radial-mode parameter 300. -/
  M : K.M = 300

/-- The even parameter specification bounds every source length by 302, providing a uniform capacity
bound for the first-stage combinations. -/
theorem evNrows_le (hP : EvParamSpec K) (src : ℕ) : evNrows K src ≤ 302 := by
  unfold evNrows; rw [hP.M]; cases Nat.beq src 1 || Nat.ble 4 src <;> simp

/-- The signed first-stage value of the vector `v` of the field `a` at the column `l`. -/
def evStageVal (K : ResidualKernel) (st : ℕ → ℕ) (a v l : ℕ) : ℤ :=
  signedSlot K.w₁ (K.L * a + l) (st v)

/-- The source of the first-stage vector `v`. -/
def evVSrc (v : ℕ) : ℕ := if v < 12 then v / 4 else if v < 14 then 3 else v - 10

/-- The transform of the first-stage vector `v`. -/
def evVTr (v : ℕ) : ℕ := if v < 12 then v % 4 else if v = 12 then 4 else if v = 13 then 5 else 6

/-- Each of the seventeen first-stage vectors is the source/transform combination specified by
`evVSrc` and `evVTr`. -/
theorem evStage1_eq {v : ℕ} (hv : v < 17) (j : ℕ) :
    evStage1 K v j = evStageComb K (evVSrc v) (evVTr v) j := by
  interval_cases v <;> simp [evStage1, evVSrc, evVTr]

/-- The seventeen even first-stage vectors select only the seven valid data sources. -/
theorem evVSrc_lt {v : ℕ} (hv : v < 17) : evVSrc v < 7 := by unfold evVSrc; split_ifs <;> omega

/-- The transform selector always lies below seven, including its table-transform fallback outside
the seventeen named vectors. -/
theorem evVTr_lt (v : ℕ) : evVTr v < 7 := by unfold evVTr; split_ifs <;> omega

private theorem col_lt {a l : ℕ} (ha : a < K.F) (hl : l < K.L) :
    K.L * a + l < K.F * K.L := by
  calc K.L * a + l < K.L * a + K.L := by omega
    _ = K.L * (a + 1) := by ring
    _ ≤ K.L * K.F := Nat.mul_le_mul_left _ ha
    _ = K.F * K.L := by ring

/-- **The first-stage values.** -/
theorem evStageVal_evStage1 (hP : EvParamSpec K) {v : ℕ} (hv : v < 17)
    (hD : EvDataSpec K (evVSrc v)) (j : ℕ) {a l : ℕ} (ha : a < K.F) (hl : l < K.L) :
    evStageVal K (fun v ↦ evStage1 K v j) a v l = ∑ m ∈ range (evNrows K (evVSrc v)),
      evMode K (evVTr v) j m * signedSlot K.w₁ (K.L * a + l) (evDataRow K (evVSrc v) m) := by
  unfold evStageVal
  simp only
  rw [evStage1_eq hv, signedSlot_evStageComb hD (fun k hk' ↦ fitsSlot_evStage hD hP.w₁ hP.α
    (evVTr_lt v) (evNrows_le hP _) hk') (col_lt ha hl)]

/-- Extracting one field from any of the seventeen stage vectors spreads its contiguous data block
from data width to scalar width without reordering columns. -/
theorem evFieldVec_eq (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 17) :
    evFieldVec K st a v = spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st v)) := by
  interval_cases v <;> rfl

/-- Column `l` of a spread field vector is exactly slot `L*a+l` of the original stage vector, for
the specified even-kernel widths and valid column range. -/
theorem slot_evFieldVec (hP : EvParamSpec K) (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 17) {l : ℕ}
    (hl : l < K.L) : slot K.Ws l (evFieldVec K st a v) = slot K.w₁ (K.L * a + l) (st v) := by
  rw [evFieldVec_eq st a hv, slot_spread (n := K.L)
    (by rw [hP.w₁, hP.Ws]; norm_num) (by rw [hP.L, hP.lg]; norm_num) (slot_lt _ _ _) hl,
    slot_slot_mul hl]

/-- A spread field vector fits in exactly `L` scalar slots under the even parameter specification,
independently of the field index. -/
theorem evFieldVec_lt (hP : EvParamSpec K) (st : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 17) :
    evFieldVec K st a v < 2 ^ (K.Ws * K.L) := by
  rw [evFieldVec_eq st a hv]
  exact spread_lt (by rw [hP.w₁, hP.Ws]; norm_num)
    (by rw [hP.L, hP.lg]; norm_num) (slot_lt _ _ _)

/-- **The scalars of a pass group.** Slot `l` of `evGroupScalars st a cs` is the combination of the
first-stage values of its vectors at the column `l`, rounded from `2^83`, offset by `β₀`. -/
theorem slot_evGroupScalars (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)}
    (hcs : ∀ c ∈ cs, c.2 < 17) (hc : coefAbsSum cs ≤ 2 ^ 54) {l : ℕ} (hl : l < K.L) :
    (slot K.Ws l (evGroupScalars K st a cs) : ℤ) =
      ((cs.map fun c ↦ c.1 * evStageVal K st a c.2 l).sum + 2 ^ 82) / 2 ^ 83 + K.β₀ := by
  have hsum := ResidualKernel.coefSum_toNat cs (fun c ↦ evFieldVec K st a c.2)
  have hβ : (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2)) +
      coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2))) *
      2 ^ (K.w₁ - 1) ≤ K.β₀ * 2 ^ 83 := by
    rw [hsum, hP.w₁, hP.β₀]
    calc coefAbsSum cs * 2 ^ (128 - 1) ≤ 2 ^ 54 * 2 ^ 127 := by gcongr
      _ ≤ 2 ^ 98 * 2 ^ 83 := by norm_num
  have hfit : 2 ^ (83 - 1) + K.β₀ * 2 ^ 83 +
      (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2)) +
        coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2))) *
      2 ^ K.w₁ < 2 ^ K.Ws := by
    rw [hsum, hP.w₁, hP.β₀, hP.Ws]
    calc 2 ^ (83 - 1) + 2 ^ 98 * 2 ^ 83 + coefAbsSum cs * 2 ^ 128
        ≤ 2 ^ 82 + 2 ^ 98 * 2 ^ 83 + 2 ^ 54 * 2 ^ 128 := by gcongr
      _ < 2 ^ 192 := by norm_num
  unfold evGroupScalars
  rw [slot_packedRoundComb (by rw [hP.w₁]; norm_num) (by norm_num) (by rw [hP.Ws]; norm_num)
    (fun c hmem ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      exact evFieldVec_lt hP st a (hcs c' hc'))
    (fun c hmem l hl ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      rw [slot_evFieldVec hP st a (hcs c' hc') hl]; exact slot_lt _ _ _) hβ hfit hl]
  have hcv : combValueN K.w₁ ((cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2)).map
      fun c ↦ (c.1, c.2.1, slot K.Ws l c.2.2)) =
      (cs.map fun c ↦ c.1 * evStageVal K st a c.2 l).sum := by
    unfold combValueN
    simp only [List.map_map]
    refine congrArg (List.sum (α := ℤ)) (List.map_congr_left fun c hc' ↦ ?_)
    simp only [Function.comp_apply]
    rw [slot_evFieldVec hP st a (hcs c hc') hl, evStageVal, signedSlot, hP.w₁, slotBias_eq]
    have : ((c.1.toNat : ℤ) - ((-c.1).toNat : ℤ)) = c.1 := by omega
    rw [this]
    norm_num
  rw [hcv]
  push_cast
  rfl

/-- The signed scalar of a pass group at the column `l`. -/
def evGroupScal (K : ResidualKernel) (st : ℕ → ℕ) (a : ℕ) (cs : List (ℤ × ℕ)) (l : ℕ) : ℤ :=
  ((cs.map fun c ↦ c.1 * evStageVal K st a c.2 l).sum + 2 ^ 82) / 2 ^ 83

/-- For group vectors below 17 and total absolute coefficient at most `2^54`, removing the scalar
offset recovers the signed group combination rounded by `2^83`. -/
theorem evGroupScal_eq (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {cs : List (ℤ × ℕ)}
    (hcs : ∀ c ∈ cs, c.2 < 17) (hc : coefAbsSum cs ≤ 2 ^ 54) {l : ℕ} (hl : l < K.L) :
    (slot K.Ws l (evGroupScalars K st a cs) : ℤ) - K.β₀ = evGroupScal K st a cs l := by
  rw [slot_evGroupScalars hP hcs hc hl, evGroupScal]
  ring

/-! ### The rows of the passes -/

/-- The hypotheses on a pass group: vectors among the seventeen, coefficients summing to at most
`2^54`, scalars within `2^80` of the offset. -/
structure EvGroupSpec (K : ResidualKernel) (st : ℕ → ℕ) (a : ℕ) (g : PassGroup) : Prop where
  /-- Every term selects one of the seventeen even first-stage vectors. -/
  vec : ∀ c ∈ g.1, c.2 < 17
  /-- The sum of the absolute values of the group coefficients is at most `2^54`. -/
  coef : coefAbsSum g.1 ≤ 2 ^ 54
  /-- At each angular column, the signed group scalar rounded by `2^83` is bounded by `2^80`. -/
  scal : ∀ l < K.L, |evGroupScal K st a g.1 l| ≤ 2 ^ 80

private theorem evGroupRow_eq (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) :
    evGroupRow K st a g = packedRowCombination K.W (K.famLen g.2 + 1) K.L K.β₀
      (fun l ↦ slot K.Ws l (evGroupScalars K st a g.1)) (fun l ↦ (K.fam g.2).getD l 0) := by
  have hS : evGroupScalars K st a g.1 < 2 ^ (K.Ws * K.L) :=
    packedRoundComb_lt _ _ _ _ _ _ (by rw [hP.Ws]; norm_num)
  have hslot : ∀ l < K.L, slot K.Ws l (evGroupScalars K st a g.1) ≤ 2 ^ 99 := by
    intro l hl
    have h1 := evGroupScal_eq hP (st := st) (a := a) hG.vec hG.coef hl
    have h2 := hG.scal l hl
    rw [hP.β₀] at h1
    have : (slot K.Ws l (evGroupScalars K st a g.1) : ℤ) ≤ 2 ^ 99 := by
      rw [abs_le] at h2; push_cast at h1; linarith [h2.2]
    exact_mod_cast this
  have hsum : ∑ l ∈ range K.L, slot K.Ws l (evGroupScalars K st a g.1) < 2 ^ K.Ws - 1 := by
    calc ∑ l ∈ range K.L, slot K.Ws l (evGroupScalars K st a g.1)
        ≤ ∑ _l ∈ range K.L, 2 ^ 99 := sum_le_sum fun l hl ↦ hslot l (mem_range.mp hl)
      _ < 2 ^ K.Ws - 1 := by rw [sum_const, card_range, smul_eq_mul, hP.L, hP.Ws]; norm_num
  unfold evGroupRow
  rw [hF.sum]
  exact packedSlotComb_eq _ _ _ _ hF.length hS hsum

private theorem evGroupRow_fit (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) {t : ℕ} (ht : t < K.famLen g.2 + 1) :
    |∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)| ≤
      150 * 2 ^ 80 * 2 ^ 70 := by
  calc |∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)|
      ≤ ∑ l ∈ range K.L, |evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range K.L, ((2 ^ 80 * 2 ^ 70 : ℤ)) := by
        refine sum_le_sum fun l hl ↦ ?_
        have hl' := mem_range.mp hl
        rw [abs_mul]
        have h2 : |signedSlot K.W t ((K.fam g.2).getD l 0)| ≤ 2 ^ 70 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hF.bound l hl' t ht
        exact mul_le_mul (hG.scal l hl') h2 (abs_nonneg _) (by positivity)
    _ = 150 * 2 ^ 80 * 2 ^ 70 := by rw [sum_const, card_range, nsmul_eq_mul, hP.L]; push_cast

private theorem evGroupRow_fits (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) :
    ∀ t < K.famLen g.2 + 1, FitsSlot K.W (∑ l ∈ range K.L,
      ((slot K.Ws l (evGroupScalars K st a g.1) : ℕ) - (K.β₀ : ℤ)) *
        signedSlot K.W t ((K.fam g.2).getD l 0)) := by
  intro t ht
  have heq : ∑ l ∈ range K.L, ((slot K.Ws l (evGroupScalars K st a g.1) : ℕ) - (K.β₀ : ℤ)) *
      signedSlot K.W t ((K.fam g.2).getD l 0) =
      ∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) :=
    sum_congr rfl fun l hl ↦ by rw [evGroupScal_eq hP hG.vec hG.coef (mem_range.mp hl)]
  rw [heq]
  refine fitsSlot_of_natAbs_le (m := 150 * 2 ^ 80 * 2 ^ 70) ?_ (by rw [hP.W]; norm_num)
  have h' := evGroupRow_fit hP hF hG ht
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- **The rows of the pass groups.** -/
theorem signedSlot_evGroupRow (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) {t : ℕ} (ht : t < K.famLen g.2 + 1) :
    signedSlot K.W t (evGroupRow K st a g) =
      ∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) := by
  rw [evGroupRow_eq hP hF hG, signedSlot_packedRowCombination (fun l hl ↦ hF.lt l hl)
    (evGroupRow_fits hP hF hG) ht]
  exact sum_congr rfl fun l hl ↦ by rw [evGroupScal_eq hP hG.vec hG.coef (mem_range.mp hl)]

/-- A valid group row fits in its family length plus one kernel slots; the scalar and family bounds
prevent carries between coefficients. -/
theorem evGroupRow_lt (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ} {g : PassGroup}
    (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) :
    evGroupRow K st a g < 2 ^ (K.W * (K.famLen g.2 + 1)) := by
  rw [evGroupRow_eq hP hF hG]
  exact packedRowCombination_lt (fun l hl ↦ hF.lt l hl) (evGroupRow_fits hP hF hG)

/-- Each coefficient of a valid group row has magnitude at most `150*2^80*2^70`, the product of the
angular column count and scalar/family coefficient bounds. -/
theorem natAbs_signedSlot_evGroupRow_le (hP : EvParamSpec K) {st : ℕ → ℕ} {a : ℕ}
    {g : PassGroup} (hF : K.FamSpec g.2) (hG : EvGroupSpec K st a g) {t : ℕ}
    (ht : t < K.famLen g.2 + 1) :
    |signedSlot K.W t (evGroupRow K st a g)| ≤ 150 * 2 ^ 80 * 2 ^ 70 := by
  rw [signedSlot_evGroupRow hP hF hG ht]
  exact evGroupRow_fit hP hF hG ht

/-! ### The field series -/

/-- The signed slot `t` of the series of the groups `prog` from their scalars. -/
def evGroupSum (K : ResidualKernel) (st : ℕ → ℕ) (a : ℕ) (prog : List PassGroup) (t : ℕ) : ℤ :=
  (prog.map fun g ↦
    ∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0)).sum

/-- The hypotheses on the even field series `p` at the node `j`: at most three groups, all on
families of the length of the first, every family and group as in `FamSpec` and `EvGroupSpec`. -/
structure EvSeriesSpec (K : ResidualKernel) (st : ℕ → ℕ) (a j p : ℕ) : Prop where
  /-- The even field series combines at most three pass groups. -/
  length : (evFieldProgram K j p).length ≤ 3
  /-- Every selected family has the coefficient count of the series family. -/
  famLen : ∀ g ∈ evFieldProgram K j p, K.famLen g.2 = K.famLen (evSeriesFam K j p)
  /-- Every selected family satisfies the packed-row length, sum and coefficient bounds of
  `FamSpec`. -/
  fam : ∀ g ∈ evFieldProgram K j p, K.FamSpec g.2
  /-- Each pass group satisfies the seventeen-vector, coefficient-sum and rounded-scalar bounds. -/
  group : ∀ g ∈ evFieldProgram K j p, EvGroupSpec K st a g

private theorem evSeriesRows (hP : EvParamSpec K) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec K st a j p) {t : ℕ} (ht : t < K.famLen (evSeriesFam K j p) + 1) :
    (∀ r ∈ (evFieldProgram K j p).map (evGroupRow K st a),
      r < 2 ^ (K.W * (K.famLen (evSeriesFam K j p) + 1))) ∧
    ((evFieldProgram K j p).map (evGroupRow K st a)).map (signedSlot K.W t) =
      (evFieldProgram K j p).map fun g ↦
        ∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    rw [← hS.famLen g hg]
    exact evGroupRow_lt hP (hS.fam g hg) (hS.group g hg)
  · rw [List.map_map]
    refine List.map_congr_left fun g hg ↦ ?_
    exact signedSlot_evGroupRow hP (hS.fam g hg) (hS.group g hg)
      (by rw [hS.famLen g hg]; exact ht)

private theorem evSeries_fits (hP : EvParamSpec K) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec K st a j p) {t : ℕ} (ht : t < K.famLen (evSeriesFam K j p) + 1) :
    |evGroupSum K st a (evFieldProgram K j p) t| ≤ 3 * (150 * 2 ^ 80 * 2 ^ 70) := by
  have h := abs_sum_map_le (evFieldProgram K j p) (fun g ↦
    ∑ l ∈ range K.L, evGroupScal K st a g.1 l * signedSlot K.W t ((K.fam g.2).getD l 0))
    (M := 150 * 2 ^ 80 * 2 ^ 70) fun g hg ↦ by
      have := natAbs_signedSlot_evGroupRow_le hP (hS.fam g hg) (hS.group g hg)
        (by rw [hS.famLen g hg]; exact ht)
      rwa [signedSlot_evGroupRow hP (hS.fam g hg) (hS.group g hg)
        (by rw [hS.famLen g hg]; exact ht)] at this
  have hl : ((evFieldProgram K j p).length : ℤ) ≤ 3 := by exact_mod_cast hS.length
  refine h.trans ?_
  nlinarith

private theorem evSeries_fitsSlot (hP : EvParamSpec K) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec K st a j p) : ∀ t < K.famLen (evSeriesFam K j p) + 1,
      FitsSlot K.W (((evFieldProgram K j p).map (evGroupRow K st a)).map
        (signedSlot K.W t)).sum := by
  intro t ht
  rw [(evSeriesRows hP hS ht).2]
  refine fitsSlot_of_natAbs_le (m := 3 * (150 * 2 ^ 80 * 2 ^ 70)) ?_ (by rw [hP.W]; norm_num)
  have h := evSeries_fits hP hS ht
  unfold evGroupSum at h
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- **The even field series.** Slot `t` is the sum over the groups of the combinations of the rows
of their families with their scalars. -/
theorem signedSlot_evFieldSeriesOf (hP : EvParamSpec K) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec K st a j p) {t : ℕ} (ht : t < K.famLen (evSeriesFam K j p) + 1) :
    signedSlot K.W t (evFieldSeriesOf K st a j p) = evGroupSum K st a (evFieldProgram K j p) t := by
  unfold evFieldSeriesOf
  rw [signedSlot_biasedRowsSum (evSeriesRows hP hS ht).1 (evSeries_fitsSlot hP hS) ht,
    (evSeriesRows hP hS ht).2]
  rfl

/-- A valid even field series fits in its family length plus one slots; at most three compatible
groups and their coefficient bounds suffice to avoid overflow. -/
theorem evFieldSeriesOf_lt (hP : EvParamSpec K) {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec K st a j p) :
    evFieldSeriesOf K st a j p < 2 ^ (K.W * (K.famLen (evSeriesFam K j p) + 1)) :=
  biasedRowsSum_lt (evSeriesRows hP hS (t := 0) (by omega)).1 (evSeries_fitsSlot hP hS)

end NavierStokes.Nonuniqueness.EvenResidual
