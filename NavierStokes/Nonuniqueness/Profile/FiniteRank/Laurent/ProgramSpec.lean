/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Program
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.PackedSteps

/-!
# The exact values of the Laurent interaction rows

Under the slot bounds of `LaurentKernel.Valid`, every packed step of `LaurentKernel` holds the
integer it is meant to hold. With `stageOneVal` the first-stage sums over the radial modes,
`shiftedVal` their floors at `2^r₁`, `stageTwoVal` the second-stage sums over the angular
columns and `cosPartVal` the floors at `2^r₂` of their blocks:

* `signedSlot_stageOne`, `signedSlot_fieldWindow`, `signedSlot_stageTwo`,
  `signedSlot_roundBlock` and `signedSlot_cosPart` give the slots of the stages.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

namespace LaurentKernel

variable (K : LaurentKernel)

/-! ### The integer values -/

/-- The data slot `k` of the row `m` of the array `A`. -/
def dataVal (A m k : ℕ) : ℤ := signedSlot K.w₁ k (K.data A m)

/-- The `β` coefficient of the mode `m` at the node `a`. -/
def coefVal (βk : Bool) (a m : ℕ) : ℤ :=
  (betaCoef βk K.N K.M K.lit a m : ℤ) - (betaOffset βk K.M : ℕ)

/-- The first-stage value of the slot `k`. -/
def stageOneVal (a A : ℕ) (βk : Bool) (k : ℕ) : ℤ :=
  ∑ m ∈ range (K.nrows A), K.coefVal βk a m * K.dataVal A m k

/-- The data array of the group `g`. -/
def groupArray (g : ℕ) : ℕ := if g = 0 ∨ g = 3 then 0 else if g = 1 ∨ g = 4 then 1 else 2

/-- The `β` kind of the group `g`. -/
def groupBeta (g : ℕ) : Bool := decide (3 ≤ g)

/-- The first-stage value of the column `l` of the field `j` for the group `g`, floored at
`2^r₁`. -/
def shiftedVal (a g j l : ℕ) : ℤ :=
  K.stageOneVal a (groupArray g) (groupBeta g) (K.L * j + l) / 2 ^ K.r₁

/-- The Laurent coefficient `i` of the column `l` of the group `g`. -/
def lamVal (g l i : ℕ) : ℤ := signedSlot K.W i (K.lam g l)

/-- The second-stage value of the slot `i` of the group `g` of the field `j`. -/
def stageTwoVal (a g j i : ℕ) : ℤ := ∑ l ∈ range K.L, K.shiftedVal a g j l * K.lamVal g l i

/-- The rounded block `t` of the second stage. -/
def blockVal (a g t j i : ℕ) : ℤ := K.stageTwoVal a g j (K.q * t + i) / 2 ^ K.r₂

/-- The group and block of the cosine part `v`. -/
def partGroup (v : ℕ) : ℕ × ℕ :=
  match v with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 3 => (3, 0)
  | 4 => (4, 0)
  | 5 => (5, 0)
  | 6 => (0, 1)
  | 7 => (1, 1)
  | 8 => (2, 1)
  | _ => (2, 0)

/-- The cosine part `v` of the field `j`: the slot `i` of its rounded block. -/
def cosPartVal (a v j i : ℕ) : ℤ := K.blockVal a (partGroup v).1 (partGroup v).2 j i

/-! ### The slot bounds -/

/-- The bounds under which every packed step up to the cosine parts is exact. -/
structure Valid (Dmax Lmax : ℕ) : Prop where
  /-- The slot width w₁ of the data and first stage is positive. -/
  hw₁ : 0 < K.w₁
  /-- The slot width W of the second stage and cosine parts is positive. -/
  hW : 0 < K.W
  /-- The first floor shift r₁ leaves at least one bit of the w₁-bit working slot. -/
  hr₁ : K.r₁ + 1 ≤ K.w₁
  /-- The second floor shift r₂ leaves at least one bit of the W-bit working slot. -/
  hr₂ : K.r₂ + 1 ≤ K.W
  /-- Each defined row of the three component arrays fits F*L slots of width w₁; polar rows
  include the extra radial stencil row. -/
  data_lt : ∀ A < 3, ∀ m < K.nrows A, K.data A m < 2 ^ (K.w₁ * (K.F * K.L))
  /-- Every decoded signed data entry, over its defined component rows and F*L slots, has
  magnitude at most Dmax. -/
  data_bound : ∀ A < 3, ∀ m < K.nrows A, ∀ k < K.F * K.L, (K.dataVal A m k).natAbs ≤ Dmax
  /-- The first-stage magnitude bound 2*(M+1)*betaOffset true M*Dmax is below the radix 2^w₁. -/
  stage_fit : 2 * (K.M + 1) * betaOffset true K.M * Dmax < 2 ^ K.w₁
  /-- For g < 6 and l < L, the angular Laurent row fits q*groupSize g slots of width W. -/
  lam_lt : ∀ g < 6, ∀ l < K.L, K.lam g l < 2 ^ (K.W * (K.q * groupSize g))
  /-- For g < 6, l < L and i < q*groupSize g, each signed angular Laurent coefficient has
  magnitude at most Lmax. -/
  lam_bound : ∀ g < 6, ∀ l < K.L, ∀ i < K.q * groupSize g, (K.lamVal g l i).natAbs ≤ Lmax
  /-- After the first floor shift, the second-stage bound 2*L*(2^(w₁-1-r₁)+1)*Lmax is below 2^W. -/
  row_fit : 2 * K.L * (2 ^ (K.w₁ - 1 - K.r₁) + 1) * Lmax < 2 ^ K.W

variable {K} {Dmax Lmax : ℕ}

/-- Each data array has at most `M + 1` radial rows, including the extra polar-stencil row. -/
theorem nrows_le (A : ℕ) : K.nrows A ≤ K.M + 1 := by
  unfold nrows; split_ifs <;> omega

/-- The unweighted β-stage offset is `2^63`. -/
theorem betaOffset_false (M : ℕ) : betaOffset false M = 2 ^ 63 := by
  unfold betaOffset; rw [Bool.cond_false]

/-- The weighted β-stage offset is `(2M + 2) * 2^63`. -/
theorem betaOffset_true (M : ℕ) : betaOffset true M = (2 * M + 2) * 2 ^ 63 := by
  unfold betaOffset; rw [Bool.cond_true]

/-- Each signed β coefficient word is bounded by the weighted β-stage offset. -/
theorem natAbs_coefVal_le (βk : Bool) (a : ℕ) {m : ℕ} (hm : m ≤ K.M) :
    (K.coefVal βk a m).natAbs ≤ betaOffset true K.M := by
  rw [betaOffset_true]
  cases βk
  · unfold coefVal
    rw [betaOffset_false]
    unfold betaCoef
    rw [Bool.cond_false]
    exact natAbs_betaSinCoef_sub_le (M := K.M) K.N K.lit a m
  · unfold coefVal betaCoef
    rw [betaOffset_true, Bool.cond_true]
    exact natAbs_betaDSinCoef_sub_le (N := K.N) (lit := K.lit) (a := a) hm

/-- **The first stage.** -/
theorem signedSlot_stageOne (hK : K.Valid Dmax Lmax) (a : ℕ) {A : ℕ} (hA : A < 3) (βk : Bool)
    {k : ℕ} (hk : k < K.F * K.L) :
    signedSlot K.w₁ k (K.stageOne a A βk) = K.stageOneVal a A βk k := by
  unfold stageOne stageOneVal
  refine signedSlot_packedRowCombination (fun m hm ↦ hK.data_lt A hA m hm) (fun k' hk' ↦ ?_) hk
  refine fitsSlot_sum_mul (a := betaOffset true K.M) (b := Dmax)
    (fun m hm ↦ natAbs_coefVal_le βk a (by have := nrows_le (K := K) A; omega))
    (fun m hm ↦ hK.data_bound A hA m hm k' hk') ?_
  calc 2 * K.nrows A * (betaOffset true K.M) * Dmax ≤
        2 * (K.M + 1) * (betaOffset true K.M) * Dmax := by
        have := nrows_le (K := K) A
        gcongr
    _ < 2 ^ K.w₁ := hK.stage_fit

/-- **The window of one field.** -/
theorem signedSlot_fieldWindow (S j : ℕ) {l : ℕ} (hl : l < K.L) :
    signedSlot K.w₁ l (K.fieldWindow S j) = signedSlot K.w₁ (K.L * j + l) S := by
  unfold fieldWindow signedSlot
  rw [show K.w₁ * K.L * j = Nat.mul K.w₁ (K.L * j) by rw [Nat.mul_eq, mul_assoc],
    show K.w₁ * K.L = Nat.mul K.w₁ K.L from rfl, slot_window hl, Nat.add_comm]

/-- The bias of the first stage is divisible by `2^r₁`. -/
theorem two_pow_dvd_slotBias {w r : ℕ} (h : r + 1 ≤ w) : 2 ^ r ∣ slotBias w := by
  rw [show w = (w - 1) + 1 by omega, slotBias_succ]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- The shifted slot of a signed slot. -/
theorem cast_shiftRight_slot {w r x l : ℕ} (h : r + 1 ≤ w) :
    ((Nat.shiftRight (slot w l x) r : ℕ) : ℤ) - (Nat.shiftRight (slotBias w) r : ℕ) =
      signedSlot w l x / 2 ^ r := by
  have hx : ((slot w l x : ℕ) : ℤ) = signedSlot w l x + (slotBias w : ℕ) := by
    unfold signedSlot; ring
  rw [shiftRight_add_offset (two_pow_dvd_slotBias h) hx]
  have e : Nat.shiftRight (slotBias w) r = slotBias w / 2 ^ r := Nat.shiftRight_eq_div_pow _ _
  rw [e]
  ring

/-- `|⌊s / 2^r⌋| ≤ 2^(w-1-r)` for a signed slot `s` of width `w`. -/
theorem natAbs_signedSlot_div_le {w r : ℕ} (h : r + 1 ≤ w) (l x : ℕ) :
    (signedSlot w l x / 2 ^ r).natAbs ≤ 2 ^ (w - 1 - r) := by
  have hb : slotBias w = 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, slotBias_succ]; rfl
  have hs := slot_lt w l x
  have hpos : (0 : ℤ) < 2 ^ r := by positivity
  have hw : (2 : ℤ) ^ (w - 1) = 2 ^ (w - 1 - r) * 2 ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hw2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlo : -(2 : ℤ) ^ (w - 1) ≤ signedSlot w l x := by
    unfold signedSlot; rw [hb]; push_cast; have := Nat.zero_le (slot w l x); omega
  have hhi : signedSlot w l x < 2 ^ (w - 1) := by
    unfold signedSlot; rw [hb]; push_cast
    have : ((slot w l x : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast hs
    linarith
  rw [hw] at hlo hhi
  have h1 : -(2 : ℤ) ^ (w - 1 - r) ≤ signedSlot w l x / 2 ^ r := by
    rw [Int.le_ediv_iff_mul_le hpos]; linarith
  have h2 : signedSlot w l x / 2 ^ r < 2 ^ (w - 1 - r) := by
    rw [Int.ediv_lt_iff_lt_mul hpos]; linarith
  have : |signedSlot w l x / 2 ^ r| ≤ 2 ^ (w - 1 - r) := abs_le.mpr ⟨h1, h2.le⟩
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-- **The second stage.** -/
theorem signedSlot_stageTwo (hK : K.Valid Dmax Lmax) (H : ℕ) {g : ℕ} (hg : g < 6) {i : ℕ}
    (hi : i < K.q * groupSize g) :
    signedSlot K.W i (K.stageTwo H g) =
      ∑ l ∈ range K.L, signedSlot K.w₁ l H / 2 ^ K.r₁ * K.lamVal g l i := by
  unfold stageTwo
  rw [signedSlot_packedRowCombination (fun l hl ↦ hK.lam_lt g hg l hl) (fun k hk ↦ ?_) hi]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [cast_shiftRight_slot hK.hr₁]
    rfl
  · refine fitsSlot_sum_mul (a := 2 ^ (K.w₁ - 1 - K.r₁) + 1) (b := Lmax) (fun l _ ↦ ?_)
      (fun l hl ↦ hK.lam_bound g hg l hl k hk) hK.row_fit
    rw [cast_shiftRight_slot hK.hr₁]
    exact (natAbs_signedSlot_div_le hK.hr₁ l H).trans (Nat.le_succ _)

/-- The two parts of a rounded block: the shifted window and the constant row. -/
private theorem roundBlock_parts (hK : K.Valid Dmax Lmax) (P t : ℕ) :
    let X := Nat.land (Nat.shiftRight P (K.W * K.q * t)) (slotMask (K.W * K.q))
    let Y := Nat.land (Nat.shiftRight X K.r₂) (constSlots K.W K.q (2 ^ (K.W - K.r₂) - 1))
    let C := constSlots K.W K.q (slotBias K.W - 2 ^ (K.W - 1 - K.r₂))
    K.roundBlock P t = Y + C ∧ (∀ k < K.q, slot K.W k (Y + C) = slot K.W k Y + slot K.W k C) ∧
      Y + C < 2 ^ (K.W * K.q) ∧ (∀ k < K.q, slot K.W k Y = Nat.shiftRight (slot K.W k X) K.r₂) ∧
      (∀ k < K.q, slot K.W k C = slotBias K.W - 2 ^ (K.W - 1 - K.r₂)) ∧
      (∀ k < K.q, slot K.W k X = slot K.W (K.q * t + k) P) := by
  intro X Y C
  have hW := hK.hW
  have hr₂ := hK.hr₂
  have hXs : ∀ k < K.q, slot K.W k X = slot K.W (K.q * t + k) P := by
    intro k hk
    change slot K.W k (Nat.land (Nat.shiftRight P (K.W * K.q * t)) (slotMask (K.W * K.q))) = _
    rw [show K.W * K.q * t = Nat.mul K.W (K.q * t) by rw [Nat.mul_eq, mul_assoc],
      show K.W * K.q = Nat.mul K.W K.q from rfl, slot_window hk, Nat.add_comm]
  have hYs : ∀ k < K.q, slot K.W k Y = Nat.shiftRight (slot K.W k X) K.r₂ :=
    fun k hk ↦ slot_shiftRight_land_constSlots (by omega) X hk
  have hb : slotBias K.W = 2 ^ (K.W - 1) := by
    rw [show K.W = (K.W - 1) + 1 by omega, slotBias_succ]; rfl
  have hYlt : Y < 2 ^ (K.W * K.q) := by
    refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [constSlots_eq hW]
    exact packSlots_lt fun _ _ ↦ lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hYslot : ∀ k < K.q, slot K.W k Y < 2 ^ (K.W - K.r₂) := by
    intro k hk
    rw [hYs k hk]
    change slot K.W k X >>> K.r₂ < _
    rw [Nat.shiftRight_eq_div_pow]
    have := slot_lt K.W k X
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    exact this
  have hC : C < 2 ^ (K.W * K.q) := by
    change constSlots K.W K.q _ < _
    rw [constSlots_eq hW]
    exact packSlots_lt fun _ _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slotBias_lt _)
  have hCs : ∀ k < K.q, slot K.W k C = slotBias K.W - 2 ^ (K.W - 1 - K.r₂) := by
    intro k hk
    change slot K.W k (constSlots K.W K.q _) = _
    rw [constSlots_eq hW, slot_packed_eq (fun _ _ ↦ lt_of_le_of_lt (Nat.sub_le _ _)
      (slotBias_lt _)) k]
    simp [hk]
  have hpow : 2 ^ (K.W - K.r₂) + (2 ^ (K.W - 1) - 2 ^ (K.W - 1 - K.r₂)) ≤ 2 ^ K.W := by
    have e1 : 2 ^ (K.W - K.r₂) = 2 * 2 ^ (K.W - 1 - K.r₂) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : 2 ^ K.W = 2 * 2 ^ (K.W - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e3 : 2 ^ (K.W - 1 - K.r₂) ≤ 2 ^ (K.W - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsum := slot_add_of_lt hYlt hC (fun k hk ↦ by
    rw [hCs k hk, hb]
    have := hYslot k hk
    omega)
  exact ⟨rfl, hsum.1, hsum.2, hYs, hCs, hXs⟩

/-- **The rounding of a block.** -/
theorem signedSlot_roundBlock (hK : K.Valid Dmax Lmax) (P t : ℕ) {i : ℕ} (hi : i < K.q) :
    signedSlot K.W i (K.roundBlock P t) = signedSlot K.W (K.q * t + i) P / 2 ^ K.r₂ := by
  obtain ⟨he, hsum, -, hYs, hCs, hXs⟩ := roundBlock_parts hK P t
  have hb : slotBias K.W = 2 ^ (K.W - 1) := by
    rw [show K.W = (K.W - 1) + 1 by have := hK.hW; omega, slotBias_succ]; rfl
  rw [he]
  unfold signedSlot
  rw [hsum i hi, hCs i hi, hYs i hi, hXs i hi]
  have hx : ((slot K.W (K.q * t + i) P : ℕ) : ℤ) =
      signedSlot K.W (K.q * t + i) P + (slotBias K.W : ℕ) := by unfold signedSlot; ring
  have e := shiftRight_add_offset (two_pow_dvd_slotBias hK.hr₂) hx
  have hb2 : slotBias K.W / 2 ^ K.r₂ = 2 ^ (K.W - 1 - K.r₂) := by
    rw [hb, Nat.pow_div (by have := hK.hr₂; omega) (by norm_num)]
  have hle : 2 ^ (K.W - 1 - K.r₂) ≤ slotBias K.W := by
    rw [hb]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  push_cast
  rw [e, hb2, Nat.cast_sub hle]
  unfold signedSlot
  push_cast
  ring

/-- Each rounded coefficient block fits `q` slots of width `W` for a valid program. -/
theorem roundBlock_lt (hK : K.Valid Dmax Lmax) (P t : ℕ) : K.roundBlock P t < 2 ^ (K.W * K.q) := by
  obtain ⟨he, -, hlt, -⟩ := roundBlock_parts hK P t
  rw [he]; exact hlt

/-- The block of the group `g < 6` is the rounded block of its second stage. -/
theorem block_eq (a : ℕ) {g : ℕ} (hg : g < 6) (t j : ℕ) :
    K.block a g t j = K.roundBlock (K.stageTwo (K.fieldWindow
      (K.stageOne a (groupArray g) (groupBeta g)) j) g) t := by
  interval_cases g <;> rfl

/-- Every group selects one of the three field data arrays. -/
theorem groupArray_lt (g : ℕ) : groupArray g < 3 := by
  unfold groupArray; split_ifs <;> omega

/-- Every factor selects one of the six groups and an in-range member of that group. -/
theorem partGroup_lt (v : ℕ) :
    (partGroup v).1 < 6 ∧ (partGroup v).2 < groupSize (partGroup v).1 := by
  unfold partGroup
  split <;> simp [groupSize]

/-- A cosine part is the rounded block selected by its factor group and within-group index. -/
theorem cosPart_eq (a v j : ℕ) :
    K.cosPart a v j = K.block a (partGroup v).1 (partGroup v).2 j := by
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | n + 9 => rfl

/-- **The cosine parts.** -/
theorem signedSlot_cosPart (hK : K.Valid Dmax Lmax) (a v : ℕ) {j i : ℕ} (hj : j < K.F)
    (hi : i < K.q) : signedSlot K.W i (K.cosPart a v j) = K.cosPartVal a v j i := by
  obtain ⟨hg, ht⟩ := partGroup_lt v
  rw [cosPart_eq, block_eq a hg, signedSlot_roundBlock hK _ _ hi,
    signedSlot_stageTwo hK _ hg (by
      have : K.q * (partGroup v).2 + i < K.q * ((partGroup v).2 + 1) := by nlinarith
      calc _ < K.q * ((partGroup v).2 + 1) := this
        _ ≤ K.q * groupSize (partGroup v).1 := Nat.mul_le_mul_left _ ht)]
  unfold cosPartVal blockVal stageTwoVal shiftedVal
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  rw [signedSlot_fieldWindow _ _ (mem_range.mp hl), signedSlot_stageOne hK _ (groupArray_lt _) _ (by
    have := mem_range.mp hl
    calc K.L * j + l < K.L * j + K.L := by omega
      _ = K.L * (j + 1) := by ring
      _ ≤ K.L * K.F := Nat.mul_le_mul_left _ hj
      _ = K.F * K.L := by ring)]

/-- Every cosine-part row of a valid program fits `q` slots of width `W`. -/
theorem cosPart_lt (hK : K.Valid Dmax Lmax) (a v j : ℕ) :
    K.cosPart a v j < 2 ^ (K.W * K.q) := by
  obtain ⟨hg, _⟩ := partGroup_lt v
  rw [cosPart_eq, block_eq a hg]
  exact roundBlock_lt hK _ _

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
