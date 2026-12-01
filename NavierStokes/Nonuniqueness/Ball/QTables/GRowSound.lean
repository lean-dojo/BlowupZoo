/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.GRows
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows
public import NavierStokes.Nonuniqueness.Ball.QTables.GridNumerators
public import CAS.Numerics.PackedSpread
public import CAS.Numerics.Tactic
public import CAS.Numerics.PackedAppend

/-!
# The stored radial combinations

Slot `n < 150` of the stored row `gNodeRowStored s p i` is `2 ^ 63` plus the rounded combination
`∑ₘ ρ'ₘ qₘₙ / 2 ^ 146` of the weighted radial modes `ρ' = rhoWeighted` (grid `2 ^ (-72)`) and the
grid numerators `q = compensationNumerator` (grid `2 ^ (-128)`) (`gNodeRowStored_slot`). The
rounding pass yields this exactly once the combinations fit their slots, and the subtraction of
the bias never borrows, since every stored slot is below `2 ^ 64` (`gNodeRowStored_high`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.SpectralProfile Finset

/-- The stored high-bit mask is the 150-slot guard mask for the low 64 bits of each 136-bit slot. -/
theorem gHighMask_eq : gHighMask = guardMask 136 64 150 := by
  unfold gHighMask guardMask guardSlot
  rw [constSlots_eq (by norm_num)]
  congr 1

/-- Every one of the 150 stored compensation-combination slots at each panel node lies below
`2^64`. -/
theorem gNodeRowStored_slot_lt (s : Fin 6) {p i : ℕ} (hp : p < 24) (hi : i < 32) {n : ℕ}
    (hn : n < 150) : slot 136 n (gNodeRowStored s p i) < 2 ^ 64 := by
  have h := gNodeRowStored_high s hp hi
  rw [gHighMask_eq] at h
  exact allSlots_lt_of_guardMask h hn

set_option exponentiation.threshold 600 in
/-- `roundSlotBiased 222 136 146` of any slot fits `136` bits and is at least
`2 ^ 135 - 2 ^ 75`; on a slot `z + 2 ^ 221` it is `⌊(z + 2 ^ 145) / 2 ^ 146⌋ + 2 ^ 135`. -/
theorem roundSlotBiased_g {x : ℕ} (hx : x < 2 ^ 222) :
    roundSlotBiased 222 136 146 x < 2 ^ 136 ∧ 2 ^ 135 - 2 ^ 75 ≤ roundSlotBiased 222 136 146 x ∧
      ((roundSlotBiased 222 136 146 x : ℤ) =
        ((x : ℤ) - 2 ^ 221 + 2 ^ 145) / 2 ^ 146 + 2 ^ 135) := by
  have hsb136 : slotBias 136 = 2 ^ 135 := by rw [slotBias_eq]; norm_num
  have hsb222 : slotBias 222 = 2 ^ 221 := by rw [slotBias_eq]; norm_num
  unfold roundSlotBiased
  rw [hsb136, hsb222]
  simp only [Nat.add_eq, Nat.sub_eq]
  have hsh (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
  have hsl (a k : ℕ) : Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k
  simp only [hsh, hsl, one_mul, show 146 - 1 = 145 by norm_num]
  have h1 : (2 : ℕ) ^ 221 / 2 ^ 146 = 2 ^ 75 := by norm_num
  rw [h1]
  have h2 : (x + 2 ^ 145) / 2 ^ 146 < 2 ^ 76 + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc x + 2 ^ 145 < 2 ^ 222 + 2 ^ 145 := by omega
      _ ≤ (2 ^ 76 + 1) * 2 ^ 146 := by norm_num
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_add, Int.natCast_ediv]
  have h3 : ((x : ℤ) - 2 ^ 221 + 2 ^ 145) = ((x + 2 ^ 145 : ℕ) : ℤ) + (-2 ^ 75) * 2 ^ 146 := by
    push_cast; ring
  rw [h3, Int.add_mul_ediv_right _ _ (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  ring

/-! ### The weighted radial modes -/

/-- Every node weight lies below `2 ^ 71`. -/
theorem nodeWeight_lt : ∀ k : Fin 768, nodeWeight (k / 32) (k % 32) < 2 ^ 71 := by
  cega [fast, batch := 768]

/-- Every radial compensation mode through index 299 is bounded by `2^72 + 2400` in its scale-`2^72`
node approximation. -/
theorem abs_compensationModeApprox_le {e : Fin 6} {m p : ℕ} (hp : p < 24) (i : Fin 32)
    (hm : m < 300) :
    |(compensationModeApprox 72 e m (radialNodeU p i) (radialNodeV i) : ℝ)| ≤ 2 ^ 72 + 2400 := by
  have h := abs_compensationModeApprox_node_sub_le (P := 72) (by norm_num) e hp i
    (m := m) (by norm_num; omega)
  have hr := abs_compensationRadialMode_le_one e m (Real.pi * radialRule.panelNode 0 32 24 p i / 64)
  have hmm : (4 * (2 * m + 2) : ℝ) ≤ 2400 := by
    have : (m : ℝ) ≤ 299 := by exact_mod_cast (by omega : m ≤ 299)
    linarith
  calc |(compensationModeApprox 72 e m (radialNodeU p i) (radialNodeV i) : ℝ)|
      ≤ |(2 : ℝ) ^ 72 * compensationRadialMode e m
            (Real.pi * radialRule.panelNode 0 32 24 p i / 64)| + 4 * (2 * m + 2) := by
        have := abs_sub_abs_le_abs_sub
          (compensationModeApprox 72 e m (radialNodeU p i) (radialNodeV i) : ℝ)
          ((2 : ℝ) ^ 72 *
            compensationRadialMode e m (Real.pi * radialRule.panelNode 0 32 24 p i / 64))
        linarith
    _ ≤ 2 ^ 72 + 2400 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 72)]
        nlinarith

/-- Every weighted radial-mode integer through index 299 has magnitude strictly below `2^80` at all
panel nodes. -/
theorem abs_rhoWeighted_lt {t m p i : ℕ} (hp : p < 24) (hi : i < 32) (hm : m < 300) :
    |rhoWeighted t m p i| < 2 ^ 80 := by
  have hw := nodeWeight_lt ⟨32 * p + i, by omega⟩
  simp only [show (32 * p + i) / 32 = p by omega, show (32 * p + i) % 32 = i by omega] at hw
  have ha := abs_compensationModeApprox_le (e := if t = 0 then 0 else 2) hp ⟨i, hi⟩ hm
  unfold rhoWeighted
  have hr := abs_roundShift_sub_le 64 (by norm_num)
    ((nodeWeight p i : ℤ) * compensationModeApprox 72 (if t = 0 then 0 else 2) m (radialNodeU p i)
      (radialNodeV i))
  have hprod : |((nodeWeight p i : ℤ) * compensationModeApprox 72 (if t = 0 then 0 else 2) m
      (radialNodeU p i) (radialNodeV i) : ℝ)| ≤ 2 ^ 71 * (2 ^ 72 + 2400) := by
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nodeWeight p i)]
    have hw' : (nodeWeight p i : ℝ) ≤ 2 ^ 71 := by exact_mod_cast hw.le
    exact mul_le_mul hw' ha (abs_nonneg _) (by positivity)
  have hreal : |(roundShift 64 ((nodeWeight p i : ℤ) * compensationModeApprox 72
      (if t = 0 then 0 else 2) m (radialNodeU p i) (radialNodeV i)) : ℝ)| < 2 ^ 80 := by
    have h1 := abs_sub_abs_le_abs_sub (roundShift 64 ((nodeWeight p i : ℤ) *
      compensationModeApprox 72 (if t = 0 then 0 else 2) m (radialNodeU p i)
        (radialNodeV i)) : ℝ)
      (((nodeWeight p i : ℤ) * compensationModeApprox 72 (if t = 0 then 0 else 2) m
        (radialNodeU p i) (radialNodeV i) : ℤ) / 2 ^ 64 : ℝ)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)] at h1
    have h2 : |((nodeWeight p i : ℤ) * compensationModeApprox 72 (if t = 0 then 0 else 2) m
        (radialNodeU p i) (radialNodeV i) : ℝ)| / 2 ^ 64 ≤ 2 ^ 71 * (2 ^ 72 + 2400) / 2 ^ 64 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    have h3 : (2 : ℝ) ^ 71 * (2 ^ 72 + 2400) / 2 ^ 64 + 1 / 2 < 2 ^ 80 := by norm_num
    push_cast at hr h1 h2 ⊢
    linarith
  exact_mod_cast hreal

/-- The 300 signed 82-bit slots decode to the weighted radial-mode integers for each of the two
radial types. -/
theorem signedSlot_rhoRow {t p i m : ℕ} (ht : t < 2) (hp : p < 24) (hi : i < 32)
    (hm : m < 300) : signedSlot 82 m (rhoRow t p i) = rhoWeighted t m p i := by
  rw [rhoRow_eq ht hp hi]
  have hfit : FitsSlot 82 (rhoWeighted t m p i) := by
    have := abs_rhoWeighted_lt (t := t) hp hi hm
    have hb : slotBias 82 = 2 ^ 81 := by rw [slotBias_eq]; norm_num
    unfold FitsSlot
    rw [hb]
    push_cast
    constructor <;> [linarith [abs_le.mp this.le]; linarith [abs_lt.mp this]]
  exact signedSlot_biasedPack hm hfit

/-! ### The grid numerators -/

/-- Every compensation coefficient block uses slot width at most 129. -/
theorem gridWidth_le (s : Fin 6) (b : ℕ) : gridWidth s b ≤ 129 := by
  unfold gridWidth
  generalize (⟨b % 10, Nat.mod_lt _ (by norm_num)⟩ : Fin 10) = j
  fin_cases s <;> fin_cases j <;> simp

/-- Widening compensation rows to 222-bit slots preserves all 150 coefficient numerators in each
active radial row. -/
theorem signedSlot_qRowWide (s : Fin 6) {m n : ℕ} (hm : m < 300) (hn : n < 150) :
    signedSlot 222 n (qRowWide s m) = compensationNumerator s ⟨m, hm⟩ ⟨n, hn⟩ := by
  have hgw := gridWidth_le s (m / 30)
  have hb : slotBias (gridWidth s (m / 30)) ≤ slotBias 222 :=
    slotBias_le_slotBias (by omega)
  have hlt : ∀ k < 150, Nat.add (slot (gridWidth s (m / 30)) k (gridRowNat s m))
      (slotBias 222 - slotBias (gridWidth s (m / 30))) < 2 ^ 222 := by
    intro k _
    have h1 := slot_lt (gridWidth s (m / 30)) k (gridRowNat s m)
    have h2 : 2 ^ gridWidth s (m / 30) ≤ 2 ^ 129 := Nat.pow_le_pow_right (by norm_num) hgw
    have h3 : slotBias 222 = 2 ^ 221 := by rw [slotBias_eq]; norm_num
    simp only [Nat.add_eq]
    omega
  unfold qRowWide signedSlot
  rw [slot_packed_eq hlt, ite_eq_left hn, compensationNumerator_eq_signedSlot]
  unfold signedSlot
  simp only [Nat.add_eq]
  push_cast [Nat.cast_sub hb]
  ring

/-- Each compensation coefficient numerator in the 300 by 150 grid has magnitude at most `2^128`. -/
theorem abs_compensationNumerator_le (s : Fin 6) (m : Fin 300) (n : Fin 150) :
    |compensationNumerator s m n| ≤ 2 ^ 128 := by
  rw [compensationNumerator_eq_signedSlot]
  unfold signedSlot
  have hgw := gridWidth_le s (m / 30)
  have h1 := slot_lt (gridWidth s (m / 30)) n (gridRowNat s m)
  have h2 : 2 ^ gridWidth s (m / 30) ≤ 2 ^ 129 := Nat.pow_le_pow_right (by norm_num) hgw
  have h3 : slotBias (gridWidth s (m / 30)) ≤ 2 ^ 128 := by
    rw [slotBias_eq]
    calc 2 ^ gridWidth s (m / 30) / 2 ≤ 2 ^ 129 / 2 := Nat.div_le_div_right h2
      _ = 2 ^ 128 := by norm_num
  have h4 : slot (gridWidth s (m / 30)) n (gridRowNat s m) < 2 * slotBias (gridWidth s (m / 30)) +
      1 := by
    rw [slotBias_eq]
    have := Nat.mod_add_div (2 ^ gridWidth s (m / 30)) 2
    rcases Nat.eq_zero_or_pos (gridWidth s (m / 30)) with h0 | h0
    · rw [h0] at h1 ⊢; simp at h1 ⊢; omega
    · have : 2 ^ gridWidth s (m / 30) % 2 = 0 := by
        rw [Nat.pow_mod]; simp [Nat.zero_pow h0]
      omega
  rw [abs_le]
  constructor <;> push_cast <;> omega

/-- The grid numerator of coefficient `(m, n)` of entry `s`, `0` outside the grid. -/
def qNum (s : Fin 6) (m n : ℕ) : ℤ :=
  if h : m < 300 ∧ n < 150 then compensationNumerator s ⟨m, h.1⟩ ⟨n, h.2⟩ else 0

/-- Every published coefficient is its grid numerator `qNum` over `2 ^ 128`. -/
theorem publishedCompensation_coefficient_qNum (s : Fin 6) (m : Fin 300) (n : Fin 150) :
    publishedCompensation.coefficient s m n = (qNum s m n : ℝ) / 2 ^ 128 := by
  rw [publishedCompensation_coefficient_eq]
  simp only [qNum, m.isLt, n.isLt, and_self, ↓reduceDIte]

/-- The exact combination `∑ₘ ρ'ₘ qₘₙ` behind slot `n` of the radial combination row. -/
def gCombination (s : Fin 6) (p i n : ℕ) : ℤ :=
  ∑ m ∈ range 300, rhoWeighted (rhoType s) m p i * qNum s m n

/-- Each of the six compensation entries selects one of the two weighted radial-mode types. -/
theorem rhoType_lt (s : Fin 6) : rhoType s < 2 := by
  unfold rhoType; split_ifs <;> norm_num

/-- Each exact radial compensation combination at a panel node has magnitude strictly below
`2^217`. -/
theorem abs_gCombination_lt (s : Fin 6) {p i n : ℕ} (hp : p < 24) (hi : i < 32) :
    |gCombination s p i n| < 2 ^ 217 := by
  unfold gCombination
  calc |∑ m ∈ range 300, rhoWeighted (rhoType s) m p i * qNum s m n|
      ≤ ∑ m ∈ range 300, |rhoWeighted (rhoType s) m p i * qNum s m n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range 300, (2 ^ 80 * 2 ^ 128 : ℤ) := sum_le_sum fun m hm ↦ by
        rw [abs_mul]
        have h1 := abs_rhoWeighted_lt (t := rhoType s) hp hi (mem_range.mp hm)
        have h2 : |qNum s m n| ≤ 2 ^ 128 := by
          unfold qNum
          split_ifs with h
          · exact abs_compensationNumerator_le _ _ _
          · simp
        exact mul_le_mul h1.le h2 (abs_nonneg _) (by positivity)
    _ < 2 ^ 217 := by simp

/-- Every active 222-bit slot of the raw node row decodes to its exact compensation combination. -/
theorem signedSlot_gNodeRaw (s : Fin 6) {p i n : ℕ} (hp : p < 24) (hi : i < 32) (hn : n < 150) :
    signedSlot 222 n (gNodeRaw s p i) = gCombination s p i n := by
  have hrows : ∀ m < 300, qRowWide s m < 2 ^ (222 * 150) := by
    intro m _
    unfold qRowWide
    refine packSlots_lt fun k _ ↦ ?_
    have hgw := gridWidth_le s (m / 30)
    have h1 := slot_lt (gridWidth s (m / 30)) k (gridRowNat s m)
    have h2 : 2 ^ gridWidth s (m / 30) ≤ 2 ^ 129 := Nat.pow_le_pow_right (by norm_num) hgw
    have h3 : slotBias 222 = 2 ^ 221 := by rw [slotBias_eq]; norm_num
    simp only [Nat.add_eq]
    omega
  have hterm (k : ℕ) (hk : k < 150) (m : ℕ) (hm : m ∈ range 300) :
      ((slot 82 m (rhoRow (rhoType s) p i) : ℤ) - slotBias 82) *
        signedSlot 222 k (qRowWide s m) = rhoWeighted (rhoType s) m p i * qNum s m k := by
    rw [mem_range] at hm
    rw [show ((slot 82 m (rhoRow (rhoType s) p i) : ℤ) - slotBias 82) =
        signedSlot 82 m (rhoRow (rhoType s) p i) from rfl,
      signedSlot_rhoRow (rhoType_lt s) hp hi hm, signedSlot_qRowWide s hm hk]
    unfold qNum
    simp only [hm, hk, and_self, ↓reduceDIte]
  unfold gNodeRaw
  rw [signedSlot_packedRowCombination hrows (fun k hk ↦ ?_) hn]
  · rw [sum_congr rfl (hterm n hn)]
    rfl
  · rw [sum_congr rfl (hterm k hk)]
    refine fitsSlot_of_natAbs_le (m := 2 ^ 217) ?_ (by norm_num)
    have h := (abs_gCombination_lt s (n := k) hp hi).le
    unfold gCombination at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h

set_option exponentiation.threshold 30000 in
/-- Slot `n` of the stored radial combination row is `2 ^ 63` plus the rounded combination
`∑ₘ ρ'ₘ qₘₙ / 2 ^ 146`. -/
theorem gNodeRowStored_slot (s : Fin 6) {p i n : ℕ} (hp : p < 24) (hi : i < 32)
    (hn : n < 150) :
    (slot 136 n (gNodeRowStored s p i) : ℤ) =
      (gCombination s p i n + 2 ^ 145) / 2 ^ 146 + 2 ^ 63 := by
  set raw := gNodeRaw s p i
  set r : ℕ → ℕ := fun k ↦ roundSlotBiased 222 136 146 (slot 222 k raw) with hr
  have hrk (k : ℕ) := roundSlotBiased_g (slot_lt 222 k raw)
  obtain ⟨hRlt, hRslot⟩ := slot_roundRowByHalving (w := 222) (o := 136) (s := 146) 8 (x := raw)
    (fun k _ ↦ (hrk k).1)
  have hR : roundRowByHalving 222 136 146 8 raw = packSlots 136 (150 + 106) r := by
    rw [← packSlots_slot hRlt]
    exact packSlots_congr fun k hk ↦ hRslot k hk
  have hC : constSlots 136 150 (slotBias 136 - 2 ^ 63) =
      packSlots 136 150 fun _ ↦ 2 ^ 135 - 2 ^ 63 := by
    rw [constSlots_eq (by norm_num), show slotBias 136 = 2 ^ 135 by rw [slotBias_eq]; norm_num]
  have hstored : gNodeRowStored s p i =
      (packSlots 136 (150 + 106) r - packSlots 136 150 fun _ ↦ 2 ^ 135 - 2 ^ 63) %
        2 ^ (136 * 150) := by
    rw [gNodeRowStored_eq s hp hi]
    unfold gNodeRow
    have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
    rw [hR, hC, hm, Nat.sub_eq, Nat.pow_eq]
  have hpos : 1 ≤ r 150 := by
    have := (hrk 150).2.1
    simp only [hr]
    omega
  obtain ⟨hle, heq⟩ := sub_constSlots_mod_eq (w := 136) (N := 150) (K := 106)
    (c := 2 ^ 135 - 2 ^ 63) (r := r) (fun k _ ↦ (hrk k).1)
    (by norm_num) hpos (fun k hk ↦ by
      rw [← hstored]
      exact lt_of_lt_of_le (gNodeRowStored_slot_lt s hp hi hk) (by norm_num))
  rw [hstored, heq, slot_packed_eq (fun k _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (hrk k).1),
    ite_eq_left hn]
  have hn' := (hrk n).2.2
  have hsg : ((slot 222 n raw : ℤ) - 2 ^ 221) = gCombination s p i n := by
    rw [← signedSlot_gNodeRaw s hp hi hn]
    unfold signedSlot
    rw [show slotBias 222 = 2 ^ 221 by rw [slotBias_eq]; norm_num]
    push_cast
    ring
  rw [hsg] at hn'
  rw [Nat.cast_sub (hle n hn)]
  simp only [hr] at hn' ⊢
  rw [hn']
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
