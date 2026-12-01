/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionFactors
public import CAS.Numerics.PackedRowMaps

/-!
# The node Gram matrix of one `β` row from the angular Gram matrices

At the node `βₐ` the value of a velocity factor of a field is `∑ₗ hₗ τₗ(θ)` with the first-stage
slots `h` (`massStageOne`) and angular functions `τₗ`. Summed over the nodes of a rule in `θ`
with weights `ω`, the products of two fields are `∑ₗ ∑ₗ' hᵢₗ hⱼₗ' Mₗₗ'` with the angular Gram
matrix `M`, which does not depend on the row: per field one packed combination
`gₗ = ∑ₗ' hⱼₗ' Mₗₗ'` of the stored columns of `M` and per pair one product (`massEntry_eq`).

The first-stage row is spread to the slot width of the columns (`massSpread`), the combination
`g` is moved from the full bias to the bias `2^471` (`massCombined`), and the dot product
`∑ₗ hᵢₗ gₗ` is the middle slot of one product less the bias terms
(`CAS.Numerics.sum_mul_eq_of_biased`). The slot widths are fixed by a priori
bounds: first-stage slots below `2^126`, columns below `2^336`, combinations below `2^470`, and
slots of width `624` for the products.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-- The width of the spread rows, the columns and the products. -/
def massWidth : ℕ := 368

/-- The bias of the combinations before the products. -/
def massBias : ℕ := 2 ^ 291

/-- The first-stage row of the velocity factor of array `arr` (`0` radial, `1` polar,
`2` swirl) and `β` kind `βk` at the node `a`: the combination of the data rows with the biased
`β` words, `150` slots of width `127`. -/
def massStageOne (N lit a : ℕ) (βk : Bool) (arr : ℕ) (rad pol sw : ℕ → ℕ) : ℕ :=
  packedRowCombination 127 150 (cond (Nat.beq arr 1) 301 300) (betaOffset βk 300)
    (betaCoef βk N 300 lit a) (cond (Nat.beq arr 0) rad (cond (Nat.beq arr 1) pol sw))

/-- A first-stage slot divided by `2^62` and rounded, with the bias `2^66` of width `67`. -/
def massRoundSlot (x : ℕ) : ℕ := roundSlotBiased 127 67 62 x

/-- The first-stage row with every slot divided by `2^62` and rounded, spread to slots of width
`massWidth`. -/
def massSpread (H : ℕ) : ℕ :=
  Nat.mod (mapRowByHalving massRoundSlot 127 massWidth 8 H) (Nat.pow 2 (massWidth * 150))

/-- The rounded first-stage value `h'ₗ` of slot `l`. -/
def massRounded (H l : ℕ) : ℤ := (massRoundSlot (slot 127 l H) : ℤ) - slotBias 67

/-- The combination `gₗ = ∑ₗ' h'ₗ' Mₗₗ'` of the stored columns `Mcol l'` (slot `149 - l` of
`Mcol l'` holds `Mₗₗ'`) with the rounded slots of the first-stage row `H`, moved to the bias
`massBias`. -/
def massCombined (H : ℕ) (Mcol : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.mod (packedRowCombination massWidth 150 150 (slotBias 67)
      (fun l ↦ slot massWidth l (massSpread H)) Mcol) (Nat.pow 2 (massWidth * 150)))
    (constSlots massWidth 150 (Nat.sub (slotBias massWidth) massBias))

/-- The row of ones. -/
def massOnes : ℕ := constSlots massWidth 150 1

/-- The dot product `∑ₗ h'ᵢₗ gⱼₗ` of a spread row and a combined row, from the middle slot of
their product and the two row sums. -/
def massEntry (Hs G : ℕ) : ℤ :=
  (slot massWidth 149 (Hs * G) : ℤ) - massBias * (slot massWidth 149 (Hs * massOnes) : ℤ) -
    slotBias 67 * (slot massWidth 149 (massOnes * G) : ℤ) + 150 * slotBias 67 * massBias

/-- A value of an array built by `Array.ofFn`. -/
theorem getD_ofFn_of_lt {α : Type} {n : ℕ} (f : Fin n → α) {k : ℕ} (hk : k < n) (d : α) :
    (Array.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hk]

/-! ### Soundness of one entry -/

set_option exponentiation.threshold 200000

/-- The rounded slots are below `2^67` and within `1/2` of the first-stage slots over `2^62`. -/
theorem massRoundSlot_spec (x : ℕ) (hx : x < 2 ^ 127) :
    massRoundSlot x < 2 ^ 67 ∧
      |((massRoundSlot x : ℤ) - slotBias 67 : ℝ) - ((x : ℤ) - slotBias 127 : ℝ) / 2 ^ 62| ≤
        1 / 2 := by
  have hz : |(x : ℝ) - slotBias 127| < 2 ^ (62 + 65) := by
    rw [slotBias_succ, abs_lt]
    have : (x : ℝ) < 2 ^ 127 := by exact_mod_cast hx
    constructor <;> push_cast <;> nlinarith
  obtain ⟨hlo, hlt⟩ := roundSlotBiased_fits (w := 127) (o := 67) (s := 62) (b := 65)
    (by norm_num) (by norm_num) hz
  exact ⟨hlt, abs_roundSlotBiased_sub_le (by norm_num) (by norm_num) hlo⟩

/-- The rounded first-stage values are at most `2^66` in absolute value. -/
theorem abs_massRounded_le (H l : ℕ) : |massRounded H l| ≤ 2 ^ 66 := by
  have h := (massRoundSlot_spec (slot 127 l H) (slot_lt _ _ _)).1
  unfold massRounded
  rw [slotBias_succ, abs_le]
  constructor <;> omega

/-- The 150-term product of spread input and mass-matrix slot bounds fits the mass slot width. -/
theorem mass_prod_bound : 150 * (2 * slotBias 67) * (2 * massBias) < 2 ^ massWidth := by
  rw [slotBias_succ]; unfold massBias massWidth; norm_num

/-- The spread-input sum against 150 unit coefficients fits the mass slot width. -/
theorem mass_onesX_bound : 150 * (2 * slotBias 67) * 1 < 2 ^ massWidth := by
  rw [slotBias_succ]; unfold massWidth; norm_num

/-- The mass-matrix input sum against 150 unit coefficients fits the mass slot width. -/
theorem mass_onesY_bound : 150 * 1 * (2 * massBias) < 2 ^ massWidth := by
  unfold massBias massWidth; norm_num

/-- The signed 150-term mass dot product fits after accounting for both input coefficient bounds. -/
theorem mass_fit_bound : 2 * 150 * 2 ^ 66 * 2 ^ 216 < 2 ^ massWidth := by
  unfold massWidth; norm_num

/-- The mass matrix offset is no larger than the signed bias of a mass-width slot. -/
theorem mass_bias_le : massBias ≤ slotBias massWidth := by
  unfold massBias massWidth; rw [slotBias_succ]; norm_num

/-- The spread row has the rounded slots of the first-stage row. -/
theorem slot_massSpread (H : ℕ) {l : ℕ} (hl : l < 150) :
    slot massWidth l (massSpread H) = massRoundSlot (slot 127 l H) := by
  have h := slot_mapRowByHalving (f := massRoundSlot) (w := 127) (o := massWidth) 8 (x := H)
    fun k _ ↦ ((massRoundSlot_spec _ (slot_lt _ _ _)).1).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by decide))
  change
    slot massWidth l (mapRowByHalving massRoundSlot 127 massWidth 8 H % 2 ^ (massWidth * 150)) = _
  rw [slot_mod_two_pow hl, h.2 l (by norm_num; omega)]

/-- Spreading a mass input row makes it fit 150 slots of the mass width. -/
theorem massSpread_lt (H : ℕ) : massSpread H < 2 ^ (massWidth * 150) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The slots of the combination before the move of the bias. -/
theorem signedSlot_massCombination {H : ℕ} {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) {l : ℕ} (hl : l < 150) :
    signedSlot massWidth (149 - l) (packedRowCombination massWidth 150 150 (slotBias 67)
      (fun l' ↦ slot massWidth l' (massSpread H)) Mcol) =
        ∑ l' ∈ range 150, massRounded H l' * M l l' := by
  have hcoef : ∀ j < 150, ((slot massWidth j (massSpread H) : ℕ) : ℤ) - slotBias 67 =
      massRounded H j := fun j hj ↦ by rw [slot_massSpread H hj]; rfl
  have hfit : ∀ k < 150, FitsSlot massWidth (∑ j ∈ range 150,
      ((slot massWidth j (massSpread H) : ℤ) - slotBias 67) * signedSlot massWidth k (Mcol j)) := by
    intro k hk
    have hk' : 149 - (149 - k) = k := by omega
    refine fitsSlot_sum_mul (a := 2 ^ 66) (b := 2 ^ 216) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      mass_fit_bound
    · rw [hcoef j hj]
      have := abs_massRounded_le H j
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · have := hMb (149 - k) (by omega) j hj
      rw [← hM (149 - k) (by omega) j hj, hk'] at this
      exact this
  rw [signedSlot_packedRowCombination hMlt hfit (by omega)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hcoef j (mem_range.mp hj), hM l hl j (mem_range.mp hj)]

/-- The combination is below `2^290` in absolute value. -/
theorem abs_sum_mul_le_of_bounds {H : ℕ} {M : ℕ → ℕ → ℤ}
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) {l : ℕ} (hl : l < 150) :
    |∑ l' ∈ range 150, massRounded H l' * M l l'| ≤ 2 ^ 290 := by
  calc |∑ l' ∈ range 150, massRounded H l' * M l l'| ≤
        ∑ l' ∈ range 150, |massRounded H l' * M l l'| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l' ∈ range 150, (2 : ℤ) ^ 66 * 2 ^ 216 := by
        refine sum_le_sum fun l' hl' ↦ ?_
        rw [abs_mul]
        have h2 : |M l l'| ≤ (2 : ℤ) ^ 216 := by
          rw [Int.abs_eq_natAbs]
          have := hMb l hl l' (mem_range.mp hl')
          exact_mod_cast this
        exact mul_le_mul (abs_massRounded_le H l') h2 (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ 290 := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- The combined row holds `gₗ + massBias` in slot `149 - l`. -/
theorem slot_massCombined {H : ℕ} {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) :
    massCombined H Mcol < 2 ^ (massWidth * 150) ∧ ∀ l < 150,
      (slot massWidth (149 - l) (massCombined H Mcol) : ℤ) =
        (∑ l' ∈ range 150, massRounded H l' * M l l') + massBias := by
  set C := packedRowCombination massWidth 150 150 (slotBias 67)
    (fun l' ↦ slot massWidth l' (massSpread H)) Mcol
  set Cm := C % 2 ^ (massWidth * 150)
  set c := slotBias massWidth - massBias
  have hCm : Cm < 2 ^ (massWidth * 150) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hslot : ∀ k < 150, slot massWidth k Cm = slot massWidth k C := fun k hk ↦
    slot_mod_two_pow hk C
  have hbias : massBias ≤ slotBias massWidth := mass_bias_le
  have hval : ∀ k < 150, (slot massWidth k C : ℤ) =
      (∑ l' ∈ range 150, massRounded H l' * M (149 - k) l') + slotBias massWidth := by
    intro k hk
    have h := signedSlot_massCombination (H := H) hMlt hM hMb (l := 149 - k) (by omega)
    rw [show 149 - (149 - k) = k by omega] at h
    rw [← h, signedSlot]
    ring
  have hge : ∀ k < 150, c ≤ slot massWidth k Cm := by
    intro k hk
    rw [hslot k hk]
    have h1 := hval k hk
    have h2 := abs_sum_mul_le_of_bounds (H := H) hMb (l := 149 - k) (by omega)
    have h3 : (2 : ℤ) ^ 290 ≤ massBias := by unfold massBias; norm_num
    have h4 := (abs_le.mp h2).1
    have : ((slotBias massWidth - massBias : ℕ) : ℤ) ≤ (slot massWidth k C : ℤ) := by
      push_cast [hbias]
      linarith
    exact_mod_cast this
  have hW : 0 < massWidth := by unfold massWidth; norm_num
  have hcomb : massCombined H Mcol = packSlots massWidth 150 (fun k ↦ slot massWidth k Cm - c) :=
    slot_sub_constSlots hW hCm hge
  have hlt : ∀ k < 150, slot massWidth k Cm - c < 2 ^ massWidth := fun k _ ↦
    (Nat.sub_le _ _).trans_lt (slot_lt _ _ _)
  refine ⟨hcomb ▸ packSlots_lt hlt, fun l hl ↦ ?_⟩
  rw [hcomb, slot_packed_eq hlt, ite_eq_left (by omega), hslot (149 - l) (by omega),
    Nat.cast_sub ((hslot (149 - l) (by omega)) ▸ hge (149 - l) (by omega)),
    hval (149 - l) (by omega), show 149 - (149 - l) = l by omega]
  have hc : (c : ℤ) = slotBias massWidth - massBias := by simp only [c]; push_cast [hbias]; ring
  rw [hc]
  ring

/-- **One entry of the node Gram matrix.** The dot product of the spread first-stage row of
field `i` with the combined row of field `j` is `∑ₗ ∑ₗ' h'ᵢₗ h'ⱼₗ' Mₗₗ'`. -/
theorem massEntry_eq {Hi Hj : ℕ} {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) :
    massEntry (massSpread Hi) (massCombined Hj Mcol) =
      ∑ l ∈ range 150, massRounded Hi l * ∑ l' ∈ range 150, massRounded Hj l' * M l l' := by
  obtain ⟨hGlt, hG⟩ := slot_massCombined (H := Hj) hMlt hM hMb
  set g : ℕ → ℤ := fun l ↦ ∑ l' ∈ range 150, massRounded Hj l' * M l l'
  set x : ℕ → ℤ := fun l ↦ massRounded Hi l
  have hβ : slotBias 67 = 2 ^ 66 := slotBias_succ 66
  have hxs : ∀ t < 150, (slot massWidth t (massSpread Hi) : ℤ) = x t + slotBias 67 := by
    intro t ht
    rw [slot_massSpread Hi ht]
    simp only [x, massRounded]
    ring
  have hys : ∀ t < 150,
      (slot massWidth t (massCombined Hj Mcol) : ℤ) = g (150 - 1 - t) + massBias := by
    intro t ht
    have := hG (149 - t) (by omega)
    rwa [show 149 - (149 - t) = t by omega] at this
  have hxb : ∀ t < 150, |x t| ≤ slotBias 67 := fun t _ ↦ by
    rw [hβ]; exact_mod_cast abs_massRounded_le Hi t
  have hyb : ∀ t < 150, |g t| ≤ massBias := fun t ht ↦ by
    have := abs_sum_mul_le_of_bounds (H := Hj) hMb ht
    have h3 : (2 : ℤ) ^ 290 ≤ massBias := by unfold massBias; norm_num
    exact this.trans h3
  have hP := slot_mul_eq_sum_biased (massSpread_lt Hi) hGlt hxs hys hxb hyb mass_prod_bound
  have hones : massOnes = packSlots massWidth 150 (fun _ ↦ 1) := constSlots_eq (by decide) 150 1
  have hSx : (slot massWidth 149 (massSpread Hi * massOnes) : ℤ) =
      ∑ t ∈ range 150, (x t + slotBias 67) := by
    rw [hones, ← packSlots_slot (massSpread_lt Hi), show (149 : ℕ) = 150 - 1 from rfl,
      slot_mul_middle_eq_sum (a := 2 * slotBias 67) (b := 1) (fun t ht ↦ ?_) (fun _ _ ↦ le_rfl)
        mass_onesX_bound]
    · push_cast
      refine sum_congr rfl fun t ht ↦ ?_
      rw [mul_one, hxs t (mem_range.mp ht)]
    · have h1 := hxs t ht
      have h2 := (abs_le.mp (hxb t ht)).2
      have h3 : (slot massWidth t (massSpread Hi) : ℤ) ≤ ((2 * slotBias 67 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast h3
  have hSy : (slot massWidth 149 (massOnes * massCombined Hj Mcol) : ℤ) =
      ∑ t ∈ range 150, (g t + massBias) := by
    rw [hones, ← packSlots_slot hGlt, show (149 : ℕ) = 150 - 1 from rfl,
      slot_mul_middle_eq_sum (a := 1) (b := 2 * massBias) (fun _ _ ↦ le_rfl) (fun t ht ↦ ?_)
        mass_onesY_bound]
    · push_cast
      refine sum_congr rfl fun t ht ↦ ?_
      rw [one_mul, show 150 - 1 - t = 149 - t from rfl, hG t (mem_range.mp ht)]
    · have h1 := hys t ht
      have h2 := (abs_le.mp (hyb (150 - 1 - t) (by omega))).2
      have h3 : (slot massWidth t (massCombined Hj Mcol) : ℤ) ≤ ((2 * massBias : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast h3
  have := sum_mul_eq_of_biased (q := 150) (β := slotBias 67) (β' := massBias) hP hSx hSy
  unfold massEntry
  rw [this]
  push_cast
  ring

/-! ### The weighted node sums of two factor rows -/

end NavierStokes.Nonuniqueness.FiniteRank
