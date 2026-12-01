/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationNode

/-!
# The coefficient rows of a node

From the biased cosines `c j` of a node (slots of `52` bits, within `2 ^ 48 + 2 ^ 13` of the bias
`2 ^ 50`), `fluidModeRows c` packs the integers `(m + 1) Z (m + 1) + m Z m`,
`Z 0 + 2 ∑_{i < m} Z (i + 1)` and their difference, `m ≤ 1200`, with
`Z i = c (i + 1) + 2 c i + c |i - 1| - 4 · 2 ^ 50` (`fluidModeZ`), in biased slots of `64` bits
(`signedSlot_fluidModeRows`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-- `Z i = c (i + 1) + 2 c i + c |i - 1| - 4 · 2 ^ 50` for the biased cosines `c`. -/
def fluidModeZ (c i : ℕ) : ℤ :=
  (slot 52 (i + 1) c : ℤ) + 2 * slot 52 i c + slot 52 (Nat.dist i 1) c - 4 * 2 ^ 50

/-- The radial derivative mode `(m + 1) Z (m + 1) + m Z m`. -/
def fluidModeRadial (c m : ℕ) : ℤ := (m + 1) * fluidModeZ c (m + 1) + m * fluidModeZ c m

/-- The quotient mode `Z 0 + 2 ∑_{i < m} Z (i + 1)`. -/
def fluidModeQuotient (c m : ℕ) : ℤ := fluidModeZ c 0 + 2 * ∑ i ∈ range m, fluidModeZ c (i + 1)

/-- The biased natural values of the three rows at `m`. -/
def fluidModeBiased (c m : ℕ) : ℕ × ℕ × ℕ :=
  ((fluidModeRadial c m + 2 ^ 63).toNat, (fluidModeQuotient c m + 2 ^ 63).toNat,
    (fluidModeRadial c m - fluidModeQuotient c m + 2 ^ 63).toNat)

/-- The next biased `Z` of the fold. -/
def fluidModeNextZ (c m : ℕ) : ℕ :=
  slot 52 (m + 2) c + 2 * slot 52 (m + 1) c + (slot 52 m c + 2 ^ 52)

/-- The next biased radial value of the fold. -/
def fluidModeNextR (c m Z : ℕ) : ℕ :=
  (m + 1) * fluidModeNextZ c m + m * Z + 2 ^ 63 - (2 * m + 1) * 2 ^ 53

/-- One step of the fold, in the terms of its definition. -/
private theorem fluidModeRowsAux_succ_raw (c n m Z Q aR aQ aD : ℕ) :
    fluidModeRowsAux c (n + 1) m Z Q aR aQ aD =
      fluidModeRowsAux c n (Nat.add m 1)
        (Nat.add (Nat.add (slot 52 (Nat.add m 2) c) (Nat.mul 2 (slot 52 (Nat.add m 1) c)))
          (Nat.add (slot 52 m c) (2 ^ 52)))
        (Nat.sub (Nat.add Q (Nat.mul 2 (Nat.add (Nat.add (slot 52 (Nat.add m 2) c)
          (Nat.mul 2 (slot 52 (Nat.add m 1) c))) (Nat.add (slot 52 m c) (2 ^ 52))))) (2 ^ 54))
        (Nat.add aR (Nat.shiftLeft (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.add m 1)
          (Nat.add (Nat.add (slot 52 (Nat.add m 2) c) (Nat.mul 2 (slot 52 (Nat.add m 1) c)))
            (Nat.add (slot 52 m c) (2 ^ 52)))) (Nat.mul m Z)) (2 ^ 63))
          (Nat.mul (Nat.add (Nat.mul 2 m) 1) (2 ^ 53))) (Nat.mul 64 m)))
        (Nat.add aQ (Nat.shiftLeft Q (Nat.mul 64 m)))
        (Nat.add aD (Nat.shiftLeft (Nat.sub (Nat.add (Nat.sub (Nat.add (Nat.add (Nat.mul
          (Nat.add m 1) (Nat.add (Nat.add (slot 52 (Nat.add m 2) c)
            (Nat.mul 2 (slot 52 (Nat.add m 1) c))) (Nat.add (slot 52 m c) (2 ^ 52))))
          (Nat.mul m Z)) (2 ^ 63)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) (2 ^ 53))) (2 ^ 63)) Q)
          (Nat.mul 64 m))) := by
  simp only [fluidModeRowsAux]

private theorem fluidModeRowsAux_succ (c n m Z Q aR aQ aD : ℕ) :
    fluidModeRowsAux c (n + 1) m Z Q aR aQ aD =
      fluidModeRowsAux c n (m + 1) (fluidModeNextZ c m) (Q + 2 * fluidModeNextZ c m - 2 ^ 54)
        (aR + fluidModeNextR c m Z <<< (64 * m)) (aQ + Q <<< (64 * m))
        (aD + (fluidModeNextR c m Z + 2 ^ 63 - Q) <<< (64 * m)) := by
  rw [fluidModeRowsAux_succ_raw]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.shiftLeft_eq', fluidModeNextZ, fluidModeNextR]

private theorem toNat_of {x : ℕ} {v : ℤ} (h : (x : ℤ) = v) : x = v.toNat := by
  rw [← h, Int.toNat_natCast]

private theorem packSlots_add_shiftLeft {m x : ℕ} {f : ℕ → ℕ} (hx : x = f m) :
    packSlots 64 m f + x <<< (64 * m) = packSlots 64 (m + 1) f := by
  rw [packSlots_succ, hx, Nat.shiftLeft_eq]

section Bounds

variable {c : ℕ}
  (hc : ∀ j ≤ 1202, (slot 52 j c : ℤ) - 2 ^ 50 ≤ 2 ^ 48 + 2 ^ 13 ∧
    (2 : ℤ) ^ 50 - slot 52 j c ≤ 2 ^ 48 + 2 ^ 13)
include hc

private theorem abs_fluidModeZ_le {i : ℕ} (hi : i ≤ 1201) :
    |fluidModeZ c i| ≤ 4 * (2 ^ 48 + 2 ^ 13) := by
  have h1 := hc (i + 1) (by omega)
  have h2 := hc i (by omega)
  have h3 := hc (Nat.dist i 1) (by unfold Nat.dist; omega)
  rw [fluidModeZ, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem abs_fluidModeRadial_le {m : ℕ} (hm : m ≤ 1200) :
    |fluidModeRadial c m| ≤ (2 * m + 1) * (4 * (2 ^ 48 + 2 ^ 13)) := by
  have h1 := abs_fluidModeZ_le hc (i := m + 1) (by omega)
  have h2 := abs_fluidModeZ_le hc (i := m) (by omega)
  rw [fluidModeRadial]
  calc _ ≤ |((m : ℤ) + 1) * fluidModeZ c (m + 1)| + |(m : ℤ) * fluidModeZ c m| := abs_add_le _ _
    _ ≤ ((m : ℤ) + 1) * (4 * (2 ^ 48 + 2 ^ 13)) + m * (4 * (2 ^ 48 + 2 ^ 13)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m + 1),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
        gcongr
    _ = _ := by ring

private theorem abs_fluidModeQuotient_le {m : ℕ} (hm : m ≤ 1200) :
    |fluidModeQuotient c m| ≤ (2 * m + 1) * (4 * (2 ^ 48 + 2 ^ 13)) := by
  have h0 := abs_fluidModeZ_le hc (i := 0) (by omega)
  have hs : |∑ i ∈ range m, fluidModeZ c (i + 1)| ≤ m * (4 * (2 ^ 48 + 2 ^ 13)) := by
    calc _ ≤ ∑ i ∈ range m, |fluidModeZ c (i + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range m, (4 * (2 ^ 48 + 2 ^ 13) : ℤ) :=
          sum_le_sum fun i hi ↦ abs_fluidModeZ_le hc (by have := mem_range.mp hi; omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [fluidModeQuotient]
  calc _ ≤ |fluidModeZ c 0| + |2 * ∑ i ∈ range m, fluidModeZ c (i + 1)| := abs_add_le _ _
    _ ≤ 4 * (2 ^ 48 + 2 ^ 13) + 2 * (m * (4 * (2 ^ 48 + 2 ^ 13))) := by
        rw [abs_mul, abs_two]; gcongr
    _ = _ := by ring

/-- The radial and quotient modes are below `2 ^ 62` in absolute value. -/
theorem abs_fluidModes_lt {m : ℕ} (hm : m ≤ 1200) :
    |fluidModeRadial c m| < 2 ^ 62 ∧ |fluidModeQuotient c m| < 2 ^ 62 := by
  have hm' : (m : ℤ) ≤ 1200 := by exact_mod_cast hm
  constructor
  · calc _ ≤ (2 * (m : ℤ) + 1) * (4 * (2 ^ 48 + 2 ^ 13)) := abs_fluidModeRadial_le hc hm
      _ < 2 ^ 62 := by nlinarith
  · calc _ ≤ (2 * (m : ℤ) + 1) * (4 * (2 ^ 48 + 2 ^ 13)) := abs_fluidModeQuotient_le hc hm
      _ < 2 ^ 62 := by nlinarith

private theorem fluidModeRowsAux_spec (n : ℕ) : ∀ m Z Q aR aQ aD, m + n ≤ 1201 →
    Z = (fluidModeZ c m + 2 ^ 53).toNat → Q = (fluidModeQuotient c m + 2 ^ 63).toNat →
    aR = packSlots 64 m (fun k ↦ (fluidModeBiased c k).1) →
    aQ = packSlots 64 m (fun k ↦ (fluidModeBiased c k).2.1) →
    aD = packSlots 64 m (fun k ↦ (fluidModeBiased c k).2.2) →
    fluidModeRowsAux c n m Z Q aR aQ aD =
      (packSlots 64 (m + n) fun k ↦ (fluidModeBiased c k).1,
        packSlots 64 (m + n) fun k ↦ (fluidModeBiased c k).2.1,
        packSlots 64 (m + n) fun k ↦ (fluidModeBiased c k).2.2) := by
  induction n with
  | zero =>
    intro m Z Q aR aQ aD _ _ _ hR hQ hD
    subst hR hQ hD
    rw [Nat.add_zero]
    rfl
  | succ n ih =>
    intro m Z Q aR aQ aD hmn hZ hQ haR haQ haD
    rw [fluidModeRowsAux_succ, show m + (n + 1) = m + 1 + n by omega]
    have hm : m ≤ 1200 := by omega
    obtain ⟨hR, hQb⟩ := abs_fluidModes_lt hc hm
    have hZ0 := abs_fluidModeZ_le hc (i := m) (by omega)
    have hZ1 := abs_fluidModeZ_le hc (i := m + 1) (by omega)
    rw [abs_lt] at hR hQb
    rw [abs_le] at hZ0 hZ1
    have hZn : (Z : ℤ) = fluidModeZ c m + 2 ^ 53 := by
      rw [hZ]; exact Int.toNat_of_nonneg (by linarith)
    have hQn : (Q : ℤ) = fluidModeQuotient c m + 2 ^ 63 := by
      rw [hQ]; exact Int.toNat_of_nonneg (by linarith)
    have hZ' : (fluidModeNextZ c m : ℤ) = fluidModeZ c (m + 1) + 2 ^ 53 := by
      have hd : Nat.dist (m + 1) 1 = m := by unfold Nat.dist; omega
      simp only [fluidModeNextZ, fluidModeZ, hd]
      push_cast
      ring
    have hRv : (fluidModeNextR c m Z : ℤ) = fluidModeRadial c m + 2 ^ 63 := by
      have hle : (2 * m + 1) * 2 ^ 53 ≤ (m + 1) * fluidModeNextZ c m + m * Z + 2 ^ 63 := by
        have : (((2 * m + 1) * 2 ^ 53 : ℕ) : ℤ) ≤
            (((m + 1) * fluidModeNextZ c m + m * Z + 2 ^ 63 : ℕ) : ℤ) := by
          push_cast
          rw [hZ', hZn]
          have := hR.1
          rw [fluidModeRadial] at this
          nlinarith
        exact_mod_cast this
      rw [fluidModeNextR, Nat.cast_sub hle]
      push_cast
      rw [hZ', hZn, fluidModeRadial]
      ring
    have hQ' : ((Q + 2 * fluidModeNextZ c m - 2 ^ 54 : ℕ) : ℤ) =
        fluidModeQuotient c (m + 1) + 2 ^ 63 := by
      have hq1 : fluidModeQuotient c (m + 1) =
          fluidModeQuotient c m + 2 * fluidModeZ c (m + 1) := by
        simp only [fluidModeQuotient, sum_range_succ]; ring
      have hle : 2 ^ 54 ≤ Q + 2 * fluidModeNextZ c m := by
        have : ((2 ^ 54 : ℕ) : ℤ) ≤ ((Q + 2 * fluidModeNextZ c m : ℕ) : ℤ) := by
          push_cast; rw [hQn, hZ']; linarith
        exact_mod_cast this
      rw [Nat.cast_sub hle]
      push_cast
      rw [hQn, hZ', hq1]
      ring
    have hDv : ((fluidModeNextR c m Z + 2 ^ 63 - Q : ℕ) : ℤ) =
        fluidModeRadial c m - fluidModeQuotient c m + 2 ^ 63 := by
      have hle : Q ≤ fluidModeNextR c m Z + 2 ^ 63 := by
        have : ((Q : ℕ) : ℤ) ≤ ((fluidModeNextR c m Z + 2 ^ 63 : ℕ) : ℤ) := by
          push_cast; rw [hQn, hRv]; linarith
        exact_mod_cast this
      rw [Nat.cast_sub hle]
      push_cast
      rw [hQn, hRv]
      ring
    refine ih (m + 1) _ _ _ _ _ (by omega) (toNat_of hZ') (toNat_of hQ') ?_ ?_ ?_
    · rw [haR]; exact packSlots_add_shiftLeft (toNat_of hRv)
    · rw [haQ]; exact packSlots_add_shiftLeft hQ
    · rw [haD]; exact packSlots_add_shiftLeft (toNat_of hDv)

private theorem fluidModeBiased_cast {m : ℕ} (hm : m ≤ 1200) :
    ((fluidModeBiased c m).1 : ℤ) = fluidModeRadial c m + 2 ^ 63 ∧
      ((fluidModeBiased c m).2.1 : ℤ) = fluidModeQuotient c m + 2 ^ 63 ∧
      ((fluidModeBiased c m).2.2 : ℤ) = fluidModeRadial c m - fluidModeQuotient c m + 2 ^ 63 := by
  obtain ⟨hR, hQ⟩ := abs_fluidModes_lt hc hm
  rw [abs_lt] at hR hQ
  refine ⟨Int.toNat_of_nonneg ?_, Int.toNat_of_nonneg ?_, Int.toNat_of_nonneg ?_⟩ <;> linarith

private theorem fluidModeBiased_lt {m : ℕ} (hm : m ≤ 1200) :
    (fluidModeBiased c m).1 < 2 ^ 64 ∧ (fluidModeBiased c m).2.1 < 2 ^ 64 ∧
      (fluidModeBiased c m).2.2 < 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := fluidModeBiased_cast hc hm
  obtain ⟨hR, hQ⟩ := abs_fluidModes_lt hc hm
  rw [abs_lt] at hR hQ
  refine ⟨?_, ?_, ?_⟩
  · have : ((fluidModeBiased c m).1 : ℤ) < 2 ^ 64 := by rw [h1]; linarith
    exact_mod_cast this
  · have : ((fluidModeBiased c m).2.1 : ℤ) < 2 ^ 64 := by rw [h2]; linarith
    exact_mod_cast this
  · have : ((fluidModeBiased c m).2.2 : ℤ) < 2 ^ 64 := by rw [h3]; linarith
    exact_mod_cast this

private theorem fluidModeRows_eq : fluidModeRows c =
    (packSlots 64 1201 fun k ↦ (fluidModeBiased c k).1,
      packSlots 64 1201 fun k ↦ (fluidModeBiased c k).2.1,
      packSlots 64 1201 fun k ↦ (fluidModeBiased c k).2.2) := by
  have hrows : fluidModeRows c = fluidModeRowsAux c 1201 0
      (Nat.add (Nat.mul 2 (Nat.add (slot 52 1 c) (slot 52 0 c))) (2 ^ 52))
      (Nat.sub (Nat.add (Nat.add (Nat.mul 2 (Nat.add (slot 52 1 c) (slot 52 0 c))) (2 ^ 52))
        (2 ^ 63)) (2 ^ 53)) 0 0 0 := by
    simp only [fluidModeRows]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hrows
  have hd : Nat.dist 0 1 = 1 := rfl
  have hZ : ((2 * (slot 52 1 c + slot 52 0 c) + 2 ^ 52 : ℕ) : ℤ) = fluidModeZ c 0 + 2 ^ 53 := by
    simp only [fluidModeZ, hd]
    push_cast
    ring
  have hle : 2 ^ 53 ≤ 2 * (slot 52 1 c + slot 52 0 c) + 2 ^ 52 + 2 ^ 63 := by
    have : (2 : ℕ) ^ 53 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hQ : ((2 * (slot 52 1 c + slot 52 0 c) + 2 ^ 52 + 2 ^ 63 - 2 ^ 53 : ℕ) : ℤ) =
      fluidModeQuotient c 0 + 2 ^ 63 := by
    rw [Nat.cast_sub hle]
    push_cast
    simp only [fluidModeQuotient, fluidModeZ, hd, range_zero, sum_empty]
    ring
  have h := fluidModeRowsAux_spec hc 1201 0 _ _ 0 0 0 (by norm_num) (toNat_of hZ) (toNat_of hQ)
    rfl rfl rfl
  rwa [Nat.zero_add, ← hrows] at h

/-- The slots of the three coefficient rows. -/
theorem signedSlot_fluidModeRows {m : ℕ} (hm : m ≤ 1200) :
    signedSlot 64 m (fluidModeRows c).1 = fluidModeRadial c m ∧
      signedSlot 64 m (fluidModeRows c).2.1 = fluidModeQuotient c m ∧
      signedSlot 64 m (fluidModeRows c).2.2 = fluidModeRadial c m - fluidModeQuotient c m := by
  have hb : (slotBias 64 : ℤ) = 2 ^ 63 := by rw [slotBias_eq]; norm_num
  have hlt := fun k (hk : k < 1201) ↦ fluidModeBiased_lt hc (m := k) (by omega)
  obtain ⟨h1, h2, h3⟩ := fluidModeBiased_cast hc hm
  have hm' : m < 1201 := by omega
  rw [fluidModeRows_eq hc]
  simp only [signedSlot, hb, slot_packed_eq (fun k hk ↦ (hlt k hk).1),
    slot_packed_eq (fun k hk ↦ (hlt k hk).2.1), slot_packed_eq (fun k hk ↦ (hlt k hk).2.2),
    hm', ↓reduceIte, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Bounds

end NavierStokes.SpectralProfile
