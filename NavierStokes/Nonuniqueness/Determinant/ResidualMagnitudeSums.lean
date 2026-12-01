/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualProfileStageBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualSeriesBounds

/-!
# Weighted absolute sums of the stored rows of the residual kernel

The error budget of a residual row needs, for every first-stage vector, the sums
`∑_m |d_m| w(m)` of its data coefficients against the weights `1`, `2m + 1` and `(2m + 1)^2`
(`resStageWt`), and, for every stored family row, the sum of its absolute integers and the
number of its nonzero numerators. Here they are natural-number programs over the stored lists:
`resColSum` adds a weighted absolute column of rows stored from the last, and the checks
`resProfCheck` and `resFamCheck` compare stored literals with these programs slot by slot (the
field sums of a family of fields are `Shifted.resStageCheck`). A passing check gives the real sums
of the profile stage coefficients (`sum_abs_resProfCoeff_of_check`), of the rounded family rows
(`sum_abs_resRowInt_eq`) and the counts `famNnz` (`famNumbers_of_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-! ### Weighted columns of stored rows -/

/-- `f i x₀ + f (i + 1) x₁ + ⋯` over the list `x₀, x₁, …`. -/
def resIdxSum (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, i => Nat.add (f i x) (resIdxSum f xs (i + 1))

/-- The recursive indexed list sum is the finite sum over list positions, with the supplied starting
index added to each position. -/
theorem resIdxSum_eq (f : ℕ → ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    resIdxSum f xs i = ∑ t ∈ range xs.length, f (i + t) (xs.getD t 0) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [resIdxSum, ih, List.length_cons, sum_range_succ', Nat.add_eq, Nat.add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    congr 1
    exact sum_congr rfl fun t _ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 t]

/-- The weights of the stage sums: `1` (`j = 0`), `2m + 1` (`j = 1`), `(2m + 1)^2` (`j = 2`). -/
def resStageWt (j m : ℕ) : ℕ :=
  cond (Nat.beq j 0) 1 (cond (Nat.beq j 1) (2 * m + 1) ((2 * m + 1) ^ 2))

/-- The zeroth stage weight is constant one, measuring the unweighted absolute source sum. -/
theorem resStageWt_zero (m : ℕ) : resStageWt 0 m = 1 := rfl

/-- The first stage weight is the odd radial frequency `2*m+1`, measuring first-derivative
magnitudes and errors. -/
theorem resStageWt_one (m : ℕ) : resStageWt 1 m = 2 * m + 1 := rfl

/-- The second stage weight is the squared odd frequency, measuring second-derivative magnitudes and
errors. -/
theorem resStageWt_two (m : ℕ) : resStageWt 2 m = (2 * m + 1) ^ 2 := rfl

/-- The weighted absolute column `k` of `n` rows of slots of width `w` stored from the last row:
`∑_t |slot k of xs[t]| · resStageWt j (n - 1 - t)`. -/
def resColSum (w k j n : ℕ) (xs : List ℕ) : ℕ :=
  resIdxSum (fun t x ↦ Nat.mul (slotAbs w k x) (resStageWt j (n - 1 - t))) xs 0

/-- For a list of exactly `n` reverse-stored rows, the packed column sum is the absolute-slot sum in
increasing radial-index order with the matching frequency weights. -/
theorem resColSum_eq {w k j n : ℕ} {xs : List ℕ} (hn : xs.length = n) :
    resColSum w k j n xs =
      ∑ m ∈ range n, slotAbs w k (xs.getD (n - 1 - m) 0) * resStageWt j m := by
  rw [resColSum, resIdxSum_eq, hn]
  simp only [Nat.zero_add, Nat.mul_eq]
  rw [← sum_range_reflect (fun m ↦ slotAbs w k (xs.getD (n - 1 - m) 0) * resStageWt j m) n]
  refine sum_congr rfl fun t ht ↦ ?_
  have := mem_range.mp ht
  rw [show n - 1 - (n - 1 - t) = t by omega]

/-- A slot of a block of `q` slots of width `w` is a slot of the whole row. -/
theorem slotAbs_slot_mul {w q k i : ℕ} (hk : k < q) (x : ℕ) :
    slotAbs w k (slot (w * q) i x) = slotAbs w (q * i + k) x := by
  unfold slotAbs
  rw [slot_slot_mul hk]

/-- The natural packed-slot absolute value casts to the real absolute value of the corresponding
signed slot. -/
theorem cast_slotAbs_real (w k x : ℕ) : ((slotAbs w k x : ℕ) : ℝ) = |(signedSlot w k x : ℝ)| := by
  have h := cast_slotAbs w k x
  exact_mod_cast h

/-! ### The profile first stage -/

/-- The weighted absolute column `l` of the profile source `src`. -/
def resProfColSum (src l j : ℕ) : ℕ :=
  resColSum 232 l j (residualKernel.pnrows src) (residualKernel.pdata src)

/-- The weighted absolute columns of the profile sources: slot `300 src + 2 l + j`. -/
def resProfPack : ℕ := packSlots 256 900 fun t ↦ resProfColSum (t / 300) (t % 300 / 2) (t % 2)

/-- The check of a stored literal of the profile source `src`, slot by slot. -/
def resProfCheck (lit src : ℕ) : Bool :=
  natAll 300 fun t ↦ Nat.beq (slot 256 (300 * src + t) lit) (resProfColSum src (t / 2) (t % 2))

/-- **The profile sums.** A passing check of the profile source `src` gives the weighted sums of
the absolute coefficients `resProfCoeff src l m` at the scale `2^136`. -/
theorem sum_abs_resProfCoeff_of_check {lit src : ℕ} (h : resProfCheck lit src = true)
    (hs : src < 3) {l j : ℕ} (hl : l < 150) (hj : j < 2) :
    ∑ m ∈ range (residualKernel.pnrows src), |resProfCoeff src l m| * (resStageWt j m : ℝ) =
      (slot 256 (300 * src + (2 * l + j)) lit : ℝ) / 2 ^ 136 := by
  unfold resProfCheck at h
  have h1 := Nat.eq_of_beq_eq_true (natAll_spec h (j := 2 * l + j) (by omega))
  rw [show (2 * l + j) / 2 = l by omega, show (2 * l + j) % 2 = j by omega] at h1
  rw [h1, resProfColSum, resColSum_eq (residualKernel_pdataSpec hs).length]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [cast_slotAbs_real, show (residualKernel.pdata src).getD
    (residualKernel.pnrows src - 1 - m) 0 = residualKernel.pdataRow src m from rfl,
    signedSlot_pdataRow hs hl (mem_range.mp hm), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136)]
  field_simp

/-! ### The family rows -/

/-- The stored rows of the family `F < 18`. -/
def resFamListAll (F : ℕ) : List ℕ :=
  cond (Nat.beq F 0) resFamList0 <| cond (Nat.beq F 1) resFamList1 <|
  cond (Nat.beq F 2) resFamList2 <| cond (Nat.beq F 3) resFamList3 <|
  cond (Nat.beq F 4) resFamList4 <| cond (Nat.beq F 5) resFamList5 <|
  cond (Nat.beq F 6) resFamList6 <| cond (Nat.beq F 7) resFamList7 <|
  cond (Nat.beq F 8) resFamList8 <| cond (Nat.beq F 9) resFamList9 <|
  cond (Nat.beq F 10) resFamList10 <| cond (Nat.beq F 11) resFamList11 <|
  cond (Nat.beq F 12) resFamList12 <| cond (Nat.beq F 13) resFamList13 <|
  cond (Nat.beq F 14) resFamList14 <| cond (Nat.beq F 15) resFamList15 <|
  cond (Nat.beq F 16) resFamList16 <| resFamList17

/-- Every one of the eighteen family lists contains the prescribed rounded row at `l < 150`, and
that row passes its 71-bit signed guard in 160-bit slots over the full compact length plus one. -/
theorem resFamListAll_getD {F l : ℕ} (hF : F < 18) (hl : l < 150) :
    (resFamListAll F).getD l 0 = resFamRow F l ∧
      signedGuardCheck 160 71 (resFamLen F + 1) ((resFamListAll F).getD l 0) = true := by
  interval_cases F
  · exact resFamList0_getD hl
  · exact resFamList1_getD hl
  · exact resFamList2_getD hl
  · exact resFamList3_getD hl
  · exact resFamList4_getD hl
  · exact resFamList5_getD hl
  · exact resFamList6_getD hl
  · exact resFamList7_getD hl
  · exact resFamList8_getD hl
  · exact resFamList9_getD hl
  · exact resFamList10_getD hl
  · exact resFamList11_getD hl
  · exact resFamList12_getD hl
  · exact resFamList13_getD hl
  · exact resFamList14_getD hl
  · exact resFamList15_getD hl
  · exact resFamList16_getD hl
  · exact resFamList17_getD hl

/-- `∑_u |resRowInt F l (2u + parity)|` from the stored row. -/
def resFamAbsSum (F l : ℕ) : ℕ :=
  natSum (resFamLen F) fun u ↦ slotAbs 160 (u + 1) ((resFamListAll F).getD l 0)

/-- The number of nonzero numerators of the row `l` of the family `F`. -/
def resFamNnzNat (F l : ℕ) : ℕ :=
  natSum (resFamLen F) fun u ↦ if resNum F l (2 * u + resPar F) = 0 then 0 else 1

/-- The family numbers in slots `150 F + l`: the absolute sums in slots of `128` bits. -/
def resFamAbsPack : ℕ := packSlots 128 2700 fun t ↦ resFamAbsSum (t / 150) (t % 150)

/-- The counts of nonzero numerators in slots of `16` bits. -/
def resFamNnzPack : ℕ := packSlots 16 2700 fun t ↦ resFamNnzNat (t / 150) (t % 150)

/-- The check of the stored family numbers of the family `F`, slot by slot. -/
def resFamCheck (litA litN F : ℕ) : Bool :=
  natAll 150 fun l ↦ Nat.beq (slot 128 (150 * F + l) litA) (resFamAbsSum F l) &&
    Nat.beq (slot 16 (150 * F + l) litN) (resFamNnzNat F l)

/-- For a valid family row, the computed packed absolute sum equals the true sum of absolute rounded
coefficients over the parity-selected compact indices. -/
theorem sum_abs_resRowInt_eq {F l : ℕ} (hF : F < 18) (hl : l < 150) :
    ∑ u ∈ range (resFamLen F), |(resRowInt F l (2 * u + resPar F) : ℝ)| =
      (resFamAbsSum F l : ℝ) := by
  obtain ⟨hrow, hg⟩ := resFamListAll_getD hF hl
  rw [resFamAbsSum, natSum_eq_sum]
  push_cast
  refine sum_congr rfl fun u hu ↦ ?_
  rw [cast_slotAbs_real, hrow, signedSlot_resFamRow le_rfl (hrow ▸ hg)
    (by have := mem_range.mp hu; omega), resRowSlot_succ]

/-- The analytic count of nonzero family numerators agrees with the natural-number program that sums
their compact-slot indicators. -/
theorem famNnz_eq_nat (F l : ℕ) : famNnz F l = resFamNnzNat F l := by
  rw [famNnz, card_filter, resFamNnzNat, natSum_eq_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases h : resNum F l (2 * u + resPar F) = 0 <;> simp [h]

/-- **The family numbers.** A passing check of the family `F` gives the absolute sums of its
rounded rows and the counts of its nonzero numerators. -/
theorem famNumbers_of_check {litA litN F : ℕ} (h : resFamCheck litA litN F = true) (hF : F < 18)
    {l : ℕ} (hl : l < 150) :
    ∑ u ∈ range (resFamLen F), |(resRowInt F l (2 * u + resPar F) : ℝ)| =
      (slot 128 (150 * F + l) litA : ℝ) ∧ famNnz F l = slot 16 (150 * F + l) litN := by
  unfold resFamCheck at h
  have h1 := natAll_spec h hl
  rw [Bool.and_eq_true] at h1
  rw [sum_abs_resRowInt_eq hF hl, Nat.eq_of_beq_eq_true h1.1, famNnz_eq_nat,
    Nat.eq_of_beq_eq_true h1.2]
  exact ⟨rfl, rfl⟩

end NavierStokes.Nonuniqueness.Determinant
