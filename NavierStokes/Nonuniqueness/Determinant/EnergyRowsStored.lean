/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows0Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows0Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows0Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows0Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows0Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows1Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows1Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows1Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows1Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows1Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows3Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows3Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows3Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows3Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows3Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows4Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows4Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows4Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows4Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows4Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows5Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows5Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows5Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows5Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows5Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows6Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows6Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows6Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows6Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows6Part4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows7Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows7Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows7Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows7Part3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows7Part4
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The stored angular rows of the energy kernel

`energyRowTable f l` is the stored packed row of family `f < 8` and index `l < 150` (601 slots
of 496 bits, the rows at `2^64`), and the zero row otherwise. With the row certificates and the
stored central binomial coefficients, an energy kernel with these rows satisfies the row and
shape hypotheses (`rowsSpec_energyRowTable`) and the row bounds of `Valid` with `Kmax = 2^72`
(`energyRowTable_lt`, `natAbs_signedSlot_energyRowTable_le`); the rows have `ℓ¹` norms at most
`302` (`famNorm_energyRows_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics NavierStokes.SpectralProfile

/-- The packed zero row. -/
def energyZeroRow : ℕ := biasedPack 496 (4 * 150 + 1) fun _ ↦ 0

/-- The stored angular rows, the zero row outside `f < 8`, `l < 150`. -/
def energyRowTable (f l : ℕ) : ℕ :=
  if l < 150 then
    match f with
    | 0 => energyRows0At l
    | 1 => energyRows1At l
    | 2 => energyRows2At l
    | 3 => energyRows3At l
    | 4 => energyRows4At l
    | 5 => energyRows5At l
    | 6 => energyRows6At l
    | 7 => energyRows7At l
    | _ => energyZeroRow
  else energyZeroRow

private theorem of_part {f lo n : ℕ} {T : ℕ → ℕ}
    (h : ∀ j : Fin n, T (lo + j) = energyRowPack 496 150 64 f (lo + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (lo + j) = true) {l : ℕ} (h1 : lo ≤ l)
    (h2 : l < lo + n) :
    T l = energyRowPack 496 150 64 f l ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f l = true := by
  have := h ⟨l - lo, by omega⟩
  simp only at this
  rwa [Nat.add_sub_cancel' h1] at this

private theorem of_parts {f : ℕ} {T : ℕ → ℕ}
    (h0 : ∀ j : Fin 30, T (0 + j) = energyRowPack 496 150 64 f (0 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (0 + j) = true)
    (h1 : ∀ j : Fin 30, T (30 + j) = energyRowPack 496 150 64 f (30 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (30 + j) = true)
    (h2 : ∀ j : Fin 30, T (60 + j) = energyRowPack 496 150 64 f (60 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (60 + j) = true)
    (h3 : ∀ j : Fin 30, T (90 + j) = energyRowPack 496 150 64 f (90 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (90 + j) = true)
    (h4 : ∀ j : Fin 30, T (120 + j) = energyRowPack 496 150 64 f (120 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f (120 + j) = true) {l : ℕ} (hl : l < 150) :
    T l = energyRowPack 496 150 64 f l ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f l = true := by
  by_cases c1 : l < 30
  · exact of_part h0 (Nat.zero_le l) (by omega)
  by_cases c2 : l < 60
  · exact of_part h1 (by omega) (by omega)
  by_cases c3 : l < 90
  · exact of_part h2 (by omega) (by omega)
  by_cases c4 : l < 120
  · exact of_part h3 (by omega) (by omega)
  · exact of_part h4 (by omega) (by omega)

/-- Every stored angular family `f < 8` and column `l < 150` is its exact 601-slot, width-496
packing at precision 64, with coefficient cap `2^72` and absolute-mass cap `301*2^64`. -/
theorem energyRowTable_check {f : ℕ} (hf : f < 8) {l : ℕ} (hl : l < 150) :
    energyRowTable f l = energyRowPack 496 150 64 f l ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) f l = true := by
  unfold energyRowTable
  rw [ite_eq_left hl]
  interval_cases f
  · exact of_parts energyRows0_check0 energyRows0_check1 energyRows0_check2
      energyRows0_check3 energyRows0_check4 hl
  · exact of_parts energyRows1_check0 energyRows1_check1 energyRows1_check2
      energyRows1_check3 energyRows1_check4 hl
  · exact of_parts energyRows2_check0 energyRows2_check1 energyRows2_check2
      energyRows2_check3 energyRows2_check4 hl
  · exact of_parts energyRows3_check0 energyRows3_check1 energyRows3_check2
      energyRows3_check3 energyRows3_check4 hl
  · exact of_parts energyRows4_check0 energyRows4_check1 energyRows4_check2
      energyRows4_check3 energyRows4_check4 hl
  · exact of_parts energyRows5_check0 energyRows5_check1 energyRows5_check2
      energyRows5_check3 energyRows5_check4 hl
  · exact of_parts energyRows6_check0 energyRows6_check1 energyRows6_check2
      energyRows6_check3 energyRows6_check4 hl
  · exact of_parts energyRows7_check0 energyRows7_check1 energyRows7_check2
      energyRows7_check3 energyRows7_check4 hl

/-- The stored binomial coefficients are the central binomial coefficients. -/
theorem _root_.NavierStokes.Nonuniqueness.Shifted.slot_centralBinomLiteral {n : ℕ}
    (hn : n < 303) : slot 640 n centralBinomLiteral = PDE.Analysis.centralBinomRec n :=
  centralBinomLiteral_check ⟨n, hn⟩

set_option exponentiation.threshold 512 in
private theorem kmax_lt : 2 * 2 ^ 72 < 2 ^ 496 := by norm_num

private theorem zeroRow_or {f l : ℕ} (h : ¬ (f < 8 ∧ l < 150)) :
    energyRowTable f l = energyZeroRow := by
  unfold energyRowTable
  by_cases hl : l < 150
  · rw [ite_eq_left hl]
    have : 8 ≤ f := by omega
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 8 := ⟨f - 8, by omega⟩
    rfl
  · rw [ite_eq_right hl]

/-- Every stored angular row fits 601 slots of width 496, including the biased zero fallback outside
the eight families or 150 columns. -/
theorem energyRowTable_lt (f l : ℕ) : energyRowTable f l < 2 ^ (496 * (4 * 150 + 1)) := by
  by_cases h : f < 8 ∧ l < 150
  · rw [(energyRowTable_check h.1 h.2).1, energyRowPack]
    exact biasedPack_lt _ _ _
  · rw [zeroRow_or h, energyZeroRow]
    exact biasedPack_lt _ _ _

/-- Every valid slot of any stored angular row has signed magnitude at most `2^72`; out-of-range
family and column selections decode as zero. -/
theorem natAbs_signedSlot_energyRowTable_le (f l : ℕ) {t : ℕ} (ht : t < 4 * 150 + 1) :
    (signedSlot 496 t (energyRowTable f l)).natAbs ≤ 2 ^ 72 := by
  by_cases h : f < 8 ∧ l < 150
  · obtain ⟨hrow, hb⟩ := energyRowTable_check h.1 h.2
    have hle := natAbs_rowInt_le @Shifted.slot_centralBinomLiteral (show 150 ≤ 151 by norm_num) h.2
      hb (t := t) ht
    rw [hrow, energyRowPack_eq @Shifted.slot_centralBinomLiteral (show 150 ≤ 151 by norm_num) _ _ _
        h.2,
      signedSlot_biasedPack ht (fitsSlot_of_natAbs_le hle kmax_lt)]
    exact hle
  · rw [zeroRow_or h, energyZeroRow, signedSlot_biasedPack ht
      (fitsSlot_of_natAbs_le (m := 0) le_rfl (by rw [mul_zero]; positivity))]
    simp

/-- The `ℓ¹` norms of the angular rows are at most `302`. -/
theorem famNorm_energyRows_le {f : ℕ} (hf : f < 8) (l : Fin 150) :
    famNorm 150 (4 * 150 + 1) f l ≤ 302 := by
  refine (famNorm_le @Shifted.slot_centralBinomLiteral (show 150 ≤ 151 by norm_num) l
    (energyRowTable_check hf l.isLt).2).trans ?_
  rw [div_le_iff₀ (by positivity)]
  norm_num

/-- **The stored rows.** An energy kernel with the stored angular rows satisfies the row and
shape hypotheses at `qK = 64`. -/
theorem rowsSpec_energyRowTable {K : EnergyKernel} (hL : K.L = 150) (hW : K.W = 496)
    (hrows : K.rows = energyRowTable) : K.RowsSpec (L := 150) 64 ∧ K.Shape 150 :=
  rowsSpec_of_rowChecks @Shifted.slot_centralBinomLiteral hL (by norm_num) 64 (Kmax := 2 ^ 72)
    (Fmax := 301 * 2 ^ 64)
    (by rw [hW]; exact kmax_lt)
    fun f hf l hl ↦ by rw [hrows, hW]; exact energyRowTable_check hf hl

end NavierStokes.Nonuniqueness.Determinant
