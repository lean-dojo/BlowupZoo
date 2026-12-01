/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualMagnitudeSums
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageBounds

/-!
# Weighted absolute sums of the data rows of the residual kernel of a family

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualMagnitudeSums`: the weighted absolute columns of the
data rows of one field (`resStageField R`, packed for the 25 fields by `resStagePack R`), the check
`resStageCheck R` of a stored literal against them slot by slot, and the real sums of the stage
coefficients that a passing check gives (`sum_abs_resSrcCoeff_of_check`). `ResidualStages 𝒟` adds to
the pairings of a family the stored weighted columns of its seven sources with their checks. The
weights, the column sums and the profile and family sums are those of the route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-! ### The field first stage -/

/-- The weighted absolute columns of the field `a` and the source `src`: slot `3 l + j` holds
`∑_m |slot 150 a + l of dataRow src m| · resStageWt j m`, from the blocks of the field `a` of
the stored rows. -/
def resStageField (src a : ℕ) : ℕ :=
  let cs := (ℛ.kernel.data src).map (slot (128 * 150) a)
  packSlots 128 450 fun t ↦ resColSum 128 (t / 3) (t % 3) (residualKernel.nrows src) cs

/-- The weighted absolute columns of the source `src`, the field `a` in the block `a` of
`128 · 450` bits. -/
def resStagePack (src : ℕ) : ℕ := packSlots (128 * 450) 25 (resStageField ℛ src)

/-- The check of a stored literal of the source `src` at the field `a`, slot by slot. -/
def resStageCheck (lit src a : ℕ) : Bool :=
  let cs := (ℛ.kernel.data src).map (slot (128 * 150) a)
  let blk := slot (128 * 450) a lit
  natAll 450 fun t ↦
    Nat.beq (slot 128 t blk) (resColSum 128 (t / 3) (t % 3) (residualKernel.nrows src) cs)

/-- A passing check gives every slot of the stored literal as its weighted absolute column. -/
theorem resStageCheck_spec {lit src a : ℕ} (h : resStageCheck ℛ lit src a = true) (hs : src < 7)
    {l j : ℕ} (hl : l < 150) (hj : j < 3) :
    slot 128 (450 * a + (3 * l + j)) lit = ∑ m ∈ range (residualKernel.nrows src),
      slotAbs 128 (150 * a + l) (ℛ.kernel.dataRow src m) * resStageWt j m := by
  unfold resStageCheck at h
  have h1 := Nat.eq_of_beq_eq_true (natAll_spec h (j := 3 * l + j) (by omega))
  rw [show (3 * l + j) / 3 = l by omega, show (3 * l + j) % 3 = j by omega,
    slot_slot_mul (by omega)] at h1
  have hlen : ((ℛ.kernel.data src).map (slot (128 * 150) a)).length =
      residualKernel.nrows src := by
    rw [List.length_map]; exact (ℛ.dataSpec hs).length
  rw [h1, resColSum_eq hlen]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← slot_eq_zero_of_lt (w := 128 * 150) (x := 0) (Nat.two_pow_pos _) a.zero_le,
    List.getD_map, slotAbs_slot_mul hl]
  rfl

/-- **The field sums.** A passing check of the source `src` at the field `a` gives the weighted
sums of the absolute coefficients `resSrcCoeff a src l m` at the scale `2^37`. -/
theorem sum_abs_resSrcCoeff_of_check {lit src a : ℕ} (h : resStageCheck ℛ lit src a = true)
    (ha : a < 25) (hs : src < 7) {l j : ℕ} (hl : l < 150) (hj : j < 3) :
    ∑ m ∈ range (residualKernel.nrows src), |resSrcCoeff ℛ a src l m| * (resStageWt j m : ℝ) =
      (slot 128 (450 * a + (3 * l + j)) lit : ℝ) / 2 ^ 37 := by
  rw [resStageCheck_spec ℛ h hs hl hj]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [cast_slotAbs_real, signedSlot_dataRow ℛ ha hs hl (mem_range.mp hm), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)]
  field_simp

/-- The data rows of a family with the stored weighted absolute columns of its seven sources,
checked slot by slot. -/
structure ResidualStages (𝒟 : TableFamily) extends ResidualData 𝒟 where
  /-- The stored weighted absolute columns of the source `src`, field `a` in the block `a`. -/
  stageLit : ℕ → ℕ
  /-- The check of the stored columns of every source and field. -/
  stageLit_check : ∀ {src a}, src < 7 → a < 25 →
    resStageCheck toResidualData (stageLit src) src a = true

end NavierStokes.Nonuniqueness.Shifted
