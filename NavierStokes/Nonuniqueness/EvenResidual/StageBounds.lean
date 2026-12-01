/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ModeBounds
public import NavierStokes.Nonuniqueness.EvenResidual.DataValues

/-!
# The first-stage values of the even kernel against their real values

The data rows of the source `src` hold the entries `evSrcInt src a l m` on the grid `2^-37`
(`signedSlot_evDataRow`): the data entries of the stored fields (sources `0` to `3`) and minus
`2^7` times the coefficients of the table (sources `4` to `6`). The first-stage value of the
vector `v` of the field `a` at the column `l` is then within `evStageErr a v l` of `2^62` times the
real value `evStageReal a v l β_j = ∑_m d_m κ_m(β_j)` (`abs_evStageVal_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
  NavierStokes.Nonuniqueness.FiniteRank

/-- The data entry of the source `src < 7`, field `a`, angular index `l`, radial index `m`, on the
grid `2^-37`. -/
def evSrcInt (src a l m : ℕ) : ℤ :=
  if src < 4 then evDataInt a src l m
  else -(2 ^ 7 * signedSlot 25 (150 * a + l) (intermediateTableRow (Fin.ofNat 3 (src - 4)) m))

/-- Every even-kernel source has at most 301 radial entries: the overwritten polar and table sources
include the extra endpoint mode. -/
theorem evNrows_le_301 (src : ℕ) : evNrows evenKernel src ≤ 301 := by
  unfold evNrows; cases Nat.beq src 1 || Nat.ble 4 src <;> simp [evenKernel]

/-- **The data rows.** -/
theorem signedSlot_evDataRow {src : ℕ} (hs : src < 7) {a l : ℕ} (ha : a < 19) (hl : l < 150)
    {m : ℕ} (hm : m < evNrows evenKernel src) :
    signedSlot 128 (150 * a + l) (evDataRow evenKernel src m) = evSrcInt src a l m := by
  have hm' : m < 301 := lt_of_lt_of_le hm (evNrows_le_301 src)
  rw [evenKernel_dataRow hs hm]
  unfold evDataFn evSrcInt
  by_cases h4 : src < 4
  · rw [ite_eq_left h4, ite_eq_left h4]
    exact signedSlot_evenDataFast ha hl
  · rw [ite_eq_right h4, ite_eq_right h4]
    exact signedSlot_evenPDataFast (src - 4) hm' (by omega)

/-- On all seven sources, 19 stored fields and 150 angular columns, each valid radial source integer
has magnitude at most `2^44`, as guaranteed by the packed data specification. -/
theorem abs_evSrcInt_le {src : ℕ} (hs : src < 7) {a l m : ℕ} (ha : a < 19) (hl : l < 150)
    (hm : m < evNrows evenKernel src) : |evSrcInt src a l m| ≤ 2 ^ 44 := by
  rw [← signedSlot_evDataRow hs ha hl hm, Int.abs_eq_natAbs]
  have := (evenKernel_dataSpec hs).bound m hm (150 * a + l) (by
    change 150 * a + l < 19 * 150; omega)
  exact_mod_cast this

/-! ### The first-stage values -/

/-- The real first-stage value of the vector `v` of the field `a` at the column `l` at `β`. -/
def evStageReal (a v l : ℕ) (β : ℝ) : ℝ :=
  ∑ m ∈ range (evNrows evenKernel (evVSrc v)),
    (evSrcInt (evVSrc v) a l m : ℝ) * evTransform (evVTr v) m β

/-- The error bound of the first-stage value. -/
def evStageErr (a v l : ℕ) : ℝ :=
  ∑ m ∈ range (evNrows evenKernel (evVSrc v)),
    |(evSrcInt (evVSrc v) a l m : ℝ)| * evModeErr (evVTr v) m

/-- The first-stage error budget is nonnegative, since it sums absolute source coefficients against
nonnegative transform-error weights. -/
theorem evStageErr_nonneg (a v l : ℕ) : 0 ≤ evStageErr a v l := by
  unfold evStageErr
  refine sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) ?_
  unfold evModeErr
  split <;> positivity

/-- **The first-stage values** at the node `j` are within `evStageErr` of `2^62` times the real
values. -/
theorem abs_evStageVal_sub_le (j : ℕ) {a v l : ℕ} (ha : a < 19) (hv : v < 17) (hl : l < 150) :
    |(evStageVal evenKernel (fun v ↦ evStage1 evenKernel v j) a v l : ℝ) -
        2 ^ 62 * evStageReal a v l (evBeta j)| ≤ evStageErr a v l := by
  have hs := evVSrc_lt hv
  rw [evStageVal_evStage1 evenKernel_paramSpec hv (evenKernel_dataSpec hs) j ha hl]
  have hsum : ∑ m ∈ range (evNrows evenKernel (evVSrc v)), evMode evenKernel (evVTr v) j m *
      signedSlot evenKernel.w₁ (evenKernel.L * a + l) (evDataRow evenKernel (evVSrc v) m) =
      ∑ m ∈ range (evNrows evenKernel (evVSrc v)), evMode evenKernel (evVTr v) j m *
        evSrcInt (evVSrc v) a l m :=
    sum_congr rfl fun m hm ↦ by
      rw [show evenKernel.w₁ = 128 from rfl, show evenKernel.L = 150 from rfl,
        signedSlot_evDataRow hs ha hl (mem_range.mp hm)]
  rw [hsum]
  unfold evStageReal evStageErr
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  have hm' := mem_range.mp hm
  have h := abs_evMode_sub_le (m := m) (evVTr_lt v)
    (by have := evNrows_le_301 (evVSrc v); omega) j
  rw [show (evMode evenKernel (evVTr v) j m : ℝ) * (evSrcInt (evVSrc v) a l m : ℝ) -
      2 ^ 62 * ((evSrcInt (evVSrc v) a l m : ℝ) * evTransform (evVTr v) m (evBeta j)) =
      (evSrcInt (evVSrc v) a l m : ℝ) * ((evMode evenKernel (evVTr v) j m : ℝ) -
        2 ^ 62 * evTransform (evVTr v) m (evBeta j)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end NavierStokes.Nonuniqueness.EvenResidual
