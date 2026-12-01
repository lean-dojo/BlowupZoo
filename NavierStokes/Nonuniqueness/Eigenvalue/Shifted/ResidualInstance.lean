/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData

/-!
# The residual data of a family of stored odd fields

A `ResidualData 𝒟` holds the data rows of the residual kernel for the family `𝒟`: the fast data rows
of its radial, stencil and swirl sources (`dataFast 𝒟`), its fast pressure rows (`pressFast 𝒟`) and
the three components of a subtracted table, every source of the stored length and sum with entries
at most `2^44`; `ℛ.kernel` is the residual kernel of the route with these rows (`residualKernelOf`).
The lemmas `dataSpec_of_isDataTable`, `dataSpec_of_pressure` and `dataSpec_of_guard`
(`Shifted.ResidualKernel`) build the data specification of a source from list checks. The numbers of
rows, the widths and the mode values of the kernel are those of the route (`residualKernelOf_nrows`,
`residualKernelOf_w₁`, `residualKernelOf_L`, `residualKernelOf_mode`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics
open Determinant

set_option linter.missingDocs true

/-- The pressure precision of every table of a family is at most `37`. -/
theorem TableFamily.pressurePrecision_le (𝒟 : TableFamily) (j : Fin 25) :
    (𝒟.tables j).pressurePrecision ≤ 37 :=
  (𝒟.pressurePrecision_mem j).2

/-- The data rows of the residual kernel for the family `𝒟`: the fast data rows of the radial,
stencil and swirl sources, the fast pressure rows, and three further sources (the components of a
subtracted table), every source of the stored length and sum with entries at most `2^44`. -/
structure ResidualData (𝒟 : TableFamily) where
  /-- The data rows of the seven sources, each from its last row. -/
  data : ℕ → List ℕ
  /-- The stored sums of the data rows. -/
  dataSum : ℕ → ℕ
  /-- Every source has the stored length and sum, and rows of `25 · 150` slots of `128` bits with
  entries at most `2^44`. -/
  dataSpec : ∀ {src}, src < 7 → (residualKernelOf data dataSum).DataSpec src
  /-- The rows of the radial, stencil and swirl sources are the fast data rows of the family. -/
  dataRow_field : ∀ {src}, src < 3 → ∀ {m}, m < srcRows 300 src →
    (residualKernelOf data dataSum).dataRow src m = dataFast 𝒟 src m
  /-- The rows of the pressure source are the fast pressure rows of the family. -/
  dataRow_pressure : ∀ {m}, m < 300 →
    (residualKernelOf data dataSum).dataRow 3 m = pressFast 𝒟 m

/-! ### The kernel of a family outside its data

The parts of `residualKernelOf data dataSum` that the generic proofs meet are those of
`Determinant.residualKernel`. -/

section Route

variable (data : ℕ → List ℕ) (dataSum : ℕ → ℕ)

/-- `L` of the kernel of a family is that of the route. -/
@[simp] theorem residualKernelOf_L :
    (residualKernelOf data dataSum).L = residualKernel.L := rfl

/-- `w₁` of the kernel of a family is that of the route. -/
@[simp] theorem residualKernelOf_w₁ :
    (residualKernelOf data dataSum).w₁ = residualKernel.w₁ := rfl

/-- `nrows` of the kernel of a family is that of the route. -/
@[simp] theorem residualKernelOf_nrows :
    (residualKernelOf data dataSum).nrows = residualKernel.nrows := rfl

/-- The mode values of the kernel of a family are those of the route. -/
theorem residualKernelOf_mode {tr m : ℕ} (htr : tr < 7) (hm : m ≤ 301) (j : ℕ) :
    (residualKernelOf data dataSum).mode tr j m = residualKernel.mode tr j m := by
  have hα : (residualKernelOf data dataSum).α = 2 ^ 82 := rfl
  have hα' : residualKernel.α = 2 ^ 82 := rfl
  have h1 : (2 * m + 1) * 2 ^ 63 ≤ 2 ^ 82 := by
    calc (2 * m + 1) * 2 ^ 63 ≤ 603 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ 82 := by norm_num
  have h2 : (2 * m + 1) ^ 2 * 2 ^ 63 ≤ 2 ^ 82 * 2 ^ 12 := by
    calc (2 * m + 1) ^ 2 * 2 ^ 63 ≤ 603 ^ 2 * 2 ^ 63 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ 2 ^ 82 * 2 ^ 12 := by norm_num
  have h4 : (2 * m + 2) * 2 ^ 63 ≤ 2 ^ 82 := by
    calc (2 * m + 2) * 2 ^ 63 ≤ 604 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ 82 := by norm_num
  interval_cases tr
  · rw [ResidualKernel.mode_zero (by rw [hα]; norm_num),
      ResidualKernel.mode_zero (by rw [hα']; norm_num)]
    rfl
  · rw [ResidualKernel.mode_one (by rw [hα]; exact h1),
      ResidualKernel.mode_one (by rw [hα']; exact h1)]
    rfl
  · rw [ResidualKernel.mode_two (by rw [hα]; exact h2),
      ResidualKernel.mode_two (by rw [hα']; exact h2)]
    rfl
  · rw [ResidualKernel.mode_three (by rw [hα]; norm_num),
      ResidualKernel.mode_three (by rw [hα']; norm_num)]
    rfl
  · rw [ResidualKernel.mode_four (by rw [hα]; exact h4),
      ResidualKernel.mode_four (by rw [hα']; exact h4)]
    rfl
  · clear h1 h2 h4
    induction m with
    | zero =>
      rw [ResidualKernel.mode_five_zero (by rw [hα]; norm_num),
        ResidualKernel.mode_five_zero (by rw [hα']; norm_num)]
      rfl
    | succ m ih =>
      have hb : ∀ K : ResidualKernel, K.α = 2 ^ 82 → K.mode 5 j m + 2 ^ 64 ≤ K.α := fun K hK ↦ by
        have := ResidualKernel.natAbs_mode_le hK (tr := 5) (by norm_num) (by omega : m ≤ 301) j
        have h' : K.mode 5 j m ≤ 2 ^ 73 := Int.le_natAbs.trans (by exact_mod_cast this)
        rw [hK]; push_cast; linarith
      rw [ResidualKernel.mode_five_succ (hb _ hα), ResidualKernel.mode_five_succ (hb _ hα'),
        ih (by omega)]
      rfl
  · rw [ResidualKernel.mode_six (by rw [hα]; norm_num),
      ResidualKernel.mode_six (by rw [hα']; norm_num)]
    rfl

end Route

namespace ResidualData

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-- The residual kernel with the data rows of `ℛ`. -/
abbrev kernel : ResidualKernel := residualKernelOf ℛ.data ℛ.dataSum

/-- The parameters of the kernel are those of the route. -/
theorem paramSpec : ℛ.kernel.ParamSpec := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ResidualData

/-! ### Building the data specification from checks -/

section Construction

variable {𝒟 : TableFamily} {data : ℕ → List ℕ} {dataSum : ℕ → ℕ}

/-- A field source whose reversed list agrees with the data rows `T` of the family: the data
specification, and its rows are the fast data rows. -/
theorem dataSpec_of_isDataTable {T : ℕ → ℕ → ℕ} (hT : IsDataTable 𝒟 T) {src : ℕ} (hs : src < 3)
    (hlen : (data src).length = residualKernel.nrows src)
    (hsum : dataSum src = listRowSum (data src))
    (hc : listCheckFrom (T src) (fun _ ↦ true) 0 (data src).reverse = true) :
    (residualKernelOf data dataSum).DataSpec src ∧ ∀ {m}, m < srcRows 300 src →
      (residualKernelOf data dataSum).dataRow src m = dataFast 𝒟 src m := by
  have hn : residualKernel.nrows src = srcRows 300 src := by interval_cases src <;> rfl
  have hrow : ∀ {m}, m < srcRows 300 src →
      (residualKernelOf data dataSum).dataRow src m = dataFast 𝒟 src m := fun {m} hm ↦ by
    rw [residualKernelOf_dataRow hlen (hn ▸ hm)]
    have := (listCheckFrom_spec hc (k := m) (by rw [List.length_reverse, hlen, hn]; exact hm)).1
    rw [Nat.zero_add] at this
    rw [this, hT.eq hs hm]
  refine ⟨⟨hlen, hsum, fun m hm ↦ ?_, fun m hm k hk ↦ ?_⟩, hrow⟩
  · rw [hrow (hn ▸ hm), residualKernelOf_width]; exact dataFast_lt 𝒟 hs m
  · rw [hrow (hn ▸ hm)]
    exact natAbs_signedSlot_le_of_dataGuard 𝒟 hs (hT.guard hs (hn ▸ hm)) hk

/-- The pressure source whose reversed list holds the fast pressure rows: the data
specification. -/
theorem dataSpec_of_pressure (hlen : (data 3).length = 300)
    (hsum : dataSum 3 = listRowSum (data 3))
    (hrow : ∀ m < 300, (data 3).reverse.getD m 0 = pressFast 𝒟 m) :
    (residualKernelOf data dataSum).DataSpec 3 ∧ ∀ {m}, m < 300 →
      (residualKernelOf data dataSum).dataRow 3 m = pressFast 𝒟 m := by
  have hrow' : ∀ {m}, m < 300 →
      (residualKernelOf data dataSum).dataRow 3 m = pressFast 𝒟 m := fun {m} hm ↦ by
    rw [residualKernelOf_dataRow hlen hm, hrow m hm]
  refine ⟨⟨hlen, hsum, fun m hm ↦ ?_, fun m hm k hk ↦ ?_⟩, hrow'⟩
  · rw [hrow' hm, residualKernelOf_width]; exact pressFast_lt 𝒟 m
  · rw [hrow' hm]
    have hk' : k < 25 * 150 := hk
    have h := signedSlot_pressFast 𝒟 (a := k / 150) (l := k % 150) (by omega)
      (Nat.mod_lt _ (by norm_num)) m
    rw [Nat.div_add_mod k 150] at h
    change (signedSlot 128 k (pressFast 𝒟 m)).natAbs ≤ 2 ^ 44
    rw [h]
    have hb := abs_pressureAt_le 𝒟 (k / 150) (k % 150) m
    rw [Int.abs_eq_natAbs] at hb
    have : (pressureAt 𝒟 (k / 150) (k % 150) m).natAbs ≤ 2 ^ 43 := by exact_mod_cast hb
    omega

end Construction

end NavierStokes.Nonuniqueness.Shifted
