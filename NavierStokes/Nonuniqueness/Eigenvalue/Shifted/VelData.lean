/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelKernel
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageMagnitudes

/-!
# The velocity data of a family of stored fields

When the rows `T` hold the data of a table family `𝒟` (`IsDataTable 𝒟 T`), the kernel
`velKernelOf T S` with the sums `S` of the rows of the three sources holds the velocity data of the
stored fields `𝒟.fieldN` (**`isVelData_velKernelOf`**), given the budgets of the series of its
absolute columns (`Determinant.velBudgetOk`, checked on ranges of fields with
`velBudgetOk_of_parts`): its data rows are the rows `T`
(`dataRow_velKernelOf`), of `25 · 150` slots within `2^44` encoding the coefficients of the fields
at `2^37`. Likewise the residual kernel of the data rows of a family holds the velocity data of
its fields (**`isVelData_kernel`**), the absolute columns of its sources being the weighted
columns `resStageS` of its first stage (`velColSum_kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

variable {𝒟 : TableFamily} {T : ℕ → ℕ → ℕ} {S : ℕ → ℕ}

/-- The data rows of `velKernelOf T S` are the rows `T`. -/
theorem dataRow_velKernelOf {src m : ℕ} (hm : m < residualKernel.nrows src) :
    (velKernelOf T S).dataRow src m = T src m := by
  unfold ResidualKernel.dataRow
  change ((List.range (residualKernel.nrows src)).reverse.map (T src)).getD
    (residualKernel.nrows src - 1 - m) 0 = T src m
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_reverse (by rw [List.length_range]; omega), List.length_range,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  congr 1
  omega

/-- The budgets of the series from checks on five ranges of five fields. -/
theorem velBudgetOk_of_parts {S' : ℕ → ℕ → ℕ} {k : ℕ}
    (h : ∀ q < 5, ∀ j : Fin 5, velFieldOk S' k (5 * q + j) = true) : velBudgetOk S' k = true :=
  velBudgetOk_of_forall fun a ha ↦ by
    have := h (a / 5) (by omega) ⟨a % 5, Nat.mod_lt _ (by norm_num)⟩
    rwa [Nat.div_add_mod] at this

/-- **The velocity data of a table family.** -/
theorem isVelData_velKernelOf (hT : IsDataTable 𝒟 T)
    (hS : ∀ src < 3, S src = listRowSum (velRows T src))
    (hb : ∀ k < 3, velBudgetOk (velColSum (velKernelOf T S) k) k = true) :
    IsVelData (velKernelOf T S) 𝒟.fieldN where
  hM := rfl
  hw := rfl
  hF := rfl
  hL := rfl
  dataSpec {src} hs := by
    have hn : ∀ m < (velKernelOf T S).nrows src, (velKernelOf T S).dataRow src m = T src m :=
      fun m hm ↦ dataRow_velKernelOf hm
    refine ⟨by simp [velKernelOf, velRows, ResidualKernel.nrows, residualKernel], hS src hs,
      fun m hm ↦ ?_, fun m hm k hk ↦ ?_⟩
    · rw [hn m hm, show (velKernelOf T S).w₁ * ((velKernelOf T S).F * (velKernelOf T S).L) =
        128 * (25 * 150) from rfl]
      exact hT.lt src m
    · rw [hn m hm, show (velKernelOf T S).w₁ = 128 from rfl]
      exact hT.natAbs_signedSlot_le src m (k := k) hk
  slot_eq {a src m} ha hs l hm := by
    have hk : 150 * a + l < 25 * 150 := by have := l.isLt; omega
    have hm' : m < srcRows 300 src := by rw [← nrows_eq_srcRows hs]; exact hm
    rw [dataRow_velKernelOf hm, (hT.signedSlot_eq hs hm' hk).1,
      show (150 * a + l) / 150 = a by omega, show (150 * a + l) % 150 = l by omega]
    exact dataInt_eq 𝒟 ha hs l m
  scale_eq a := 𝒟.field_scale _
  budget {k} hk := hb k hk

/-- **The velocity data of the data rows of a family.** -/
theorem isVelData_kernel (ℛ : ResidualData 𝒟)
    (hb : ∀ k < 3, velBudgetOk (velColSum ℛ.kernel k) k = true) : IsVelData ℛ.kernel 𝒟.fieldN where
  hM := rfl
  hw := rfl
  hF := rfl
  hL := rfl
  dataSpec hs := ℛ.dataSpec (by omega)
  slot_eq {a src m} ha hs l hm := by
    have hm' : m < srcRows 300 src := by rw [← nrows_eq_srcRows hs]; exact hm
    rw [ℛ.dataRow_field hs hm', signedSlot_dataFast 𝒟 hs ha l.isLt m]
    exact dataInt_eq 𝒟 ha hs l m
  scale_eq a := 𝒟.field_scale _
  budget {k} hk := hb k hk

/-- The absolute columns of the field sources of the kernel are the weighted columns of order
`0` of the first stage. -/
theorem velColSum_kernel (ℛ : ResidualStages 𝒟) {k a l : ℕ} (hk : k < 3) (ha : a < 25)
    (hl : l < 150) : velColSum ℛ.kernel k a l = resStageS ℛ k 0 a l := by
  have h := ℛ.stageLit_check (src := k) (by omega) ha
  unfold resStageCheck at h
  have h1 := Nat.eq_of_beq_eq_true (natAll_spec h (j := 3 * l) (by omega))
  rw [show 3 * l / 3 = l by omega, show 3 * l % 3 = 0 by omega, slot_slot_mul (by omega)] at h1
  rw [resStageS, Nat.add_zero, h1]
  rfl

end NavierStokes.Nonuniqueness.Shifted
