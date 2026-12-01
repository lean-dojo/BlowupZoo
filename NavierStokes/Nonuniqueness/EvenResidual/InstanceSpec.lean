/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.KernelSpec
public import NavierStokes.Nonuniqueness.EvenResidual.PairsSpec
public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows1
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows3
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows4
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows5
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Rows6
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.FamilyRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec
import Mathlib.Data.List.GetD

/-!
# The stored even kernel meets the hypotheses of its semantics

The parameters of `evenKernel` (`evenKernel_paramSpec`) and of `evenRows` (`evenRows_rParamSpec`,
`evenRows_gParamSpec`, `evenRows_xParamSpec`, `evenRows_fParamSpec`, `evenRows_pParamSpec`); the
data rows of the seven sources are the rows `evenDataFast` and `evenPDataFast` (`evDataFn`) with
entries at most `2^44` (`evenKernel_dataRow`, `evenKernel_dataSpec`, from the checks of
`Certificates/Rows<s>`); the twelve field families are rows of `famLen f + 1` slots with entries at
most `2^70` (`evenKernel_famSpec`, from `Certificates/FamilyRows` and the profile families of the
residual kernel); a scalar row passing its guard is within `2^80` of its offset
(`abs_slot_sub_of_evScalarGuard`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-- The stored even kernel has 19 fields, 300 radial modes and 150 angular columns, with 128-bit
data, 192-bit scalar and 160-bit family slots and the offsets required by its exact arithmetic
semantics. -/
theorem evenKernel_paramSpec : EvParamSpec evenKernel :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The even rows spread 160-bit kernel coefficients to 168-bit product slots, using capacity `2^9`
for each spread. -/
theorem evenRows_rParamSpec : evenRows.RParamSpec := ⟨rfl, rfl, rfl⟩

/-- Profile combinations in the even rows round by `2^45`, with initial offset `2^118` and final
coefficient bias `2^63`. -/
theorem evenRows_gParamSpec : evenRows.GParamSpec := ⟨rfl, rfl, rfl⟩

/-- Even residual rows round by `2^68` to bias `2^54`, using offset `2^76` and a 56-bit coefficient
guard. -/
theorem evenRows_xParamSpec : evenRows.XParamSpec := ⟨rfl, rfl, rfl, rfl⟩

/-- Even field rows round by `2^60` to bias `2^66`, then enter products without an additional shift,
with product bias `2^127` in 144-bit residual slots. -/
theorem evenRows_fParamSpec : EvFParamSpec evenRows := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Even pressure rows round by `2^68` to bias `2^55`; all pairings use 192-bit slots, moment scale
`2^56` and applied-row bias `2^114`. -/
theorem evenRows_pParamSpec : EvPParamSpec evenRows := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Field data -/

private theorem width_eq : evenKernel.w₁ * (evenKernel.F * evenKernel.L) = 128 * 2850 := rfl

private theorem rows_of_checks {rows : List ℕ} {f : ℕ → ℕ} {n : ℕ} (hlen : rows.length = n)
    (hn : n ≤ 301)
    (h0 : listCheckFrom f evDataGuard 0 ((rows.reverse.drop 0).take 100) = true)
    (h1 : listCheckFrom f evDataGuard 100
      ((rows.reverse.drop 100).take 100) = true)
    (h2 : listCheckFrom f evDataGuard 200
      ((rows.reverse.drop 200).take 100) = true)
    (h3 : n = 301 → listCheckFrom f evDataGuard 300
      ((rows.reverse.drop 300).take 1) = true) {m : ℕ} (hm : m < n) :
    rows.reverse.getD m 0 = f m ∧ evDataGuard (rows.reverse.getD m 0) = true := by
  have hl : m < rows.reverse.length := by rw [List.length_reverse, hlen]; exact hm
  by_cases c1 : m < 100
  · exact getD_of_listCheckFrom_take h0 (Nat.zero_le m) (by omega) hl
  by_cases c2 : m < 200
  · exact getD_of_listCheckFrom_take h1 (by omega) (by omega) hl
  by_cases c3 : m < 300
  · exact getD_of_listCheckFrom_take h2 (by omega) (by omega) hl
  · exact getD_of_listCheckFrom_take (h3 (by omega)) (by omega) (by omega) hl

private theorem rows300 {rows : List ℕ} {f : ℕ → ℕ} (hlen : rows.length = 300)
    (h0 : listCheckFrom f evDataGuard 0 ((rows.reverse.drop 0).take 100) = true)
    (h1 : listCheckFrom f evDataGuard 100
      ((rows.reverse.drop 100).take 100) = true)
    (h2 : listCheckFrom f evDataGuard 200
      ((rows.reverse.drop 200).take 100) = true) {m : ℕ} (hm : m < 300) :
    rows.reverse.getD m 0 = f m ∧ evDataGuard (rows.reverse.getD m 0) = true :=
  rows_of_checks hlen (by norm_num) h0 h1 h2 (fun h ↦ absurd h (by norm_num)) hm

private theorem rows301 {rows : List ℕ} {f : ℕ → ℕ} (hlen : rows.length = 301)
    (h0 : listCheckFrom f evDataGuard 0 ((rows.reverse.drop 0).take 100) = true)
    (h1 : listCheckFrom f evDataGuard 100
      ((rows.reverse.drop 100).take 100) = true)
    (h2 : listCheckFrom f evDataGuard 200
      ((rows.reverse.drop 200).take 100) = true)
    (h3 : listCheckFrom f evDataGuard 300
      ((rows.reverse.drop 300).take 1) = true) {m : ℕ} (hm : m < 301) :
    rows.reverse.getD m 0 = f m ∧ evDataGuard (rows.reverse.getD m 0) = true :=
  rows_of_checks hlen le_rfl h0 h1 h2 (fun _ ↦ h3) hm

/-- The rows of the source `src`: `evenDataFast src` for the field sources, `evenPDataFast` for
the components of the table. -/
def evDataFn (src : ℕ) : ℕ → ℕ := if src < 4 then evenDataFast src else evenPDataFast (src - 4)

/-- The stored rows of every source, from the last, are the rows `evDataFn src m` and pass the
guard. -/
theorem evenKernel_dataRows {src : ℕ} (hs : src < 7) :
    (evenKernel.data src).length = evNrows evenKernel src ∧
      ∀ m < evNrows evenKernel src, (evenKernel.data src).reverse.getD m 0 = evDataFn src m ∧
        evDataGuard ((evenKernel.data src).reverse.getD m 0) = true := by
  interval_cases src
  · rw [show evenKernel.data 0 = evData0 from rfl, show evDataFn 0 = evenDataFast 0 from rfl]
    exact ⟨evData0_length, fun m hm ↦ rows300 evData0_length evData0_check0 evData0_check1
      evData0_check2 hm⟩
  · rw [show evenKernel.data 1 = evData1 from rfl, show evDataFn 1 = evenDataFast 1 from rfl]
    exact ⟨evData1_length, fun m hm ↦ rows301 evData1_length evData1_check0 evData1_check1
      evData1_check2 evData1_check3 hm⟩
  · rw [show evenKernel.data 2 = evData2 from rfl, show evDataFn 2 = evenDataFast 2 from rfl]
    exact ⟨evData2_length, fun m hm ↦ rows300 evData2_length evData2_check0 evData2_check1
      evData2_check2 hm⟩
  · rw [show evenKernel.data 3 = evData3 from rfl, show evDataFn 3 = evenDataFast 3 from rfl]
    exact ⟨evData3_length, fun m hm ↦ rows300 evData3_length evData3_check0 evData3_check1
      evData3_check2 hm⟩
  · rw [show evenKernel.data 4 = evData4 from rfl, show evDataFn 4 = evenPDataFast 0 from rfl]
    exact ⟨evData4_length, fun m hm ↦ rows301 evData4_length evData4_check0 evData4_check1
      evData4_check2 evData4_check3 hm⟩
  · rw [show evenKernel.data 5 = evData5 from rfl, show evDataFn 5 = evenPDataFast 1 from rfl]
    exact ⟨evData5_length, fun m hm ↦ rows301 evData5_length evData5_check0 evData5_check1
      evData5_check2 evData5_check3 hm⟩
  · rw [show evenKernel.data 6 = evData6 from rfl, show evDataFn 6 = evenPDataFast 2 from rfl]
    exact ⟨evData6_length, fun m hm ↦ rows301 evData6_length evData6_check0 evData6_check1
      evData6_check2 evData6_check3 hm⟩

/-- For each of the seven sources, the stored data sum equals the sum of its packed rows, as
certified by the source-specific literal check. -/
theorem evenKernel_dataSum {src : ℕ} (hs : src < 7) :
    evenKernel.dataSum src = listRowSum (evenKernel.data src) := by
  interval_cases src
  · exact evDataSum0_check
  · exact evDataSum1_check
  · exact evDataSum2_check
  · exact evDataSum3_check
  · exact evDataSum4_check
  · exact evDataSum5_check
  · exact evDataSum6_check

/-- The data row `m` of the source `src` is `evDataFn src m`. -/
theorem evenKernel_dataRow {src : ℕ} (hs : src < 7) {m : ℕ} (hm : m < evNrows evenKernel src) :
    evDataRow evenKernel src m = evDataFn src m := by
  obtain ⟨hlen, hrows⟩ := evenKernel_dataRows hs
  unfold evDataRow
  rw [← hlen] at hm ⊢
  rw [← List.getD_reverse _ hm, (hrows m (hlen ▸ hm)).1]

/-- **The field data.** -/
theorem evenKernel_dataSpec {src : ℕ} (hs : src < 7) : EvDataSpec evenKernel src := by
  obtain ⟨hlen, hrows⟩ := evenKernel_dataRows hs
  have hg : ∀ m < evNrows evenKernel src,
      signedGuardCheck 128 45 2850 (evDataRow evenKernel src m) = true := fun m hm ↦ by
    unfold evDataRow
    rw [← hlen] at hm ⊢
    rw [← List.getD_reverse _ hm]
    exact (hrows m (hlen ▸ hm)).2
  refine ⟨hlen, evenKernel_dataSum hs, fun m hm ↦ ?_, fun m hm k hk ↦ ?_⟩
  · rw [width_eq]; exact lt_of_signedGuardCheck (hg m hm)
  · have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (hg m hm) hk
    rwa [show slotBias 45 = 2 ^ 44 from slotBias_succ 44] at h

/-! ### Field families -/

private theorem famSpec_of {f : ℕ} (hlen : (evenKernel.fam f).length = 150)
    (hsum : evenKernel.famSum f = listRowSum (evenKernel.fam f))
    (hrow : ∀ l < 150, signedGuardCheck 160 71 (evenKernel.famLen f + 1)
      ((evenKernel.fam f).getD l 0) = true) :
    evenKernel.FamSpec f := by
  refine ⟨hlen, hsum, fun l hl ↦ lt_of_signedGuardCheck (hrow l hl), fun l hl t ht ↦ ?_⟩
  have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (hrow l hl) ht
  rwa [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at h

/-- **The field families.** -/
theorem evenKernel_famSpec {f : ℕ} (hf : f < 12) : evenKernel.FamSpec f := by
  interval_cases f
  · exact famSpec_of rfl resFamSum11_check fun l hl ↦ (resFamList11_getD hl).2
  · exact famSpec_of rfl resFamSum13_check fun l hl ↦ (resFamList13_getD hl).2
  · exact famSpec_of rfl resFamSum14_check fun l hl ↦ (resFamList14_getD hl).2
  · exact famSpec_of rfl resFamSum15_check fun l hl ↦ (resFamList15_getD hl).2
  · exact famSpec_of rfl evFamSum2_check fun l hl ↦ (evFamList2_getD hl).2
  · exact famSpec_of rfl resFamSum16_check fun l hl ↦ (resFamList16_getD hl).2
  · exact famSpec_of rfl resFamSum17_check fun l hl ↦ (resFamList17_getD hl).2
  · exact famSpec_of rfl evFamSum3_check fun l hl ↦ (evFamList3_getD hl).2
  · exact famSpec_of rfl evFamSum4_check fun l hl ↦ (evFamList4_getD hl).2
  · exact famSpec_of rfl evFamSum0_check fun l hl ↦ (evFamList0_getD hl).2
  · exact famSpec_of rfl evFamSum1_check fun l hl ↦ (evFamList1_getD hl).2
  · exact famSpec_of rfl evFamSum5_check fun l hl ↦ (evFamList5_getD hl).2

/-! ### The guards -/

/-- **The scalar guard.** A scalar row passing `evScalarGuard` has every slot within `2^80` of the
offset `β₀`. -/
theorem abs_slot_sub_of_evScalarGuard {S : ℕ} (hS : S < 2 ^ (evenKernel.Ws * evenKernel.L))
    (h : evScalarGuard evenRows S = true) {l : ℕ} (hl : l < evenKernel.L) :
    |(slot evenKernel.Ws l S : ℤ) - evenKernel.β₀| ≤ 2 ^ 80 := by
  have hW : 0 < evenKernel.Ws := by norm_num [evenKernel]
  have hc : evenKernel.β₀ - 2 ^ 80 + 2 ^ 81 ≤ 2 ^ evenKernel.Ws := by norm_num [evenKernel]
  unfold evScalarGuard at h
  rw [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨hle, hmask⟩ := h
  change constSlots evenKernel.Ws evenKernel.L (evenKernel.β₀ - 2 ^ 80) ≤ S at hle
  have hsub : ∀ k < evenKernel.L,
      slot evenKernel.Ws k (S - constSlots evenKernel.Ws evenKernel.L (evenKernel.β₀ - 2 ^ 80)) <
        2 ^ 81 := fun k hk ↦ allSlots_lt_of_guardMask hmask hk
  have hge := le_slot_of_sub_slotsBelow hW hc hS hle hsub
  have hsl := slot_sub_constSlots hW hS hge
  have h1 := hsub l hl
  rw [hsl, slot_packed_eq (fun k _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _)),
    ite_eq_left hl] at h1
  have h2 := hge l hl
  have hβ : 2 ^ 80 ≤ evenKernel.β₀ := by norm_num [evenKernel]
  rw [abs_le]
  constructor
  · have : ((evenKernel.β₀ - 2 ^ 80 : ℕ) : ℤ) ≤ slot evenKernel.Ws l S := by exact_mod_cast h2
    rw [Nat.cast_sub hβ] at this; push_cast at this; linarith
  · have : slot evenKernel.Ws l S < 2 ^ 81 + (evenKernel.β₀ - 2 ^ 80) := by omega
    have : (slot evenKernel.Ws l S : ℤ) < 2 ^ 81 + ((evenKernel.β₀ - 2 ^ 80 : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [Nat.cast_sub hβ] at this; push_cast at this; linarith

end NavierStokes.Nonuniqueness.EvenResidual
