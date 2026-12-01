/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualProfileSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFieldRows0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFieldRows1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFieldRows2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFieldLists
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualPRows
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileRows0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileRows1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileRows2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilyRows0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilyRows1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilyRows2
import Mathlib.Data.List.GetD

/-!
# The stored residual kernel meets the hypotheses of its semantics

The parameters of `residualKernel` (`residualKernel_paramSpec`), the lengths of its data lists
(`resData_length`), the rows of the components of the subtracted table `P`, entries at most `2^44`
(`residualKernel_dataSpec_P`; the data rows of the fields are those of the zero family,
`Shifted.Zero.residualData`), and its field families: rows of `famLen f + 1` slots with entries at
most `2^70` (`residualKernel_famSpec`), from the checks of `Certificates/ResidualFieldLists`,
`NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualPRows` and `ResidualFamilyRows<g>`; at
a node whose coefficient sums pass, the coefficient sums of the field programs
(`coefAbsSum_le_of_coefsOK`, `coefTotal_le_of_coefsOK`). On the profile side: its parameters
(`residualKernel_pparamSpec`), its data rows within `profRowBound` (`residualKernel_pdataSpec`, from
the guards of `Certificates/ResidualProfileRows<s>`), first-stage values at most `profStageMax`
(`residualKernel_pSpec`), its families (`residualKernel_pfamSpec`) and, at a node whose coefficient
sums pass, every profile pass (`residualKernel_pPassSpec`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-- The stored odd residual kernel uses 25 fields and 150 angular columns, with 128-bit data,
192-bit scalar and 160-bit family slots, mode offset `2^82` and scalar offset `2^84`. -/
theorem residualKernel_paramSpec : residualKernel.ParamSpec :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Field data -/

/-- The seven stored source lists have lengths 301, 302, 301, 300, 301, 301 and 301, respectively,
including the extra polar endpoint and the shorter pressure source. -/
theorem resData_length : resData0.length = 301 ∧ resData1.length = 302 ∧ resData2.length = 301 ∧
    resData3.length = 300 ∧ resData4.length = 301 ∧ resData5.length = 301 ∧
    resData6.length = 301 := by
  decide +kernel

/-- Every residual source has at most 302 rows, the uniform capacity used to bound first-stage
combinations. -/
theorem residualKernel_nrows_le {src : ℕ} : residualKernel.nrows src ≤ 302 := by
  unfold ResidualKernel.nrows
  cases Nat.beq src 1 <;> cases Nat.beq src 3 <;> simp [residualKernel]

/-- The components of the subtracted table `P` (the sources `4` to `6`) meet the data
specification: their rows pass the bound check `signedGuardCheck 128 45 3750`. -/
theorem residualKernel_dataSpec_P {k : ℕ} (hk : k < 3) : residualKernel.DataSpec (4 + k) := by
  interval_cases k
  · exact Shifted.dataSpec_of_guard (data := residualKernel.data)
      (dataSum := residualKernel.dataSum) resData_length.2.2.2.2.1 resDataSum4_check
      resData4_guard
  · exact Shifted.dataSpec_of_guard (data := residualKernel.data)
      (dataSum := residualKernel.dataSum) resData_length.2.2.2.2.2.1 resDataSum5_check
      resData5_guard
  · exact Shifted.dataSpec_of_guard (data := residualKernel.data)
      (dataSum := residualKernel.dataSum) resData_length.2.2.2.2.2.2 resDataSum6_check
      resData6_guard

/-! ### Field families -/

private theorem famSpec_of {f : ℕ} (hlen : (residualKernel.fam f).length = 150)
    (hsum : residualKernel.famSum f = listRowSum (residualKernel.fam f))
    (hrow : ∀ l < 150, signedGuardCheck 160 71 (residualKernel.famLen f + 1)
      ((residualKernel.fam f).getD l 0) = true) :
    residualKernel.FamSpec f := by
  refine ⟨hlen, hsum, fun l hl ↦ lt_of_signedGuardCheck (hrow l hl), fun l hl t ht ↦ ?_⟩
  have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (hrow l hl) ht
  rwa [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at h

/-- **The field families.** -/
theorem residualKernel_famSpec {f : ℕ} (hf : f < 12) : residualKernel.FamSpec f := by
  interval_cases f
  · exact famSpec_of rfl resFamSum0_check fun l hl ↦ (resFamList0_getD hl).2
  · exact famSpec_of rfl resFamSum1_check fun l hl ↦ (resFamList1_getD hl).2
  · exact famSpec_of rfl resFamSum2_check fun l hl ↦ (resFamList2_getD hl).2
  · exact famSpec_of rfl resFamSum3_check fun l hl ↦ (resFamList3_getD hl).2
  · exact famSpec_of rfl resFamSum4_check fun l hl ↦ (resFamList4_getD hl).2
  · exact famSpec_of rfl resFamSum5_check fun l hl ↦ (resFamList5_getD hl).2
  · exact famSpec_of rfl resFamSum6_check fun l hl ↦ (resFamList6_getD hl).2
  · exact famSpec_of rfl resFamSum7_check fun l hl ↦ (resFamList7_getD hl).2
  · exact famSpec_of rfl resFamSum8_check fun l hl ↦ (resFamList8_getD hl).2
  · exact famSpec_of rfl resFamSum9_check fun l hl ↦ (resFamList9_getD hl).2
  · exact famSpec_of rfl resFamSum10_check fun l hl ↦ (resFamList10_getD hl).2
  · exact famSpec_of rfl resFamSum15_check fun l hl ↦ (resFamList15_getD hl).2

/-! ### The field series at a node -/

/-- The vectors and the family of every group of the field series `p` at the node `j`. -/
def fieldShape (j p : ℕ) : List (List ℕ × ℕ) :=
  (residualKernel.fieldProgram j p).map fun g ↦ (g.1.map Prod.snd, g.2)

private theorem fieldShape_const (j : ℕ) {p : ℕ} (hp : p < 16) :
    fieldShape j p = fieldShape 0 p := by
  interval_cases p <;> simp [fieldShape, ResidualKernel.fieldProgram]

private theorem fieldShape_check : ∀ p < 16, (fieldShape 0 p).length ≤ 3 ∧
    ∀ s ∈ fieldShape 0 p, s.2 < 12 ∧ (∀ v ∈ s.1, v < 15) ∧
      residualKernel.famLen s.2 = residualKernel.famLen ((fieldShape 0 p).headD ([], 0)).2 := by
  decide +kernel

/-- Each of the sixteen field programs has at most three groups, references only twelve field
families and fifteen stage vectors, and uses compatible compact family lengths within the
series. -/
theorem fieldProgram_shape (j : ℕ) {p : ℕ} (hp : p < 16) :
    (residualKernel.fieldProgram j p).length ≤ 3 ∧
      ∀ g ∈ residualKernel.fieldProgram j p, g.2 < 12 ∧ (∀ c ∈ g.1, c.2 < 15) ∧
        residualKernel.famLen g.2 = residualKernel.famLen (residualKernel.seriesFam j p) := by
  obtain ⟨hlen, hs⟩ := fieldShape_check p hp
  rw [← fieldShape_const j hp] at hlen hs
  have hhead : ((fieldShape j p).headD ([], 0)).2 = residualKernel.seriesFam j p := by
    unfold fieldShape ResidualKernel.seriesFam
    cases residualKernel.fieldProgram j p <;> rfl
  rw [hhead] at hs
  refine ⟨by simpa [fieldShape] using hlen, fun g hg ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs _ (List.mem_map_of_mem (f := fun g ↦ (g.1.map Prod.snd, g.2)) hg)
  exact ⟨h1, fun c hc ↦ h2 _ (List.mem_map_of_mem hc), h3⟩

/-- A passing node coefficient check bounds the absolute coefficient sum of each group in a valid
field program by `2^54`. -/
theorem coefAbsSum_le_of_coefsOK {j : ℕ} (h : residualKernel.coefsOK j = true) {p : ℕ}
    (hp : p < 16) {g : ResidualKernel.PassGroup} (hg : g ∈ residualKernel.fieldProgram j p) :
    ResidualKernel.coefAbsSum g.1 ≤ 2 ^ 54 := by
  simp only [ResidualKernel.coefsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact Nat.le_of_ble_eq_true ((h.1 p hp).1 g hg)

/-- The same check bounds the sum of group absolute coefficient sums for each field series by
`2^55`, controlling the accumulated series magnitude. -/
theorem coefTotal_le_of_coefsOK {j : ℕ} (h : residualKernel.coefsOK j = true) {p : ℕ}
    (hp : p < 16) :
    ((residualKernel.fieldProgram j p).map fun g ↦ ResidualKernel.coefAbsSum g.1).sum ≤
      2 ^ 55 := by
  simp only [ResidualKernel.coefsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact Nat.le_of_ble_eq_true (h.1 p hp).2

/-! ### Profile data and families -/

/-- The stored profile kernel uses 232-bit data, 288-bit scalar and 160-bit family slots across 150
columns, with mode offset `2^76` and scalar offset `2^90`. -/
theorem residualKernel_pparamSpec : residualKernel.PParamSpec :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The row bounds of the profile data: `2^140` (radial and swirl rows), `2^142` and `2^130`
(the polar stencil rows below and from `100`). -/
def profRowBound (src m : ℕ) : ℕ :=
  if src = 1 then (if m < 100 then 2 ^ 142 else 2 ^ 130) else 2 ^ 140

/-- The bound of the profile first-stage values. -/
def profStageMax : ℕ := 1200 ^ 2 * 2 ^ 63 * 2 ^ 140

private theorem pdataRow_eq {src m : ℕ} (hlen : (residualKernel.pdata src).length =
    residualKernel.pnrows src) (hm : m < residualKernel.pnrows src) :
    residualKernel.pdataRow src m = (residualKernel.pdata src).reverse.getD m 0 := by
  unfold ResidualKernel.pdataRow
  rw [← hlen] at hm ⊢
  exact (congrFun (List.getD_reverse _ hm) 0).symm

private theorem pdataSpec_of {src : ℕ} {g : ℕ → ℕ}
    (hlen : (residualKernel.pdata src).length = residualKernel.pnrows src)
    (hsum : residualKernel.pdataSum src = listRowSum (residualKernel.pdata src))
    (hrow : ∀ m < residualKernel.pnrows src,
      signedGuardCheck 232 (g m) 150 ((residualKernel.pdata src).reverse.getD m 0) = true)
    (hg : ∀ m, 1 ≤ g m ∧ g m < 232 ∧ slotBias (g m) = profRowBound src m)
    (hfit : 2 * ResidualKernel.pstageBound (residualKernel.pnrows src) (profRowBound src) <
      2 ^ 232) :
    residualKernel.PDataSpec src (profRowBound src) := by
  refine ⟨hlen, hsum, fun m hm ↦ ?_, fun m hm k hk ↦ ?_, hfit⟩
  · rw [pdataRow_eq hlen hm]; exact lt_of_signedGuardCheck (hrow m hm)
  · rw [pdataRow_eq hlen hm, ← (hg m).2.2]
    exact natAbs_signedSlot_le_of_signedGuardCheck (hg m).2.1 (hrow m hm) hk

set_option exponentiation.threshold 300 in
/-- The polar stage bound splits at radial index 100: summing the odd-frequency weights gives the
squared endpoints, with row bounds `2^142` before the split and `2^130` afterward. -/
theorem pstageBound_profRowBound_one :
    ResidualKernel.pstageBound 1201 (profRowBound 1) =
      100 ^ 2 * 2 ^ 63 * 2 ^ 142 + (1201 ^ 2 - 100 ^ 2) * 2 ^ 63 * 2 ^ 130 := by
  unfold ResidualKernel.pstageBound
  rw [← sum_range_add_sum_Ico _ (show 100 ≤ 1201 by norm_num)]
  have h1 : ∑ m ∈ range 100, (2 * m + 1) * 2 ^ 63 * profRowBound 1 m =
      ∑ m ∈ range 100, (2 * m + 1) * 2 ^ 63 * 2 ^ 142 :=
    sum_congr rfl fun m hm ↦ by simp [profRowBound, mem_range.mp hm]
  have h2 : ∑ m ∈ Ico 100 1201, (2 * m + 1) * 2 ^ 63 * profRowBound 1 m =
      ∑ m ∈ Ico 100 1201, (2 * m + 1) * 2 ^ 63 * 2 ^ 130 :=
    sum_congr rfl fun m hm ↦ by
      simp [profRowBound, show ¬ m < 100 by have := (mem_Ico.mp hm).1; omega]
  have hs : ∑ m ∈ Ico 100 1201, (2 * m + 1) = 1201 ^ 2 - 100 ^ 2 := by
    have := sum_range_add_sum_Ico (fun m ↦ 2 * m + 1) (show 100 ≤ 1201 by norm_num)
    rw [ResidualKernel.sum_range_two_mul_add_one, ResidualKernel.sum_range_two_mul_add_one] at this
    omega
  rw [h1, h2, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, ResidualKernel.sum_range_two_mul_add_one,
    hs]

set_option exponentiation.threshold 300 in
/-- Each of the three stored profile sources has the specified length, packed sum and rowwise signed
bounds, and its first-stage combinations fit in 232-bit slots. -/
theorem residualKernel_pdataSpec {src : ℕ} (hs : src < 3) :
    residualKernel.PDataSpec src (profRowBound src) := by
  interval_cases src
  · refine pdataSpec_of resPData0_length resPDataSum0_check (g := fun _ ↦ 141)
      (fun m hm ↦ (resPData0_getD hm).2) (fun m ↦ ⟨by norm_num, by norm_num, ?_⟩) ?_
    · simp only [profRowBound, show (0 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact slotBias_succ 140
    · have : (profRowBound 0) = fun _ ↦ 2 ^ 140 := funext fun m ↦ by simp [profRowBound]
      rw [this, ResidualKernel.pstageBound_const, show residualKernel.pnrows 0 = 1200 from rfl]
      norm_num
  · refine pdataSpec_of resPData1_length resPDataSum1_check
      (g := fun m ↦ if m < 100 then 143 else 131)
      (fun m hm ↦ (resPData1_getD hm).2) (fun m ↦ ?_) ?_
    · by_cases h : m < 100
      · simp only [h, ↓reduceIte, profRowBound]
        exact ⟨by norm_num, by norm_num, slotBias_succ 142⟩
      · simp only [h, ↓reduceIte, profRowBound]
        exact ⟨by norm_num, by norm_num, slotBias_succ 130⟩
    · rw [show residualKernel.pnrows 1 = 1201 from rfl, pstageBound_profRowBound_one]
      norm_num
  · refine pdataSpec_of resPData2_length resPDataSum2_check (g := fun _ ↦ 141)
      (fun m hm ↦ (resPData2_getD hm).2) (fun m ↦ ⟨by norm_num, by norm_num, ?_⟩) ?_
    · simp only [profRowBound, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact slotBias_succ 140
    · have : (profRowBound 2) = fun _ ↦ 2 ^ 140 := funext fun m ↦ by simp [profRowBound]
      rw [this, ResidualKernel.pstageBound_const, show residualKernel.pnrows 2 = 1200 from rfl]
      norm_num

/-- Every profile source has at most 1201 rows, including the overwritten polar endpoint. -/
theorem residualKernel_pnrows_le {src : ℕ} : residualKernel.pnrows src ≤ 1201 := by
  unfold ResidualKernel.pnrows
  cases Nat.beq src 1 <;> simp [residualKernel]

set_option exponentiation.threshold 300 in
/-- The three stored profile sources satisfy their rowwise data specifications and the common stage
bound `1200²*2^63*2^140`, including the sharper split polar bound. -/
theorem residualKernel_pSpec : residualKernel.PSpec profRowBound profStageMax := by
  refine ⟨fun src hs ↦ residualKernel_pdataSpec hs, fun _ _ ↦ residualKernel_pnrows_le,
    fun src hs ↦ ?_⟩
  interval_cases src
  · have : (profRowBound 0) = fun _ ↦ 2 ^ 140 := funext fun m ↦ by simp [profRowBound]
    rw [this, ResidualKernel.pstageBound_const, show residualKernel.pnrows 0 = 1200 from rfl,
      profStageMax]
  · rw [show residualKernel.pnrows 1 = 1201 from rfl, pstageBound_profRowBound_one, profStageMax]
    norm_num
  · have : (profRowBound 2) = fun _ ↦ 2 ^ 140 := funext fun m ↦ by simp [profRowBound]
    rw [this, ResidualKernel.pstageBound_const, show residualKernel.pnrows 2 = 1200 from rfl,
      profStageMax]

private theorem pfamSpec_of {f : ℕ} (hlen : (residualKernel.pfam f).length = 150)
    (hsum : residualKernel.pfamSum f = listRowSum (residualKernel.pfam f))
    (hrow : ∀ l < 150, signedGuardCheck 160 71 (residualKernel.pfamLen f + 1)
      ((residualKernel.pfam f).getD l 0) = true) :
    residualKernel.PFamSpec f := by
  refine ⟨hlen, hsum, fun l hl ↦ lt_of_signedGuardCheck (hrow l hl), fun l hl t ht ↦ ?_⟩
  have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (hrow l hl) ht
  rwa [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at h

/-- **The profile families.** -/
theorem residualKernel_pfamSpec {f : ℕ} (hf : f < 7) : residualKernel.PFamSpec f := by
  interval_cases f
  · exact pfamSpec_of rfl resFamSum11_check fun l hl ↦ (resFamList11_getD hl).2
  · exact pfamSpec_of rfl resFamSum12_check fun l hl ↦ (resFamList12_getD hl).2
  · exact pfamSpec_of rfl resFamSum13_check fun l hl ↦ (resFamList13_getD hl).2
  · exact pfamSpec_of rfl resFamSum14_check fun l hl ↦ (resFamList14_getD hl).2
  · exact pfamSpec_of rfl resFamSum15_check fun l hl ↦ (resFamList15_getD hl).2
  · exact pfamSpec_of rfl resFamSum16_check fun l hl ↦ (resFamList16_getD hl).2
  · exact pfamSpec_of rfl resFamSum17_check fun l hl ↦ (resFamList17_getD hl).2

/-- The vectors and the family of the profile series `p` at the node `j`. -/
def profShape (j p : ℕ) : List ℕ × ℕ :=
  ((residualKernel.profProgram j p).1.map Prod.snd, (residualKernel.profProgram j p).2)

private theorem profShape_const (j : ℕ) {p : ℕ} (hp : p < 11) :
    profShape j p = profShape 0 p := by
  interval_cases p <;> simp [profShape, ResidualKernel.profProgram]

private theorem profShape_check :
    ∀ p < 11, (profShape 0 p).2 < 7 ∧ ∀ v ∈ (profShape 0 p).1, v < 6 := by
  decide +kernel

/-- Each of the eleven profile programs selects one of seven profile families and references only
the six profile first-stage vectors. -/
theorem profProgram_shape (j : ℕ) {p : ℕ} (hp : p < 11) :
    (residualKernel.profProgram j p).2 < 7 ∧ ∀ c ∈ (residualKernel.profProgram j p).1, c.2 < 6 := by
  obtain ⟨h1, h2⟩ := profShape_check p hp
  rw [← profShape_const j hp] at h1 h2
  exact ⟨h1, fun c hc ↦ h2 _ (List.mem_map_of_mem hc)⟩

set_option exponentiation.threshold 300 in
/-- **The profile passes** of the stored kernel at a node `j` whose coefficient sums pass. -/
theorem residualKernel_pPassSpec {j : ℕ} (h : residualKernel.coefsOK j = true) {p : ℕ}
    (hp : p < 11) :
    residualKernel.PPassSpec (fun v ↦ residualKernel.profStage1 v j)
      (residualKernel.profProgram j p) profStageMax := by
  obtain ⟨-, hv⟩ := profProgram_shape j hp
  have hc : ResidualKernel.coefAbsSum (residualKernel.profProgram j p).1 ≤ 2 ^ 52 := by
    simp only [ResidualKernel.coefsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    exact Nat.le_of_ble_eq_true (h.2 p hp)
  refine ⟨hv, hc, fun v hv' ↦ residualKernel.profStage1_lt residualKernel_pparamSpec
    residualKernel_pSpec hv' j, fun l hl c hcm ↦ ?_, by rw [profStageMax]; norm_num⟩
  exact residualKernel.natAbs_pstageVal_le residualKernel_pparamSpec residualKernel_pSpec
    (hv c hcm) j hl

end NavierStokes.Nonuniqueness.Determinant
