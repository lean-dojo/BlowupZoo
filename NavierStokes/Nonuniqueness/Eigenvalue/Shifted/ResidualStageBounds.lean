/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstanceSpec

/-!
# The first-stage vectors of the residual kernel of a family against their real values

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds` for the stored fields of the route:
slot `150 a + l` of the data row `m` of the source `src` is `2^37` times the coefficient
`resSrcCoeff R a src l m` of the field `a` (`signedSlot_dataRow`), the radial, stencil and swirl
coefficients `srcCoeff` of the field `𝒟.fieldN a` (sources `0` to `2`), its pressure coefficients
(source `3`) and the slots of the subtracted table over `2^37` (sources `4` to `6`,
`oddPSlot R.kernel`). The first-stage value of the vector `v` is then within
`2^37 ∑_m |d_m| modeErr` of `2^99` times the real first-stage value `resStage R a v l β`
(`abs_stageVal_sub_le`), which is at most `stageAbs R a v l` at every `β` (`abs_resStage_le`). The
real values are the row coefficients of the field (`resStage_fields`), the pressure rows
(`resStage_pressure_rows`) and the odd sine series of the table (`resStage_P`). The nodes, mode
values and transforms are those of the route.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset FiniteRank ResidualKernel

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-! ### The data rows -/

/-- The coefficients of the source `src` of the field `a` in the data rows, at the scale `1`:
the radial, stencil and swirl coefficients `srcCoeff` of the field (`src < 3`), its
pressure coefficients (`src = 3`) and the components of the table over `2^37` (`src ≥ 4`). -/
def resSrcCoeff (a src l m : ℕ) : ℝ :=
  if src < 3 then
    (if hl : l < 150 then srcCoeff (𝒟.fieldN a) src ⟨l, hl⟩ m else 0)
  else if src = 3 then
    (if h : l < 150 ∧ m < 300 then (𝒟.fieldN a).pressure ⟨m, h.2⟩ ⟨l, h.1⟩ else 0)
  else (oddPSlot ℛ.kernel (src - 4) m (150 * a + l) : ℝ) / 2 ^ 37

/-- A pressure entry of a family is `2^37` times the pressure coefficient of its field. -/
theorem pressureAt_eq (𝒟 : TableFamily) {a l m : ℕ} (ha : a < 25) (hl : l < 150) (hm : m < 300) :
    (pressureAt 𝒟 a l m : ℝ) = 2 ^ 37 * (𝒟.fieldN a).pressure ⟨m, hm⟩ ⟨l, hl⟩ := by
  have hp := 𝒟.pressurePrecision_le ⟨a, ha⟩
  have hfin : (⟨a % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) = ⟨a, ha⟩ :=
    Fin.ext (Nat.mod_eq_of_lt ha)
  unfold pressureAt
  rw [dite_eq_left (show a < 25 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩), TableFamily.fieldN, hfin,
    TableFamily.field_pressure]
  push_cast
  rw [show (2 : ℝ) ^ 37 = 2 ^ (37 - (𝒟.tables ⟨a, ha⟩).pressurePrecision) *
    2 ^ (𝒟.tables ⟨a, ha⟩).pressurePrecision by rw [← pow_add, Nat.sub_add_cancel hp]]
  field_simp

/-- **The data rows.** Slot `150 a + l` of the data row `m` of the source `src` is `2^37` times
the coefficient `resSrcCoeff a src l m`. -/
theorem signedSlot_dataRow {a src l m : ℕ} (ha : a < 25) (hs : src < 7) (hl : l < 150)
    (hm : m < residualKernel.nrows src) :
    (signedSlot 128 (150 * a + l) (ℛ.kernel.dataRow src m) : ℝ) =
      2 ^ 37 * resSrcCoeff ℛ a src l m := by
  by_cases h3 : src < 3
  · rw [ℛ.dataRow_field h3 (nrows_eq_srcRows h3 ▸ hm), signedSlot_dataFast 𝒟 h3 ha hl m,
      resSrcCoeff, ite_eq_left h3, dite_eq_left hl]
    exact dataInt_eq 𝒟 ha h3 ⟨l, hl⟩ m
  by_cases h3' : src = 3
  · subst h3'
    have hm' : m < 300 := hm
    rw [ℛ.dataRow_pressure hm', signedSlot_pressFast 𝒟 ha hl m, resSrcCoeff, ite_eq_right h3,
      ite_eq_left rfl, dite_eq_left ⟨hl, hm'⟩]
    exact pressureAt_eq 𝒟 ha hl hm'
  · rw [resSrcCoeff, ite_eq_right h3, ite_eq_right h3']
    unfold oddPSlot
    rw [show 4 + (src - 4) = src by omega]
    field_simp

/-! ### The first-stage values -/

/-- The real first-stage value of the vector `v` of the field `a` at the column `l`. -/
def resStage (a v l : ℕ) (β : ℝ) : ℝ :=
  ∑ m ∈ range (residualKernel.nrows (vSrc v)), resSrcCoeff ℛ a (vSrc v) l m *
    resTransform (vTr v) m β

/-- The bound `∑_m |d_m| max |κ_m|` of a real first-stage value at every `β`. -/
def stageAbs (a v l : ℕ) : ℝ :=
  ∑ m ∈ range (residualKernel.nrows (vSrc v)), |resSrcCoeff ℛ a (vSrc v) l m| *
    transformMax (vTr v) m

/-- Every real first-stage value is at most its bound `stageAbs`. -/
theorem abs_resStage_le (a v l : ℕ) (β : ℝ) : |resStage ℛ a v l β| ≤ stageAbs ℛ a v l := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_resTransform_le _ m β) (abs_nonneg _)

/-- **The first-stage values.** At every node `j` the first-stage value of the vector `v < 15` of
the field `a < 25` at the column `l < 150` is within `2^37 ∑_m |d_m| modeErr` of `2^99` times its
real value at `β_j`. -/
theorem abs_stageVal_sub_le (j : ℕ) {a v l : ℕ} (ha : a < 25) (hv : v < 15) (hl : l < 150) :
    |(ℛ.kernel.stageVal (fun v ↦ ℛ.kernel.stage1 v j) a v l : ℝ) -
        2 ^ 99 * resStage ℛ a v l (resBeta j)| ≤
      2 ^ 37 * ∑ m ∈ range (residualKernel.nrows (vSrc v)),
        |resSrcCoeff ℛ a (vSrc v) l m| * modeErr (vTr v) m := by
  rw [stageVal_stage1 ℛ.paramSpec hv (ℛ.dataSpec (vSrc_lt hv))
    residualKernel_nrows_le j ha hl, resStage, mul_sum, mul_sum]
  simp only [residualKernelOf_nrows, residualKernelOf_w₁, residualKernelOf_L]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  have hm' := mem_range.mp hm
  have hd := signedSlot_dataRow ℛ ha (vSrc_lt hv) hl hm'
  have hk := abs_mode_sub_le (m := m) (vTr_lt hv)
    (by have := residualKernel_nrows_le (src := vSrc v); omega) j
  simp only [show residualKernel.w₁ = 128 from rfl, show residualKernel.L = 150 from rfl, hd]
  rw [residualKernelOf_mode _ _ (vTr_lt hv)
    (by have := residualKernel_nrows_le (src := vSrc v); omega) j]
  rw [show (residualKernel.mode (vTr v) j m : ℝ) * (2 ^ 37 * resSrcCoeff ℛ a (vSrc v) l m) -
      2 ^ 99 * (resSrcCoeff ℛ a (vSrc v) l m * resTransform (vTr v) m (resBeta j)) =
      2 ^ 37 * resSrcCoeff ℛ a (vSrc v) l m * ((residualKernel.mode (vTr v) j m : ℝ) -
        2 ^ 62 * resTransform (vTr v) m (resBeta j)) by ring, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (by positivity)

/-- The radial vectors `v < 3`: the radial row coefficients of the transform `v`. -/
theorem resStage_radial (a : ℕ) {v : ℕ} (hv : v < 3) (l : Fin 150) (β : ℝ) :
    resStage ℛ a v l β = (𝒟.fieldN a).radialRowOf (resTransform v) l β := by
  have hs : vSrc v = 0 := by unfold vSrc; split_ifs <;> omega
  have ht : vTr v = v := by unfold vTr; split_ifs <;> omega
  rw [OddCoefficients.radialRowOf_eq_cForm, resStage, hs, ht,
    show residualKernel.nrows 0 = 300 + 1 from rfl]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resSrcCoeff, ite_eq_left (by norm_num), dite_eq_left l.isLt]
  rfl

/-- The polar vectors `3 + v`, `v < 3`: `-2 (2l+1)(2l+2)` times the polar row coefficients of
the transform `v` (the doubled stencil of the radial coefficients). -/
theorem resStage_polar (a : ℕ) {v : ℕ} (hv : v < 3) (l : Fin 150) (β : ℝ) :
    resStage ℛ a (3 + v) l β = -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) *
      (𝒟.fieldN a).polarRowOf (resTransform v) l β := by
  have hs : vSrc (3 + v) = 1 := by unfold vSrc; split_ifs <;> omega
  have ht : vTr (3 + v) = v := by unfold vTr; split_ifs <;> omega
  have hx : (2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) ≠ 0 := by positivity
  rw [OddCoefficients.polarRowOf_eq_cForm, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hx, one_mul,
    resStage, hs, ht, show residualKernel.nrows 1 = 300 + 2 from rfl]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resSrcCoeff, ite_eq_left (by norm_num), dite_eq_left l.isLt]
  rfl

/-- The swirl vectors `6 + v`, `v < 3`: the swirl row coefficients of the transform `v`. -/
theorem resStage_swirl (a : ℕ) {v : ℕ} (hv : v < 3) (l : Fin 150) (β : ℝ) :
    resStage ℛ a (6 + v) l β = (𝒟.fieldN a).swirlRowOf (resTransform v) l β := by
  have hs : vSrc (6 + v) = 2 := by unfold vSrc; split_ifs <;> omega
  have ht : vTr (6 + v) = v := by unfold vTr; split_ifs <;> omega
  rw [OddCoefficients.swirlRowOf_eq_cForm, resStage, hs, ht,
    show residualKernel.nrows 2 = 300 + 1 from rfl]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resSrcCoeff, ite_eq_left (by norm_num), dite_eq_left l.isLt]
  rfl

/-- **The velocity vectors.** The nine vectors `v < 9` are the radial, `-2 (2l+1)(2l+2)` times
the polar and the swirl row coefficients of the odd cosines, their derivatives and their second
derivatives over `2^12`. -/
theorem resStage_fields (a : ℕ) (l : Fin 150) (β : ℝ) :
    let B := 𝒟.fieldN a
    let c : ℝ := -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))
    resStage ℛ a 0 l β = B.radialRowOf cosMode l β ∧
    resStage ℛ a 1 l β = B.radialRowOf cosModeDeriv l β ∧
    resStage ℛ a 2 l β = B.radialRowOf cosModeDeriv2 l β / 2 ^ 12 ∧
    resStage ℛ a 3 l β = c * B.polarRowOf cosMode l β ∧
    resStage ℛ a 4 l β = c * B.polarRowOf cosModeDeriv l β ∧
    resStage ℛ a 5 l β = c * (B.polarRowOf cosModeDeriv2 l β / 2 ^ 12) ∧
    resStage ℛ a 6 l β = B.swirlRowOf cosMode l β ∧
    resStage ℛ a 7 l β = B.swirlRowOf cosModeDeriv l β ∧
    resStage ℛ a 8 l β = B.swirlRowOf cosModeDeriv2 l β / 2 ^ 12 := by
  intro B c
  refine ⟨resStage_radial ℛ a (by norm_num) l β, resStage_radial ℛ a (by norm_num) l β, ?_,
    resStage_polar ℛ a (v := 0) (by norm_num) l β, resStage_polar ℛ a (v := 1)
        (by norm_num) l β, ?_,
    resStage_swirl ℛ a (v := 0) (by norm_num) l β, resStage_swirl ℛ a (v := 1)
        (by norm_num) l β, ?_⟩
  · rw [resStage_radial ℛ a (by norm_num) l β, radialRowOf_resTransform_two]
  · rw [resStage_polar ℛ a (v := 2) (by norm_num) l β, polarRowOf_resTransform_two]
  · rw [resStage_swirl ℛ a (v := 2) (by norm_num) l β, swirlRowOf_resTransform_two]

/-- **The pressure vectors.** The vectors `9 + v`, `v < 3`, are the pressure rows `pressRow` of
the even sines (`v = 0`), their derivatives (`v = 1`) and their quotients by `cos β`
(`v = 2`). -/
theorem resStage_pressure (a : ℕ) {v : ℕ} (hv : v < 3) (l : Fin 150) (β : ℝ) :
    resStage ℛ a (9 + v) l β = pressRow (𝒟.fieldN a) (resTransform (3 + v)) l β := by
  have hs : vSrc (9 + v) = 3 := by unfold vSrc; split_ifs <;> omega
  have ht : vTr (9 + v) = 3 + v := by unfold vTr; split_ifs <;> omega
  rw [resStage, hs, ht, show residualKernel.nrows 3 = 300 from rfl, pressRow,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ resSrcCoeff ℛ a 3 l m * resTransform (3 + v) m β) 300]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resSrcCoeff, ite_eq_right (by norm_num), ite_eq_left rfl, dite_eq_left ⟨l.isLt, m.isLt⟩]

/-- The three pressure vectors: the rows of the even sines, their derivatives and their
quotients by `cos β`, the coefficients of the reduced pressure gradient (`reducedRow0`,
`reducedRow1`) up to the factor `1 / 22`. -/
theorem resStage_pressure_rows (a : ℕ) (l : Fin 150) (β : ℝ) :
    resStage ℛ a 9 l β = pressRow (𝒟.fieldN a) pressMode l β ∧
    resStage ℛ a 10 l β = pressRow (𝒟.fieldN a) pressModeDeriv l β ∧
    resStage ℛ a 11 l β = pressRow (𝒟.fieldN a) pressModeQuot l β :=
  ⟨resStage_pressure ℛ a (v := 0) (by norm_num) l β, resStage_pressure ℛ a (v := 1) (by norm_num) l
      β,
    resStage_pressure ℛ a (v := 2) (by norm_num) l β⟩

/-- **The vectors of the table.** The vectors `12 + v`, `v < 3`, are the odd sine series of the
component `v` of the subtracted table at the slot `150 a + l`. -/
theorem resStage_P (a : ℕ) {v : ℕ} (hv : v < 3) (l : ℕ) (β : ℝ) :
    resStage ℛ a (12 + v) l β = ∑ m ∈ range 301,
      (oddPSlot ℛ.kernel v m (150 * a + l) : ℝ) / 2 ^ 37 * Real.sin ((2 * (m : ℝ) + 1) * β) := by
  have hs : vSrc (12 + v) = 4 + v := by unfold vSrc; split_ifs <;> omega
  have ht : vTr (12 + v) = 6 := by unfold vTr; split_ifs <;> omega
  have hn : residualKernel.nrows (4 + v) = 301 := by interval_cases v <;> rfl
  rw [resStage, hs, ht, hn]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resSrcCoeff, ite_eq_right (by omega), ite_eq_right (by omega), show 4 + v - 4 = v by omega]
  rfl

end NavierStokes.Nonuniqueness.Shifted
