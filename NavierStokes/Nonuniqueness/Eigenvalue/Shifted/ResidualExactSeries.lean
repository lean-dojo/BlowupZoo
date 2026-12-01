/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderBound

/-!
# The exact field series of the residual kernel of a family are the analytic rows

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries`: on the real first-stage values
`resStage R a` of the field `a` and the real node constants at `β`, the exact field series
`seriesEx` is, at the coefficient `u`, the Laurent slot `2u + fieldSeriesPar p` of an analytic row
on the window `300` (`seriesEx_eq_fieldSeriesRow`): the field-only parts of the residual less the
components of the subtracted table, the velocity tables, their derivatives, the swirl quotient and
the reduced pressure gradients (`fieldSeriesRow`). The component `k` of the subtracted table of the
field `a` is the row `pRowBase R a k β`, the odd sine series `pCoefBeta R` of its stored
coefficients `storedPCoeff R.kernel` on the angular rows `pThetaRow k` of the route.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis Finset FiniteRank FiniteRank.OddCoefficients NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-- The `β` coefficient `∑_m c_{kml} sin ((2m+1)β)` of the component `k` of the table at the angular
index `l`. -/
def pCoefBeta (a : ℕ) (k : Fin 3) (l : Fin 150) (β : ℝ) : ℝ :=
  ∑ m : Fin 301, storedPCoeff ℛ.kernel a k m l * Real.sin ((2 * (m : ℝ) + 1) * β)

/-- The component `k` of the subtracted table at `β` as a row on the window `300`. -/
def pRowBase (a : ℕ) (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ pCoefBeta ℛ a k l β) (pThetaRow k)

/-- The first-stage vectors of the table are its `β` coefficients. -/
theorem resStage_P_eq (a : ℕ) (k : Fin 3) (l : Fin 150) (β : ℝ) :
    resStage ℛ a (12 + k) l β = pCoefBeta ℛ a k l β := by
  rw [resStage_P ℛ a k.isLt l β, pCoefBeta, ← Fin.sum_univ_eq_sum_range]
  rfl

/-! ### The analytic field series -/

/-- The analytic rows on the window `300` of the field series `p` of the field `a` at `β`: the
field-only parts less the components of the table (`0`, `3`, `8`), the velocity tables (`1`, `4`,
`10`), the weighted `β` derivatives (`2`, `5`, `11`), the `θ` derivatives (`6`, `7`, `12`), the
angular Laplacian of the swirl (`9`), the swirl quotient (`13`) and the reduced pressure
gradients (`14`, `15`). -/
def fieldSeriesRow (a : ℕ) (β : ℝ) (p : ℕ) : ℕ → ℝ :=
  match p with
  | 0 => fieldF (𝒟.fieldN a) 0 β - pRowBase ℛ a 0 β
  | 1 => fieldU (𝒟.fieldN a) 0 β
  | 2 => fieldW (𝒟.fieldN a) 0 β
  | 3 => fieldF (𝒟.fieldN a) 1 β - pRowBase ℛ a 1 β
  | 4 => fieldU (𝒟.fieldN a) 1 β
  | 5 => fieldW (𝒟.fieldN a) 1 β
  | 6 => fieldDθ (𝒟.fieldN a) 0 β
  | 7 => fieldDθ (𝒟.fieldN a) 1 β
  | 8 => fieldSwirlOnly (𝒟.fieldN a) β - pRowBase ℛ a 2 β
  | 9 => fieldSwirlLap (𝒟.fieldN a) β
  | 10 => fieldU (𝒟.fieldN a) 2 β
  | 11 => fieldW (𝒟.fieldN a) 2 β
  | 12 => fieldDθ (𝒟.fieldN a) 2 β
  | 13 => fieldQ (𝒟.fieldN a) β
  | 14 => reducedRow0 (𝒟.fieldN a) β
  | _ => reducedRow1 (𝒟.fieldN a) β

/-- The angular factor `(2l+1)(2l+2)` does not vanish. -/
private theorem mu_ne (l : Fin 150) : (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) ≠ 0 := by
  positivity

section Series

variable (a : ℕ) (β : ℝ) (u : ℕ)

/-- The exact field series `0` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 0`. -/
theorem seriesEx_fieldRow_zero :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 0 u =
      fieldSeriesRow ℛ a β 0 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 0 =
      [([(resNodeConst 4 β - 2 * resNodeConst 7 β, 0), (resNodeConst 5 β, 1),
        (2 ^ 12 * resNodeConst 6 β, 2), (resNodeConst 7 β, 3)], 0),
        ([(-resNodeConst 7 β, 0)], 9), ([(-1, 12)], 7)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 0 = 0 from rfl, show famIdx 9 = 9 from rfl, show famIdx 7 = 7 from rfl,
    show resPar 0 = 1 from rfl, show resPar 9 = 1 from rfl, show resPar 7 = 1 from rfl,
    ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldF_zero, pRowBase, rowCombination, Pi.sub_apply]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, h1, h2, h3, -⟩ := resStage_fields ℛ a l β
  have hP : resStage ℛ a 12 l β = pCoefBeta ℛ a 0 l β := resStage_P_eq ℛ a 0 l β
  rw [resFamExact_coe_zero, resFamExact_coe_nine, resFamExact_coe_seven, h0, h1, h2, h3, hP,
    TableFamily.fieldN_scale]
  simp only [pThetaRow, resNodeConst, angularEigenvalue, angularMu]
  ring

/-- The exact field series `1` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 1`. -/
theorem seriesEx_fieldRow_one :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 1 u =
      fieldSeriesRow ℛ a β 1 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 1 = [([(1, 0)], 0)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 0 = 0 from rfl, show resPar 0 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldU_zero, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_zero, h0, one_mul]

/-- The exact field series `2` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 2`. -/
theorem seriesEx_fieldRow_two :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 2 u =
      fieldSeriesRow ℛ a β 2 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 2 =
      [([(resNodeConst 1 β, 1), (-resNodeConst 0 β, 0)], 0)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 0 = 0 from rfl, show resPar 0 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldW_zero, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, h1, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_zero, h0, h1]
  simp only [resNodeConst]
  ring

/-- The exact field series `3` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 3`. -/
theorem seriesEx_fieldRow_three :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 3 u =
      fieldSeriesRow ℛ a β 3 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 3 =
      [([(resNodeConst 4 β, 3), (resNodeConst 5 β, 4), (2 ^ 12 * resNodeConst 6 β, 5)], 1),
        ([(-resNodeConst 7 β, 3), (4 * resNodeConst 7 β, 0)], 10), ([(-1, 13)], 11)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 1 = 1 from rfl, show famIdx 10 = 10 from rfl, show famIdx 11 = 15 from rfl,
    show resPar 1 = 1 from rfl, show resPar 10 = 1 from rfl, show resPar 15 = 1 from rfl,
    ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldF_one, pRowBase, rowCombination, Pi.sub_apply]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -, -, h3, h4, h5, -⟩ := resStage_fields ℛ a l β
  have hP : resStage ℛ a 13 l β = pCoefBeta ℛ a 1 l β := resStage_P_eq ℛ a 1 l β
  have hμ := mu_ne l
  rw [resFamExact_coe_one, resFamExact_coe_ten, resFamExact_coe_fifteen, h0, h3, h4, h5, hP,
    TableFamily.fieldN_scale]
  simp only [pThetaRow, resNodeConst, angularEigenvalue, angularMu]
  field_simp
  ring

/-- The exact field series `4` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 4`. -/
theorem seriesEx_fieldRow_four :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 4 u =
      fieldSeriesRow ℛ a β 4 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 4 = [([(1, 3)], 1)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 1 = 1 from rfl, show resPar 1 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldU_one, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, h3, -⟩ := resStage_fields ℛ a l β
  have hμ := mu_ne l
  rw [resFamExact_coe_one, h3]
  simp only [angularMu]
  field_simp

/-- The exact field series `5` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 5`. -/
theorem seriesEx_fieldRow_five :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 5 u =
      fieldSeriesRow ℛ a β 5 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 5 =
      [([(resNodeConst 1 β, 4), (-resNodeConst 0 β, 3)], 1)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 1 = 1 from rfl, show resPar 1 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldW_one, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, h3, h4, -⟩ := resStage_fields ℛ a l β
  have hμ := mu_ne l
  rw [resFamExact_coe_one, h3, h4]
  simp only [resNodeConst, angularMu]
  field_simp
  ring

/-- The exact field series `6` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 6`. -/
theorem seriesEx_fieldRow_six :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 6 u =
      fieldSeriesRow ℛ a β 6 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 6 = [([(2, 0)], 10)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 10 = 10 from rfl, show resPar 10 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldDθ_zero, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_ten, h0]
  ring

/-- The exact field series `7` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 7`. -/
theorem seriesEx_fieldRow_seven :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 7 u =
      fieldSeriesRow ℛ a β 7 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 7 = [([(1, 3)], 2)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 2 = 2 from rfl, show resPar 2 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldDθ_one, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, h3, -⟩ := resStage_fields ℛ a l β
  have hμ := mu_ne l
  rw [resFamExact_coe_two, h3]
  simp only [angularMu]
  field_simp

/-- The exact field series `8` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 8`. -/
theorem seriesEx_fieldRow_eight :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 8 u =
      fieldSeriesRow ℛ a β 8 (2 * u) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 8 =
      [([(resNodeConst 4 β, 6), (resNodeConst 5 β, 7), (2 ^ 12 * resNodeConst 6 β, 8),
        (-1, 14)], 3)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 3 = 3 from rfl, show resPar 3 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldSwirlOnly, pRowBase, rowCombination, Pi.sub_apply]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, h7, h8⟩ := resStage_fields ℛ a l β
  have hP : resStage ℛ a 14 l β = pCoefBeta ℛ a 2 l β := resStage_P_eq ℛ a 2 l β
  rw [resFamExact_coe_three, h6, h7, h8, hP, TableFamily.fieldN_scale]
  simp only [pThetaRow, resNodeConst]
  ring

/-- The exact field series `9` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 9`. -/
theorem seriesEx_fieldRow_nine :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 9 u =
      fieldSeriesRow ℛ a β 9 (2 * u) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 9 = [([(resNodeConst 7 β, 6)], 4)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 4 = 4 from rfl, show resPar 4 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldSwirlLap, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_four, h6, TableFamily.fieldN_scale]
  simp only [resNodeConst]
  ring

/-- The exact field series `10` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 10`. -/
theorem seriesEx_fieldRow_ten :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 10 u =
      fieldSeriesRow ℛ a β 10 (2 * u) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 10 = [([(1, 6)], 3)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 3 = 3 from rfl, show resPar 3 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldU_two, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_three, h6, one_mul]

/-- The exact field series `11` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 11`. -/
theorem seriesEx_fieldRow_eleven :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 11 u =
      fieldSeriesRow ℛ a β 11 (2 * u) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 11 =
      [([(resNodeConst 1 β, 7), (-resNodeConst 0 β, 6)], 3)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 3 = 3 from rfl, show resPar 3 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldW_two, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, h7, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_three, h6, h7]
  simp only [resNodeConst]
  ring

/-- The exact field series `12` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 12`. -/
theorem seriesEx_fieldRow_twelve :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 12 u =
      fieldSeriesRow ℛ a β 12 (2 * u) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 12 = [([(1, 6)], 5)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 5 = 5 from rfl, show resPar 5 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldDθ_two, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_five, h6, one_mul]

/-- The exact field series `13` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 13`. -/
theorem seriesEx_fieldRow_thirteen :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 13 u =
      fieldSeriesRow ℛ a β 13 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 13 = [([(1, 6)], 6)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 6 = 6 from rfl, show resPar 6 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, fieldQ, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := resStage_fields ℛ a l β
  rw [resFamExact_coe_six, h6, one_mul]

/-- The exact field series `14` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 14`. -/
theorem seriesEx_fieldRow_fourteen :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 14 u =
      fieldSeriesRow ℛ a β 14 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 14 =
      [([(resNodeConst 10 β, 10), (-resNodeConst 11 β, 11)], 7)] := rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 7 = 7 from rfl, show resPar 7 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, reducedRow0, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, h10, h11⟩ := resStage_pressure_rows ℛ a l β
  rw [resFamExact_coe_seven, h10, h11, TableFamily.fieldN_scale]
  simp only [resNodeConst]
  ring

/-- The exact field series `15` is a Laurent slot of the analytic row `fieldSeriesRow ℛ a β 15`. -/
theorem seriesEx_fieldRow_fifteen :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) 15 u =
      fieldSeriesRow ℛ a β 15 (2 * u + 1) := by
  have hp : fieldProgramEx (fun n ↦ resNodeConst n β) 15 = [([(resNodeConst 12 β, 11)], 8)] :=
    rfl
  rw [seriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show famIdx 8 = 8 from rfl, show resPar 8 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [fieldSeriesRow, reducedRow1, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, h11⟩ := resStage_pressure_rows ℛ a l β
  rw [resFamExact_coe_eight, h11, TableFamily.fieldN_scale]
  simp only [resNodeConst]

/-- **The exact field series are the analytic rows.** The exact series `p < 16` of the field `a`
at `β`, at the coefficient `u`, is the slot `2u + fieldSeriesPar p` of the analytic row
`fieldSeriesRow a β p`. -/
theorem seriesEx_eq_fieldSeriesRow {p : ℕ} (hp : p < 16) :
    seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) p u =
      fieldSeriesRow ℛ a β p (2 * u + fieldSeriesPar p) := by
  interval_cases p
  · exact seriesEx_fieldRow_zero ℛ a β u
  · exact seriesEx_fieldRow_one ℛ a β u
  · exact seriesEx_fieldRow_two ℛ a β u
  · exact seriesEx_fieldRow_three ℛ a β u
  · exact seriesEx_fieldRow_four ℛ a β u
  · exact seriesEx_fieldRow_five ℛ a β u
  · exact seriesEx_fieldRow_six ℛ a β u
  · exact seriesEx_fieldRow_seven ℛ a β u
  · exact seriesEx_fieldRow_eight ℛ a β u
  · exact seriesEx_fieldRow_nine ℛ a β u
  · exact seriesEx_fieldRow_ten ℛ a β u
  · exact seriesEx_fieldRow_eleven ℛ a β u
  · exact seriesEx_fieldRow_twelve ℛ a β u
  · exact seriesEx_fieldRow_thirteen ℛ a β u
  · exact seriesEx_fieldRow_fourteen ℛ a β u
  · exact seriesEx_fieldRow_fifteen ℛ a β u

end Series

end NavierStokes.Nonuniqueness.Shifted
