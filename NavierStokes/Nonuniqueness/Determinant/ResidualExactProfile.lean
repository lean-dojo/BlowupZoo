/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualProfileStageBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualShapes

/-!
# The exact profile series and combinations of the residual kernel are the analytic rows

On the real profile first-stage values `resProfStage` and the node constants `resNodeConst`, the
exact profile series `p < 11` of the kernel is the slot `2u` or `2u + 1` of the analytic row
`profSeriesRow β p` on the window `300`: a node constant (`sin β cos β / 22` or `cos β / 22`)
times a profile velocity table, its weighted `β` derivative, its `θ` derivative or the swirl
quotient (`profSeriesEx_row_zero` to `profSeriesEx_row_ten`). The doubled profile combinations
`g < 14` are twice the slot `2t + comboPar g` of the analytic rows `comboRowEx β g` on the window
`301`: the profile series widened by one coefficient (`laurentShift 300 1`) or multiplied by
`cos θ` (`laurentConv 300 1 · cosRow`) (**`comboEx_eq_comboRowEx`**). The combinations of the
kernel scale, `2^4 · resProfStage` over `2^5`, are the rows themselves (`comboEx_scaled_eq`), and
they vanish beyond the window `301` (`comboRowEx_eq_zero_of_lt`). None of this depends on the
fields.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank NavierStokes.SpectralProfile ResidualRows

/-! ### Products with `cos θ` and widenings in compact slots -/

/-- The Laurent product with `cos θ` averages the coefficients two slots apart. -/
theorem laurentConv_cosRow (T : ℕ) (Ψ : ℕ → ℝ) (n : ℕ) :
    laurentConv T 1 Ψ cosRow n = (if n < 2 * T + 1 then Ψ n / 2 else 0) +
      (if n - 2 < 2 * T + 1 then (if 2 ≤ n then Ψ (n - 2) / 2 else 0) else 0) := by
  have h : ∀ i ∈ range (2 * T + 1),
      Ψ i * (if i ≤ n ∧ n - i < 2 * 1 + 1 then cosRow (n - i) else 0) =
        (if i = n then Ψ i / 2 else 0) +
          (if i = n - 2 then (if 2 ≤ n then Ψ i / 2 else 0) else 0) := by
    intro i _
    simp only [cosRow, cosLaurent, one_ne_zero, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring1
  rw [laurentConv, sum_congr rfl h, sum_add_distrib, sum_ite_eq', sum_ite_eq' (range _) (n - 2)
    (fun i ↦ if 2 ≤ n then Ψ i / 2 else 0)]
  simp only [mem_range]

/-- The product with `cos θ` on the window `300` at the odd slot `2t + 1`. -/
theorem laurentConv_cosRow_odd (Ψ : ℕ → ℝ) (t : ℕ) :
    laurentConv 300 1 Ψ cosRow (2 * t + 1) = (if t < 300 then Ψ (2 * t + 1) / 2 else 0) +
      (if 1 ≤ t ∧ t < 301 then Ψ (2 * (t - 1) + 1) / 2 else 0) := by
  rw [laurentConv_cosRow]
  congr 1
  · by_cases h : t < 300
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · by_cases h : 1 ≤ t ∧ t < 301
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h,
        show 2 * t + 1 - 2 = 2 * (t - 1) + 1 by omega]
    · rw [ite_eq_right h]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- The product with `cos θ` on the window `300` at the even slot `2t`. -/
theorem laurentConv_cosRow_even (Ψ : ℕ → ℝ) (t : ℕ) :
    laurentConv 300 1 Ψ cosRow (2 * t) = (if t < 301 then Ψ (2 * t) / 2 else 0) +
      (if 1 ≤ t ∧ t < 302 then Ψ (2 * (t - 1)) / 2 else 0) := by
  rw [laurentConv_cosRow]
  congr 1
  · by_cases h : t < 301
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · by_cases h : 1 ≤ t ∧ t < 302
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h,
        show 2 * t - 2 = 2 * (t - 1) by omega]
    · rw [ite_eq_right h]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- The widening `laurentShift 300 1` at the odd slot `2t + 1`. -/
theorem laurentShift_one_odd (Ψ : ℕ → ℝ) (t : ℕ) :
    laurentShift 300 1 Ψ (2 * t + 1) = if t < 301 then Ψ (2 * t) else 0 := by
  unfold laurentShift
  by_cases h : t < 301
  · rw [ite_eq_left (by omega), ite_eq_left h, show 2 * t + 1 - 1 = 2 * t by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The widening `laurentShift 300 1` at the even slot `2t`. -/
theorem laurentShift_one_even (Ψ : ℕ → ℝ) (t : ℕ) :
    laurentShift 300 1 Ψ (2 * t) = if 1 ≤ t ∧ t < 301 then Ψ (2 * (t - 1) + 1) else 0 := by
  unfold laurentShift
  by_cases h : 1 ≤ t ∧ t < 301
  · rw [ite_eq_left (by omega), ite_eq_left h, show 2 * t - 1 = 2 * (t - 1) + 1 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-! ### The analytic profile series -/

/-- The analytic rows on the window `300` of the profile series `p` at `β`. -/
def profSeriesRow (β : ℝ) (p : ℕ) : ℕ → ℝ :=
  match p with
  | 0 => (Real.sin β * Real.cos β / 22) • profU refinedCandidate 0 β
  | 1 => (Real.cos β / 22) • profU refinedCandidate 1 β
  | 2 => (-(Real.cos β / 22)) • profDθ refinedCandidate 0 β
  | 3 => (Real.cos β / 22) • profU refinedCandidate 2 β
  | 4 => (Real.sin β * Real.cos β / 22) • profW refinedCandidate 0 β
  | 5 => (Real.sin β * Real.cos β / 22) • profW refinedCandidate 1 β
  | 6 => (Real.cos β / 22) • profDθ refinedCandidate 1 β
  | 7 => (Real.cos β / 22) • profU refinedCandidate 0 β
  | 8 => (Real.cos β / 22) • profQ refinedCandidate β
  | 9 => (Real.sin β * Real.cos β / 22) • profW refinedCandidate 2 β
  | _ => (Real.cos β / 22) • profDθ refinedCandidate 2 β

/-- The denominator `2 (2l + 2)(2l + 3)` of the swirl quotient is not zero. -/
private theorem pmu_ne (l : Fin 150) :
    (2 * ((2 * ((l : ℕ) : ℝ) + 2) * (2 * ((l : ℕ) : ℝ) + 3))) ≠ 0 := by
  positivity

section Profile

variable (β : ℝ) (u : ℕ)

/-- The exact profile series `0` is the analytic row `profSeriesRow β 0` at the slot
`2u`. -/
theorem profSeriesEx_row_zero :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 0 u =
      profSeriesRow β 0 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 0 = ([(resNodeConst 2 β, 0)], 0) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show resPar 11 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profU, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_eleven, h0]
  simp only [resNodeConst, profVelocityLaurent]
  ring

/-- The exact profile series `1` is the analytic row `profSeriesRow β 1` at the slot
`2u`. -/
theorem profSeriesEx_row_one :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 1 u =
      profSeriesRow β 1 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 1 = ([(resNodeConst 3 β, 2)], 2) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 13 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profU, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, h2, -⟩ := resProfStage_rows l β
  have hμ := pmu_ne l
  rw [resFamExact_coe_thirteen, h2]
  simp only [resNodeConst, profVelocityLaurent]
  field_simp

/-- The exact profile series `2` is the analytic row `profSeriesRow β 2` at the slot
`2u`. -/
theorem profSeriesEx_row_two :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 2 u =
      profSeriesRow β 2 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 2 = ([(-resNodeConst 3 β, 0)], 1) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 12 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profDθ, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_twelve, h0]
  simp only [resNodeConst, profDerivLaurent]
  ring

/-- The exact profile series `3` is the analytic row `profSeriesRow β 3` at the slot
`2u + 1`. -/
theorem profSeriesEx_row_three :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 3 u =
      profSeriesRow β 3 (2 * u + 1) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 3 = ([(resNodeConst 3 β, 4)], 4) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 15 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profU, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, h4, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_fifteen, h4]
  simp only [resNodeConst, profVelocityLaurent]
  ring

/-- The exact profile series `4` is the analytic row `profSeriesRow β 4` at the slot
`2u`. -/
theorem profSeriesEx_row_four :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 4 u =
      profSeriesRow β 4 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 4 =
      ([(resNodeConst 8 β, 1), (-resNodeConst 9 β, 0)], 0) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show resPar 11 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profW, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, h1, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_eleven, h0, h1]
  simp only [resNodeConst, profVelocityLaurent]
  ring

/-- The exact profile series `5` is the analytic row `profSeriesRow β 5` at the slot
`2u`. -/
theorem profSeriesEx_row_five :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 5 u =
      profSeriesRow β 5 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 5 =
      ([(resNodeConst 8 β, 3), (-resNodeConst 9 β, 2)], 2) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 13 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profW, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, h2, h3, -⟩ := resProfStage_rows l β
  have hμ := pmu_ne l
  rw [resFamExact_coe_thirteen, h2, h3]
  simp only [resNodeConst, profVelocityLaurent]
  field_simp
  ring

/-- The exact profile series `6` is the analytic row `profSeriesRow β 6` at the slot
`2u`. -/
theorem profSeriesEx_row_six :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 6 u =
      profSeriesRow β 6 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 6 = ([(resNodeConst 3 β, 2)], 3) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 14 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profDθ, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, h2, -⟩ := resProfStage_rows l β
  have hμ := pmu_ne l
  rw [resFamExact_coe_fourteen, h2]
  simp only [resNodeConst, profDerivLaurent]
  field_simp

/-- The exact profile series `7` is the analytic row `profSeriesRow β 7` at the slot
`2u`. -/
theorem profSeriesEx_row_seven :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 7 u =
      profSeriesRow β 7 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 7 = ([(resNodeConst 3 β, 0)], 0) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show resPar 11 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profU, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h0, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_eleven, h0]
  simp only [resNodeConst, profVelocityLaurent]
  ring

/-- The exact profile series `8` is the analytic row `profSeriesRow β 8` at the slot
`2u`. -/
theorem profSeriesEx_row_eight :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 8 u =
      profSeriesRow β 8 (2 * u) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 8 = ([(resNodeConst 3 β, 4)], 6) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 17 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profQ, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, h4, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_seventeen, h4]
  simp only [resNodeConst]
  ring

/-- The exact profile series `9` is the analytic row `profSeriesRow β 9` at the slot
`2u + 1`. -/
theorem profSeriesEx_row_nine :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 9 u =
      profSeriesRow β 9 (2 * u + 1) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 9 =
      ([(resNodeConst 8 β, 5), (-resNodeConst 9 β, 4)], 4) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 15 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profW, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, h4, h5⟩ := resProfStage_rows l β
  rw [resFamExact_coe_fifteen, h4, h5]
  simp only [resNodeConst, profVelocityLaurent]
  ring

/-- The exact profile series `10` is the analytic row `profSeriesRow β 10` at the slot
`2u + 1`. -/
theorem profSeriesEx_row_ten :
    profSeriesEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 10 u =
      profSeriesRow β 10 (2 * u + 1) := by
  have hp : profProgramEx (fun n ↦ resNodeConst n β) 10 = ([(resNodeConst 3 β, 4)], 5) := rfl
  rw [profSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.reduceAdd, show resPar 16 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [profSeriesRow, profDθ, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain ⟨-, -, -, -, h4, -⟩ := resProfStage_rows l β
  rw [resFamExact_coe_sixteen, h4]
  simp only [resNodeConst, profDerivLaurent]
  ring

end Profile

/-! ### The analytic profile combinations -/

/-- The analytic rows on the window `301` of the profile combinations `g` at `β`, half the
doubled combinations of `comboTerms`: the profile series widened by one coefficient or
multiplied by `cos θ`. -/
def comboRowEx (β : ℝ) (g : ℕ) : ℕ → ℝ :=
  match g with
  | 0 => laurentShift 300 1 (profSeriesRow β 0)
  | 1 => laurentShift 300 1 ((-1 : ℝ) • profSeriesRow β 1)
  | 2 => laurentShift 300 1 ((2 : ℝ) • profSeriesRow β 1 + profSeriesRow β 2)
  | 3 => laurentShift 300 1 ((2 : ℝ) • profSeriesRow β 3)
  | 4 => laurentShift 300 1 (profSeriesRow β 4)
  | 5 => laurentShift 300 1 (profSeriesRow β 1)
  | 6 => laurentShift 300 1 (profSeriesRow β 1 + profSeriesRow β 5)
  | 7 => laurentShift 300 1 (profSeriesRow β 6 + profSeriesRow β 7)
  | 8 => (-1 : ℝ) • laurentConv 300 1 (profSeriesRow β 3) cosRow
  | 9 => (-1 : ℝ) • laurentConv 300 1 (profSeriesRow β 8) cosRow
  | 10 => laurentShift 300 1 (profSeriesRow β 3 + profSeriesRow β 9)
  | 11 => laurentShift 300 1 (profSeriesRow β 10) + laurentConv 300 1 (profSeriesRow β 8) cosRow
  | 12 => laurentShift 300 1 (profSeriesRow β 7)
  | _ => laurentConv 300 1 (profSeriesRow β 1) cosRow

/-- The parity of the Laurent slots of the combination `g`: even for the odd combinations
(`302` coefficients), odd for the even ones (`301`). -/
def comboPar (g : ℕ) : ℕ := if gLen g = 302 then 0 else 1

section ComboUnfold

variable (β : ℝ)

/-- The analytic combination `0` in terms of the profile series. -/
theorem comboRowEx_zero : comboRowEx β 0 =
    laurentShift 300 1 (profSeriesRow β 0) := rfl

/-- The analytic combination `1` in terms of the profile series. -/
theorem comboRowEx_one : comboRowEx β 1 =
    laurentShift 300 1 ((-1 : ℝ) • profSeriesRow β 1) := rfl

/-- The analytic combination `2` in terms of the profile series. -/
theorem comboRowEx_two : comboRowEx β 2 =
    laurentShift 300 1 ((2 : ℝ) • profSeriesRow β 1 + profSeriesRow β 2) := rfl

/-- The analytic combination `3` in terms of the profile series. -/
theorem comboRowEx_three : comboRowEx β 3 =
    laurentShift 300 1 ((2 : ℝ) • profSeriesRow β 3) := rfl

/-- The analytic combination `4` in terms of the profile series. -/
theorem comboRowEx_four : comboRowEx β 4 =
    laurentShift 300 1 (profSeriesRow β 4) := rfl

/-- The analytic combination `5` in terms of the profile series. -/
theorem comboRowEx_five : comboRowEx β 5 =
    laurentShift 300 1 (profSeriesRow β 1) := rfl

/-- The analytic combination `6` in terms of the profile series. -/
theorem comboRowEx_six : comboRowEx β 6 =
    laurentShift 300 1 (profSeriesRow β 1 + profSeriesRow β 5) := rfl

/-- The analytic combination `7` in terms of the profile series. -/
theorem comboRowEx_seven : comboRowEx β 7 =
    laurentShift 300 1 (profSeriesRow β 6 + profSeriesRow β 7) := rfl

/-- The analytic combination `8` in terms of the profile series. -/
theorem comboRowEx_eight : comboRowEx β 8 =
    (-1 : ℝ) • laurentConv 300 1 (profSeriesRow β 3) cosRow := rfl

/-- The analytic combination `9` in terms of the profile series. -/
theorem comboRowEx_nine : comboRowEx β 9 =
    (-1 : ℝ) • laurentConv 300 1 (profSeriesRow β 8) cosRow := rfl

/-- The analytic combination `10` in terms of the profile series. -/
theorem comboRowEx_ten : comboRowEx β 10 =
    laurentShift 300 1 (profSeriesRow β 3 + profSeriesRow β 9) := rfl

/-- The analytic combination `11` in terms of the profile series. -/
theorem comboRowEx_eleven : comboRowEx β 11 =
    laurentShift 300 1 (profSeriesRow β 10) +
      laurentConv 300 1 (profSeriesRow β 8) cosRow := rfl

/-- The analytic combination `12` in terms of the profile series. -/
theorem comboRowEx_twelve : comboRowEx β 12 =
    laurentShift 300 1 (profSeriesRow β 7) := rfl

/-- The analytic combination `13` in terms of the profile series. -/
theorem comboRowEx_thirteen : comboRowEx β 13 =
    laurentConv 300 1 (profSeriesRow β 1) cosRow := rfl

end ComboUnfold

/-- The unshifted padded profile series is the series on its length. -/
private theorem pShift_zero (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p t : ℕ) :
    pShiftEx HA κ p 0 t = if t < pLen p then profSeriesEx HA κ p t else 0 := by
  simp [pShiftEx]

/-- The padded profile series shifted by one slot. -/
private theorem pShift_one (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p t : ℕ) :
    pShiftEx HA κ p 1 t = if 1 ≤ t ∧ t < 1 + pLen p then profSeriesEx HA κ p (t - 1) else 0 :=
  rfl

section Combo

variable (β : ℝ) (t : ℕ)

/-- The doubled exact combination `0` is twice the analytic row `comboRowEx β 0` at the
slot `2t + 1`. -/
theorem comboEx_row_zero :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 0 t =
      2 * comboRowEx β 0 (2 * t + 1) := by
  -- The row is rewritten, not left to `simp` (here and in the rows below): read by unfolding,
  -- the kernel compares the row with its expansion, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  rw [comboRowEx_zero]
  simp only [comboEx, show comboTerms 0 = [(2, 0, 0)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_zero, show pLen 0 = 301 from rfl,
    profSeriesEx_row_zero, laurentShift_one_odd, Int.cast_ofNat]

/-- The doubled exact combination `1` is twice the analytic row `comboRowEx β 1` at the
slot `2t + 1`. -/
theorem comboEx_row_one :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 1 t =
      2 * comboRowEx β 1 (2 * t + 1) := by
  rw [comboRowEx_one]
  simp only [comboEx, show comboTerms 1 = [(-2, 1, 0)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_zero, show pLen 1 = 301 from rfl,
    profSeriesEx_row_one, laurentShift_one_odd, Int.cast_neg, Int.cast_ofNat,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The doubled exact combination `2` is twice the analytic row `comboRowEx β 2` at the
slot `2t + 1`. -/
theorem comboEx_row_two :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 2 t =
      2 * comboRowEx β 2 (2 * t + 1) := by
  rw [comboRowEx_two]
  simp only [comboEx, show comboTerms 2 = [(4, 1, 0), (2, 2, 0)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero,
    show pLen 1 = 301 from rfl, show pLen 2 = 301 from rfl, profSeriesEx_row_one,
    profSeriesEx_row_two, laurentShift_one_odd, Int.cast_ofNat, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The doubled exact combination `3` is twice the analytic row `comboRowEx β 3` at the
slot `2t`. -/
theorem comboEx_row_three :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 3 t =
      2 * comboRowEx β 3 (2 * t) := by
  rw [comboRowEx_three]
  simp only [comboEx, show comboTerms 3 = [(4, 3, 1)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_one, show pLen 3 = 300 from rfl,
    Nat.reduceAdd, profSeriesEx_row_three, laurentShift_one_even, Int.cast_ofNat,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The doubled exact combination `4` is twice the analytic row `comboRowEx β 4` at the
slot `2t + 1`. -/
theorem comboEx_row_four :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 4 t =
      2 * comboRowEx β 4 (2 * t + 1) := by
  rw [comboRowEx_four]
  simp only [comboEx, show comboTerms 4 = [(2, 4, 0)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_zero, show pLen 4 = 301 from rfl,
    profSeriesEx_row_four, laurentShift_one_odd, Int.cast_ofNat]

/-- The doubled exact combination `5` is twice the analytic row `comboRowEx β 5` at the
slot `2t + 1`. -/
theorem comboEx_row_five :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 5 t =
      2 * comboRowEx β 5 (2 * t + 1) := by
  rw [comboRowEx_five]
  simp only [comboEx, show comboTerms 5 = [(2, 1, 0)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_zero, show pLen 1 = 301 from rfl,
    profSeriesEx_row_one, laurentShift_one_odd, Int.cast_ofNat]

/-- The doubled exact combination `6` is twice the analytic row `comboRowEx β 6` at the
slot `2t + 1`. -/
theorem comboEx_row_six :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 6 t =
      2 * comboRowEx β 6 (2 * t + 1) := by
  rw [comboRowEx_six]
  simp only [comboEx, show comboTerms 6 = [(2, 1, 0), (2, 5, 0)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero,
    show pLen 1 = 301 from rfl, show pLen 5 = 301 from rfl, profSeriesEx_row_one,
    profSeriesEx_row_five, laurentShift_one_odd, Int.cast_ofNat, Pi.add_apply]
  split_ifs <;> ring

/-- The doubled exact combination `7` is twice the analytic row `comboRowEx β 7` at the
slot `2t + 1`. -/
theorem comboEx_row_seven :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 7 t =
      2 * comboRowEx β 7 (2 * t + 1) := by
  rw [comboRowEx_seven]
  simp only [comboEx, show comboTerms 7 = [(2, 6, 0), (2, 7, 0)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero,
    show pLen 6 = 301 from rfl, show pLen 7 = 301 from rfl, profSeriesEx_row_six,
    profSeriesEx_row_seven, laurentShift_one_odd, Int.cast_ofNat, Pi.add_apply]
  split_ifs <;> ring

/-- The doubled exact combination `8` is twice the analytic row `comboRowEx β 8` at the
slot `2t + 1`. -/
theorem comboEx_row_eight :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 8 t =
      2 * comboRowEx β 8 (2 * t + 1) := by
  rw [comboRowEx_eight]
  simp only [comboEx, show comboTerms 8 = [(-1, 3, 0), (-1, 3, 1)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero, pShift_one,
    show pLen 3 = 300 from rfl, Nat.reduceAdd, profSeriesEx_row_three,
    laurentConv_cosRow_odd, Int.cast_neg, Int.cast_one, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The doubled exact combination `9` is twice the analytic row `comboRowEx β 9` at the
slot `2t`. -/
theorem comboEx_row_nine :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 9 t =
      2 * comboRowEx β 9 (2 * t) := by
  rw [comboRowEx_nine]
  simp only [comboEx, show comboTerms 9 = [(-1, 8, 0), (-1, 8, 1)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero, pShift_one,
    show pLen 8 = 301 from rfl, Nat.reduceAdd, profSeriesEx_row_eight,
    laurentConv_cosRow_even, Int.cast_neg, Int.cast_one, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The doubled exact combination `10` is twice the analytic row `comboRowEx β 10` at the
slot `2t`. -/
theorem comboEx_row_ten :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 10 t =
      2 * comboRowEx β 10 (2 * t) := by
  rw [comboRowEx_ten]
  simp only [comboEx, show comboTerms 10 = [(2, 3, 1), (2, 9, 1)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_one,
    show pLen 3 = 300 from rfl, show pLen 9 = 300 from rfl, Nat.reduceAdd,
    profSeriesEx_row_three, profSeriesEx_row_nine, laurentShift_one_even,
    Int.cast_ofNat, Pi.add_apply]
  split_ifs <;> ring

/-- The doubled exact combination `11` is twice the analytic row `comboRowEx β 11` at the
slot `2t`. -/
theorem comboEx_row_eleven :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 11 t =
      2 * comboRowEx β 11 (2 * t) := by
  rw [comboRowEx_eleven]
  simp only [comboEx, show comboTerms 11 = [(2, 10, 1), (1, 8, 0), (1, 8, 1)] from rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero, pShift_one,
    show pLen 10 = 300 from rfl, show pLen 8 = 301 from rfl, Nat.reduceAdd,
    profSeriesEx_row_ten, profSeriesEx_row_eight, laurentShift_one_even,
    laurentConv_cosRow_even, Int.cast_ofNat, Int.cast_one, Pi.add_apply]
  split_ifs <;> ring

/-- The doubled exact combination `12` is twice the analytic row `comboRowEx β 12` at the
slot `2t + 1`. -/
theorem comboEx_row_twelve :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 12 t =
      2 * comboRowEx β 12 (2 * t + 1) := by
  rw [comboRowEx_twelve]
  simp only [comboEx, show comboTerms 12 = [(2, 7, 0)] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pShift_zero, show pLen 7 = 301 from rfl,
    profSeriesEx_row_seven, laurentShift_one_odd, Int.cast_ofNat]

/-- The doubled exact combination `13` is twice the analytic row `comboRowEx β 13` at the
slot `2t`. -/
theorem comboEx_row_thirteen :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) 13 t =
      2 * comboRowEx β 13 (2 * t) := by
  rw [comboRowEx_thirteen]
  simp only [comboEx, show comboTerms 13 = [(1, 1, 0), (1, 1, 1)] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, pShift_zero, pShift_one,
    show pLen 1 = 301 from rfl, Nat.reduceAdd, profSeriesEx_row_one,
    laurentConv_cosRow_even, Int.cast_one]
  split_ifs <;> ring

/-- **The exact combinations are the analytic rows.** The doubled exact combination `g < 14`
of the kernel at the coefficient `t` is twice the slot `2t + comboPar g` of `comboRowEx β g`. -/
theorem comboEx_eq_comboRowEx {g : ℕ} (hg : g < 14) :
    comboEx (fun v l ↦ resProfStage v l β) (fun n ↦ resNodeConst n β) g t =
      2 * comboRowEx β g (2 * t + comboPar g) := by
  interval_cases g
  · exact comboEx_row_zero β t
  · exact comboEx_row_one β t
  · exact comboEx_row_two β t
  · exact comboEx_row_three β t
  · exact comboEx_row_four β t
  · exact comboEx_row_five β t
  · exact comboEx_row_six β t
  · exact comboEx_row_seven β t
  · exact comboEx_row_eight β t
  · exact comboEx_row_nine β t
  · exact comboEx_row_ten β t
  · exact comboEx_row_eleven β t
  · exact comboEx_row_twelve β t
  · exact comboEx_row_thirteen β t

end Combo

/-! ### The kernel scale -/

/-- The exact profile series is linear in the profile data. -/
theorem profSeriesEx_mul_left (c : ℝ) (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p u : ℕ) :
    profSeriesEx (fun v l ↦ c * HA v l) κ p u = c * profSeriesEx HA κ p u := by
  unfold profSeriesEx
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [List.map_congr_left (g := fun x ↦ c * (x.1 * HA x.2 l)) fun x _ ↦ by ring,
    List.sum_map_mul_left, mul_assoc]

/-- The exact combinations are linear in the profile data. -/
theorem comboEx_mul_left (c : ℝ) (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (g t : ℕ) :
    comboEx (fun v l ↦ c * HA v l) κ g t = c * comboEx HA κ g t := by
  unfold comboEx
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
  unfold pShiftEx
  split_ifs
  · rw [profSeriesEx_mul_left]; ring
  · ring

/-- **The combinations at the kernel scale.** With the profile data `2^4 resProfStage` (so that
the kernel combinations are `2^55` times `comboEx`), `comboEx / 2^5` is the analytic row. -/
theorem comboEx_scaled_eq (β : ℝ) {g : ℕ} (hg : g < 14) (t : ℕ) :
    comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l β) (fun n ↦ resNodeConst n β) g t / 2 ^ 5 =
      comboRowEx β g (2 * t + comboPar g) := by
  rw [comboEx_mul_left (2 ^ 4) (fun v l ↦ resProfStage v l β), comboEx_eq_comboRowEx β t hg]
  ring

/-! ### Support and parity of the combinations -/

/-- A shifted row vanishes beyond its window. -/
theorem laurentShift_eq_zero_of_lt {T d : ℕ} (φ : ℕ → ℝ) {i : ℕ} (hi : 2 * T + d < i) :
    laurentShift T d φ i = 0 := by
  unfold laurentShift
  rw [ite_eq_right (by omega)]

/-- The product with `cos θ` vanishes beyond the window `2T + 2`. -/
theorem laurentConv_cosRow_eq_zero_of_lt {T : ℕ} (Ψ : ℕ → ℝ) {i : ℕ} (hi : 2 * T + 2 < i) :
    laurentConv T 1 Ψ cosRow i = 0 := by
  rw [laurentConv_cosRow, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- The combinations vanish beyond the window `301`. -/
theorem comboRowEx_eq_zero_of_lt (β : ℝ) {g : ℕ} (hg : g < 14) {i : ℕ} (hi : 602 < i) :
    comboRowEx β g i = 0 := by
  have h1 : ∀ φ : ℕ → ℝ, laurentShift 300 1 φ i = 0 :=
    fun φ ↦ laurentShift_eq_zero_of_lt φ (by omega)
  have h2 : ∀ φ : ℕ → ℝ, laurentConv 300 1 φ cosRow i = 0 :=
    fun φ ↦ laurentConv_cosRow_eq_zero_of_lt φ (by omega)
  -- Each row is rewritten first, as in the rows above.
  interval_cases g <;>
    first
    | rw [comboRowEx_zero] | rw [comboRowEx_one] | rw [comboRowEx_two] | rw [comboRowEx_three]
    | rw [comboRowEx_four] | rw [comboRowEx_five] | rw [comboRowEx_six] | rw [comboRowEx_seven]
    | rw [comboRowEx_eight] | rw [comboRowEx_nine] | rw [comboRowEx_ten]
    | rw [comboRowEx_eleven] | rw [comboRowEx_twelve] | rw [comboRowEx_thirteen]
  all_goals simp only [h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]

end NavierStokes.Nonuniqueness.Determinant
