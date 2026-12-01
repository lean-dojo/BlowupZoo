/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeModel
public import NavierStokes.Nonuniqueness.Exact.Forcing.RowError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel for a list of fields with tables on the window `399` against the exact fields

## Motivation

When the flag of `wideNodeOut isSin D q μ row0 row1 fs ac gc wc` is `1`, two slots of the output
hold integers that stand for the pairing against `sin θ` of two fields `Q ψ - t` of the list at
the node. The raw residual columns of the odd family of Hou, Wang and Yang (arXiv:2509.25116v3,
(4.78), p. 43) are such fields, with tables on the window `399`, and they are paired with fields
`Q ψ̄_i` that have no table. How far is the number that the two slots stand for from the integral
of the exact fields, when the two fields have tables of different quality?

## The idea

The rows `w` of a field are trigonometric sums in `θ`. For two-sided entry rows the cosine sum
of the cosine part plus the sine sum of the sine part of a component is the product
`∑_I P_iI ψ_I` itself (`Forcing.trigSum_forcingReal_add`), and the table of `799` slots is
subtracted slot by slot. So the argument of `Forcing/RowError.lean` applies with the table sum
on the window `399` (`wideTableTrig`) in the place of the sum on the window `300`:

* the rounded row `w` is within `799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`,
  `T` the field of the table (`abs_wTrig_wideCoeff_sub_forcingSum_le`), and then within
  `tableRowErr` of the exact `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`
  (`abs_sub_tableTarget_le_of_abs_sub_forcingSum_le`);
* the rows `w` are within `1 + 3 Dp γ + 642 Dt` units of their reflections when the field rows
  are within `Dp` units and the table rows within `Dt` units of theirs
  (`abs_wideCoeff_reflect_le`): the constant `642` bounds `√(2π) 2 ^ 8` and does not depend on
  the number of slots of the table;
* the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the two slots of a pair is within the rounding
  `tableRoundErr` of the pairing of the fields of the rows `w` (level 8's
  `abs_tablePair_sub_integral_le`, which takes any rows).

The Cauchy-Schwarz inequality of the pairing against `sin θ` then compares the pairing of the
rows with the pairing of the targets. Each field has its own table, so each has its own
pointwise error: `ρa` for the field `a` and `ρb` for the field `b`. The error of one field
multiplies the size of the other: the bound is
`rE + √6 (ρb √(K_aa + rE) + ρa √(K_bb + rE)) + 6 ρa ρb`, with the diagonal values `K_cc` of the
same output. For a column with a table against a field `Q ψ̄_i` without one, the error of the
table multiplies the size of `Q ψ̄_i`.

## Main results

* `wideTableTrig`, `wideTableTrig_tableShift`, `wideTableTrig_zero` (scope: all tables): the
  field of a table on the window `399`; level 8's `tableTrig` is the case of a table of `601`
  slots moved up by `99`.
* `abs_wideCoeff_sub_le`, `abs_wTrig_wideCoeff_sub_forcingSum_le`, `abs_wideCoeff_reflect_le`
  (scope: all type assignments `isSin`, all coefficient rows; two-sided entry rows for the last
  two): the rounding of the rows `w`, the rows against the field and the table, and the
  reflections of the rows.
* `abs_sub_tableTarget_le_of_abs_sub_forcingSum_le` (scope: all numbers `W`, `T` and all rows):
  from the rows to the target `tableTarget`, for any number `W` near `∑_I P_iI ψ_I - √(2π) T`.
* `abs_widePairValue_sub_sinForm_le`, `abs_wTrig_wideCoeff_sub_target_le_of_flag` (scope: all
  `isSin`, all sector data with `NodeInputs`, all lists of fields of the sector, all tables of
  `799` slots, all caps): at a node with flag `1`, the value of a pair against the pairing of
  the rows of the kernel, and the rows of a field against their target.
* `wideNodeOut_cs` (same scope): the value of the pair `a ≤ b` is within
  `rE + √6 (ρb √(K_aa + rE) + ρa √(K_bb + rE)) + 6 ρa ρb` of `∫₀^π ∑_i X^a_i X^b_i sin θ dθ`,
  and `K_aa + rE`, `K_bb + rE` are nonnegative.
* The `example`s at the end: three statements of `Forcing/RowError.lean` are the statements
  here at the table `tableShift tc`, and a fourth follows from the general lemma here.

## Relations

The slots are read by `wideNodeOut_pair` and `wideNodeOut_bounds` (`OddBall/NodeModel.lean`).
Uses, as they are, `entrySum`, `forcingSum`, `forcingReal`, `trigSum_forcingReal_add`,
`abs_forcingReal_reflect_le`, `abs_entrySum_le_of_sum`, `sum_abs_rows_real`,
`sum_abs_field_real`, `sum_abs_entry_real` (`Exact/Forcing/RowError.lean`) and level 8's
`trigSum`, `abs_trigSum_le_sum_abs` (`Ball/QGram/TrigVectors.lean`), `wReal`, `wTrig`,
`continuous_wTrig`, `tableRoundErr`, `abs_tablePair_sub_integral_le` (`TableRounding.lean`),
`trigSum_sub_sub_mul`, `trigSum_tableShift`, `abs_sqrtTwoPiFixed_sub_le`,
`sqrtTwoPiFixed_div_le`, `abs_tableShift_reflect_le`, `tableTarget`, `continuous_tableTarget`,
`tableRowErr` (`TableFieldError.lean`), `abs_sum_mul_sub_sum_le` (`NodeFieldError.lean`),
`abs_zShift_scaled_sub_le` (`NodeRounding.lean`), `sum_abs_fieldTrig_le` (`NodeChain.lean`),
`sinForm`, `sinForm_self_nonneg` (`TableCS.lean`), `tabPairValue`,
`abs_sub_sinForm_le_of_approx` (`TableNodeCS.lean`). Stated again for a table of `799` slots:
`Forcing.abs_rowCoeff_sub_le`,
`abs_wTrig_sub_forcingSum_le`, `abs_rowCoeff_reflect_le`, `abs_wTrig_sub_target_le`,
`abs_pairValue_sub_sinForm_le`, `abs_wTrig_sub_target_le_of_flag` and `nodeOut_cs`
(`Forcing/RowError.lean`). `Forcing.nodeOut_cs` has one error `ρ` for both fields and no
statement on `K_bb`; the statement on `K_bb` there is `nodeOut_cs_table_diag`
(`Forcing/CrossRule.lean`). The bound of a value from the cap of the rows, which the radial
rule of `Forcing/BallPairRule.lean` asks for, is `abs_widePairValue_le_of_flag`
(`OddBall/NodeBound.lean`).

## What stays open

The hypotheses on the rows are not discharged here: that the entry rows are two-sided and within
`εQ` of twice the exact entries, that the field rows are within `εψ` of the exact fields and
within `Dp` units of their reflections, that the table rows are within `εta`, `εtb` of the exact
tables and within `Dt` units of their reflections. The bound of a value by the coefficient sums
of the rows, without square roots (`Forcing.abs_pairValue_sub_le`), is not stated for the
window `399`. `abs_sub_tableTarget_le_of_abs_sub_forcingSum_le` does not mention the rows of
the kernel or the table; `Forcing/RowError.lean`, which repeats its steps, is not edited here.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {isSin : Fin 6 → Bool}

/-! ### The table on the line -/

/-- Component `i` of the field of a table on the window `399`: the cosine sum of its cosine row
plus the sine sum of its sine row (`799` slots each on the grid `2 ^ (-48)`, the frequency `0`
at the slot `399`). -/
def wideTableTrig (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) : ℝ :=
  trigSum 399 (fun q ↦ (tc i false q : ℝ) / 2 ^ 48) false θ +
    trigSum 399 (fun q ↦ (tc i true q : ℝ) / 2 ^ 48) true θ

/-- The field of a table of `601` slots moved up by `99` slots is the field `tableTrig` of the
table. So level 8's `tableTrig` is `wideTableTrig` for a table that vanishes off the slots `99`
to `699`. -/
theorem wideTableTrig_tableShift (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    wideTableTrig (tableShift tc) i θ = tableTrig tc i θ := by
  unfold wideTableTrig tableTrig
  rw [trigSum_tableShift, trigSum_tableShift]

/-- The field of the zero table on the window `399` is zero. -/
theorem wideTableTrig_zero (i : Fin 3) (θ : ℝ) : wideTableTrig (fun _ _ _ ↦ 0) i θ = 0 := by
  unfold wideTableTrig trigSum
  simp

/-! ### The rows `w` -/

/-- Rounding the rows `w` against a table on the window `399` from `2 ^ (-108)` to `2 ^ (-56)`
moves a slot by at most `2 ^ (-57)`, for all coefficients. -/
theorem abs_wideCoeff_sub_le (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |wReal (wideCoeff isSin Qc pc tc) i τ x - (forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tc i τ x : ℝ) / 2 ^ 48))| ≤ 1 / 2 ^ 57 := by
  have h := abs_zShift_scaled_sub_le 52 56 108 57 (by norm_num) rfl rfl
    (forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tc i τ x)
  have e : forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tc i τ x : ℝ) / 2 ^ 48) =
      ((forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tc i τ x : ℤ) : ℝ) /
        2 ^ 108 := by
    unfold forcingReal
    push_cast
    ring
  rw [e]
  unfold wReal wideCoeff
  rw [ite_eq_left hx]
  exact h

/-- **The rows `w` against the field and the table on the window `399`.** For two-sided entry
rows of the types `isSin`, component `i` of the field of the rows `w` is within
`799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`, where `T` is the field of the
table. `Forcing.abs_wTrig_sub_forcingSum_le` is the case of a table that vanishes off the slots
`99` to `699`. -/
theorem abs_wTrig_wideCoeff_sub_forcingSum_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    |wTrig (wideCoeff isSin Qc pc tc) i θ -
        (forcingSum isSin Qc pc i θ - √(2 * π) * wideTableTrig tc i θ)| ≤
      799 / 2 ^ 56 + |wideTableTrig tc i θ| / 2 ^ 60 := by
  set d : Bool → ℕ → ℝ := fun τ x ↦ wReal (wideCoeff isSin Qc pc tc) i τ x -
    (forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tc i τ x : ℝ) / 2 ^ 48)) with hd
  have hw : ∀ τ, trigSum 399 (wReal (wideCoeff isSin Qc pc tc) i τ) τ θ =
      trigSum 399 (d τ) τ θ +
        (trigSum 399 (forcingReal isSin Qc pc i τ) τ θ - (sqrtTwoPiFixed : ℝ) / 2 ^ 60 *
          trigSum 399 (fun q ↦ (tc i τ q : ℝ) / 2 ^ 48) τ θ) := fun τ ↦ by
    rw [hd, trigSum_sub_sub_mul]
    ring
  have hdτ : ∀ τ, |trigSum 399 (d τ) τ θ| ≤ 799 / 2 ^ 57 := fun τ ↦ by
    refine (abs_trigSum_le_sum_abs _ _ _ _).trans ?_
    calc _ ≤ ∑ _x ∈ range (2 * 399 + 1), (1 / 2 ^ 57 : ℝ) := sum_le_sum fun x hx ↦
          abs_wideCoeff_sub_le (isSin := isSin) Qc pc tc i τ (by simpa using hx)
      _ = 799 / 2 ^ 57 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          norm_num
  have hT := mul_le_mul_of_nonneg_right abs_sqrtTwoPiFixed_sub_le
    (abs_nonneg (wideTableTrig tc i θ))
  rw [← abs_mul] at hT
  have e : wTrig (wideCoeff isSin Qc pc tc) i θ -
        (forcingSum isSin Qc pc i θ - √(2 * π) * wideTableTrig tc i θ) =
      trigSum 399 (d false) false θ + trigSum 399 (d true) true θ -
        ((sqrtTwoPiFixed : ℝ) / 2 ^ 60 - √(2 * π)) * wideTableTrig tc i θ := by
    rw [← trigSum_forcingReal_add hQ, wTrig, hw, hw, wideTableTrig]
    ring
  rw [e]
  have h0 := hdτ false
  have h1 := hdτ true
  rw [abs_le] at h0 h1 hT ⊢
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hT.1, hT.2]

/-! ### The reflections of the rows `w` -/

/-- **The reflections of the rows `w` against a table on the window `399`.** For two-sided
entry rows with `∑ |P_s| ≤ γ 2 ^ 52`, field rows within `Dp` units of their reflections and
table rows of `799` slots within `Dt` units of theirs, the rows `w` are within
`1 + 3 Dp γ + 642 Dt` units of their reflections. `Forcing.abs_rowCoeff_reflect_le` is the case
of a table that vanishes off the slots `99` to `699`. -/
theorem abs_wideCoeff_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {tc : Fin 3 → Bool → ℕ → ℤ} {γ Dp Dt : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ x < 199, |(pc I x : ℝ) -
      (if compIsSin I then -(pc I (198 - x) : ℝ) else (pc I (198 - x) : ℝ))| ≤ Dp)
    (ht : ∀ i τ, ∀ x < 799, |(tc i τ x : ℝ) -
      (if τ then -(tc i τ (798 - x) : ℝ) else (tc i τ (798 - x) : ℝ))| ≤ Dt)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |(wideCoeff isSin Qc pc tc i τ x : ℝ) -
      (if τ then -(wideCoeff isSin Qc pc tc i τ (798 - x) : ℝ)
        else (wideCoeff isSin Qc pc tc i τ (798 - x) : ℝ))| ≤ 1 + 3 * Dp * γ + 642 * Dt := by
  have hD : 0 ≤ Dt := (abs_nonneg _).trans (ht 0 false 0 (by norm_num))
  have hq := abs_forcingReal_reflect_le hQ hγ hp i τ hx
  have hs := ht i τ x hx
  have h1 := abs_wideCoeff_sub_le (isSin := isSin) Qc pc tc i τ hx
  have h2 := abs_wideCoeff_sub_le (isSin := isSin) Qc pc tc i τ (by omega : 798 - x < 799)
  have hS : (0 : ℝ) ≤ (sqrtTwoPiFixed : ℝ) / 2 ^ 60 := by unfold sqrtTwoPiFixed; norm_num
  have hs' := mul_le_mul_of_nonneg_left hs hS
  rw [← abs_of_nonneg hS, ← abs_mul, abs_of_nonneg hS] at hs'
  have hSD : (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * Dt / 2 ^ 48 ≤ 642 / 2 ^ 56 * Dt := by
    have := mul_le_mul_of_nonneg_right sqrtTwoPiFixed_div_le hD
    calc _ = (sqrtTwoPiFixed : ℝ) / 2 ^ 60 / 2 ^ 48 * Dt := by ring
      _ ≤ _ := this
  have key : |wReal (wideCoeff isSin Qc pc tc) i τ x -
      (if τ then -wReal (wideCoeff isSin Qc pc tc) i τ (798 - x)
        else wReal (wideCoeff isSin Qc pc tc) i τ (798 - x))| ≤
      (1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56 := by
    unfold forcingReal at hq h1 h2
    cases τ
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
    · simp only [↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
  have e : (wideCoeff isSin Qc pc tc i τ x : ℝ) -
      (if τ then -(wideCoeff isSin Qc pc tc i τ (798 - x) : ℝ)
        else (wideCoeff isSin Qc pc tc i τ (798 - x) : ℝ)) =
      2 ^ 56 * (wReal (wideCoeff isSin Qc pc tc) i τ x -
        (if τ then -wReal (wideCoeff isSin Qc pc tc) i τ (798 - x)
          else wReal (wideCoeff isSin Qc pc tc) i τ (798 - x))) := by
    unfold wReal
    split_ifs <;> field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  calc _ ≤ 2 ^ 56 * ((1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-! ### From the rows to the target -/

/-- **From the field and the table to the exact field and table.** Let `W` be a number within
`799 / 2 ^ 56 + |T| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T` at the angle `θ`. If the entry rows
are within `εQ` of twice the exact entries `E`, the field rows within `εψ` of `cψ` times the
exact field `f`, the number `T` within `εt` of the exact table `t_i`, and `α` bounds
`∑_I |ψ_I|`, `γ` bounds `|P_s|`, `τ` bounds `|t_i|`, then `W` is within
`tableRowErr εQ εψ εt α γ τ` of `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. Nothing is asked of where
`W` and `T` come from: `Forcing.abs_wTrig_sub_target_le` is the case of the rows of a table of
`601` slots and of its field `tableTrig`. -/
theorem abs_sub_tableTarget_le_of_abs_sub_forcingSum_le {Qc : Fin 6 → ℕ → ℤ}
    {pc : Fin 3 → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ} {t : Fin 3 → ℝ → ℝ}
    {cψ εQ εψ εt α γ τ θ W T : ℝ} {i : Fin 3}
    (hW : |W - (forcingSum isSin Qc pc i θ - √(2 * π) * T)| ≤ 799 / 2 ^ 56 + |T| / 2 ^ 60)
    (hE : ∀ s, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hf : ∀ I, |fieldTrig pc I θ - cψ * f θ I| ≤ εψ)
    (hα : ∑ I, |fieldTrig pc I θ| ≤ α) (hγ : ∀ s, |entrySum isSin Qc s θ| ≤ γ)
    (ht : |T - t i θ| ≤ εt) (hτ : |t i θ| ≤ τ) :
    |W - tableTarget E cψ f t i θ| ≤ tableRowErr εQ εψ εt α γ τ := by
  have hT : |T| ≤ τ + εt := by
    have := abs_sub_abs_le_abs_sub T (t i θ)
    linarith [ht, hτ]
  have h1' : |T| / 2 ^ 60 ≤ (τ + εt) / 2 ^ 60 :=
    div_le_div_of_nonneg_right hT (by positivity)
  have h2 := abs_sum_mul_sub_sum_le (P := fun I ↦ entrySum isSin Qc (compensationSlot i I) θ)
    (E := fun I ↦ E (compensationSlot i I) θ) (X := fun I ↦ fieldTrig pc I θ)
    (f := fun I ↦ f θ I) (fun I ↦ hE _) hf hα (fun I ↦ hγ _)
  have e2 : ∑ I : Fin 3, 2 * E (compensationSlot i I) θ * (cψ * f θ I) =
      2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e2] at h2
  have h3 : |√(2 * π) * T - √(2 * π) * t i θ| ≤ √(2 * π) * εt := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
  have e : W - tableTarget E cψ f t i θ =
      (W - (forcingSum isSin Qc pc i θ - √(2 * π) * T)) +
        (∑ I, entrySum isSin Qc (compensationSlot i I) θ * fieldTrig pc I θ -
          2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j) -
        (√(2 * π) * T - √(2 * π) * t i θ) := by
    unfold tableTarget forcingSum
    ring
  rw [e]
  unfold tableRowErr
  rw [abs_le] at hW h2 h3 ⊢
  constructor <;> linarith [hW.1, hW.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The node -/

section Node

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
  {fs : List (ℕ × TableRows)} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}

/-- **The value of a pair against the pairing of the rows of the kernel.** At a node whose flag
is `1`, for a moment row within half a unit of the exact moments and two-sided entry rows of the
types `isSin`, the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the slots of the pair `a ≤ b` of
the list is within `tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` of `∫₀^π ∑_i W^a_i W^b_i sin θ dθ`,
where `W^c` is the field of the rows `w` of the entry `c`. Here `γ` and `ω` are any reals with
`gc ≤ γ 2 ^ 52` and `wc ≤ ω 2 ^ 56`, and `Dp`, `Dt` bound the distances of the field rows and of
the `799` slots of the table rows of `b` to their reflections. -/
theorem abs_widePairValue_sub_sinForm_le
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1)
    {γ ω Dp Dt : ℝ} (hgc : (gc : ℝ) ≤ γ * 2 ^ 52) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {a b : ℕ} (ha : a < fs.length) (hb : b < fs.length) (hab : a ≤ b)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ))| ≤ Dp)
    (htb : ∀ i τ, ∀ x < 799, |(tcOf b i τ x : ℝ) -
      (if τ then -(tcOf b i τ (798 - x) : ℝ) else (tcOf b i τ (798 - x) : ℝ))| ≤ Dt) :
    |tabPairValue fs.length (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) a b -
        sinForm
          (wTrig (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'ha).1)
            (tcOf a)))
          (wTrig (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1)
            (tcOf b)))| ≤
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  obtain ⟨hR, hP⟩ := wideNodeOut_pair hin hfs htab htfit htsupp hflag ha hb hab
  obtain ⟨-, -, hγZ, -, hwZ⟩ := wideNodeOut_bounds hin hfs htab htfit htsupp hflag
  have hγR : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52 := fun s ↦
    sum_abs_entry_real (hγZ s) hgc
  unfold tabPairValue sinForm
  rw [hR, hP]
  exact abs_tablePair_sub_integral_le hμ
    (fun i τ ↦ wideCoeff_eq_zero_of_le (isSin := isSin) Qc _ _ i τ le_rfl)
    (sum_abs_rows_real (hwZ a ha) hwc) (sum_abs_rows_real (hwZ b hb) hwc)
    fun i τ x hx ↦ abs_wideCoeff_reflect_le hQ hγR hpb htb i τ hx

/-- **The rows of a field at a node against their target.** At a node whose flag is `1`, if at
the angle `θ` the entry rows are within `εQ` of twice the exact entries `E`, the rows of the
mode field of the entry `k` of the list within `εψ` of `cψ` times the exact field `f`, and the
field of its table within `εt` of the exact table `t`, bounded by `τ`, then component `i` of the
field of its rows `w` is within `tableRowErr εQ εψ εt α γ τ` of
`X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. Here `α` and `γ` are any reals with `ac ≤ α 2 ^ 56` and
`gc ≤ γ 2 ^ 52`. -/
theorem abs_wTrig_wideCoeff_sub_target_le_of_flag
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1)
    {α γ : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    {k : ℕ} (hk : k < fs.length) {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ}
    {t : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt τ θ : ℝ}
    (hE : ∀ s, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hf : ∀ I, |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) I θ -
      cψ * f θ I| ≤ εψ)
    (ht : ∀ i, |wideTableTrig (tcOf k) i θ - t i θ| ≤ εt) (hτ : ∀ i, |t i θ| ≤ τ)
    (i : Fin 3) :
    |wTrig (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k)) i θ -
        tableTarget E cψ f t i θ| ≤ tableRowErr εQ εψ εt α γ τ := by
  obtain ⟨-, -, hγZ, hαZ, -⟩ := wideNodeOut_bounds hin hfs htab htfit htsupp hflag
  exact abs_sub_tableTarget_le_of_abs_sub_forcingSum_le
    (abs_wTrig_wideCoeff_sub_forcingSum_le hQ
      (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k) i θ) hE hf
    (sum_abs_fieldTrig_le (sum_abs_field_real (hαZ k hk) hac) θ)
    (fun s ↦ abs_entrySum_le_of_sum (fun s ↦ sum_abs_entry_real (hγZ s) hgc) s θ) (ht i) (hτ i)

/-- **The kernel for a list of fields at a node, by Cauchy-Schwarz.** Let the inputs of the node
satisfy `NodeInputs`, let every entry of the list `fs` name a mode field of the sector with a
table of `799` slots of coefficients `tcOf k`, let the flag of `wideNodeOut` be `1`, let the
moment row be within half a unit of the exact moments and the entry rows two-sided of the types
`isSin`. Let `a ≤ b` be two places of the list. Let on `[0, π]` the entry rows be within `εQ` of
twice the exact entries `E`, the rows of the two mode fields within `εψ` of `cψ` times the exact
fields `fa`, `fb`, and the fields of the two tables within `εta`, `εtb` of the exact tables
`ta`, `tb`, bounded by `τa`, `τb`. Let the field rows and the table rows of both entries be
within `Dp` and `Dt` units of their reflections. Then the value of the pair is within
`rE + √6 (ρb √(K_aa + rE) + ρa √(K_bb + rE)) + 6 ρa ρb` of `∫₀^π ∑_i X^a_i X^b_i sin θ dθ`,
`X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`, and `K_aa + rE` and `K_bb + rE` are nonnegative. Here
`K_aa`, `K_bb` are the diagonal values of the same output,
`ρa = tableRowErr εQ εψ εta α γ τa` and `ρb = tableRowErr εQ εψ εtb α γ τb` the pointwise errors
of the rows of the two entries, and `rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` the rounding
of the pairings, for any reals `α`, `γ`, `ω` with `ac ≤ α 2 ^ 56`, `gc ≤ γ 2 ^ 52`,
`wc ≤ ω 2 ^ 56`. The error of the rows of one entry multiplies the size of the other entry:
against a field without a table, the error of a table multiplies the size of that field and
not the size of its own column. -/
theorem wideNodeOut_cs
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1)
    {α γ ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    (hwc : (wc : ℝ) ≤ ω * 2 ^ 56) {a b : ℕ} (hab : a ≤ b) (hb : b < fs.length)
    {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ} {ta tb : Fin 3 → ℝ → ℝ}
    {cψ εQ εψ εta εtb τa τb Dp Dt : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1) I θ -
        cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1) I θ - cψ * fb θ I| ≤ εψ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |wideTableTrig (tcOf a) i θ - ta i θ| ≤ εta)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |wideTableTrig (tcOf b) i θ - tb i θ| ≤ εtb)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hpa : ∀ I, ∀ x < 199,
      |(psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1 I x : ℝ) -
        (if compIsSin I then
          -(psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1 I (198 - x) : ℝ)
        else
          (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1 I (198 - x) : ℝ))| ≤
        Dp)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ))| ≤ Dp)
    (htca : ∀ i τ', ∀ x < 799, |(tcOf a i τ' x : ℝ) -
      (if τ' then -(tcOf a i τ' (798 - x) : ℝ) else (tcOf a i τ' (798 - x) : ℝ))| ≤ Dt)
    (htcb : ∀ i τ', ∀ x < 799, |(tcOf b i τ' x : ℝ) -
      (if τ' then -(tcOf b i τ' (798 - x) : ℝ) else (tcOf b i τ' (798 - x) : ℝ))| ≤ Dt) :
    let out := wideNodeOut isSin D q μ row0 row1 fs ac gc wc
    let rE := tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt)
    let ρa := tableRowErr εQ εψ εta α γ τa
    let ρb := tableRowErr εQ εψ εtb α γ τb
    |tabPairValue fs.length out a b -
        sinForm (tableTarget E cψ fa ta) (tableTarget E cψ fb tb)| ≤
      rE + √6 * (ρb * √(tabPairValue fs.length out a a + rE) +
        ρa * √(tabPairValue fs.length out b b + rE)) + 6 * ρa * ρb ∧
      0 ≤ tabPairValue fs.length out a a + rE ∧ 0 ≤ tabPairValue fs.length out b b + rE := by
  intro out rE ρa ρb
  have hab' := abs_widePairValue_sub_sinForm_le hin hμ hQ hfs htab htfit htsupp hflag hgc hwc
    (hab.trans_lt hb) hb hab hpb htcb
  have haa := abs_widePairValue_sub_sinForm_le hin hμ hQ hfs htab htfit htsupp hflag hgc hwc
    (hab.trans_lt hb) (hab.trans_lt hb) (le_refl a) hpa htca
  have hbb := abs_widePairValue_sub_sinForm_le hin hμ hQ hfs htab htfit htsupp hflag hgc hwc
    hb hb (le_refl b) hpb htcb
  have hWa : ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (wideCoeff isSin Qc
          (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1) (tcOf a)) i θ -
        tableTarget E cψ fa ta i θ| ≤ tableRowErr εQ εψ εta α γ τa := fun i θ hθ ↦
    abs_wTrig_wideCoeff_sub_target_le_of_flag hin hQ hfs htab htfit htsupp hflag hac hgc
      (hab.trans_lt hb) (fun s ↦ hE s θ hθ) (fun I ↦ hfa I θ hθ) (fun i ↦ hta i θ hθ)
      (fun i ↦ hτa i θ hθ) i
  have hWb : ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (wideCoeff isSin Qc
          (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1) (tcOf b)) i θ -
        tableTarget E cψ fb tb i θ| ≤ tableRowErr εQ εψ εtb α γ τb := fun i θ hθ ↦
    abs_wTrig_wideCoeff_sub_target_le_of_flag hin hQ hfs htab htfit htsupp hflag hac hgc
      hb (fun s ↦ hE s θ hθ) (fun I ↦ hfb I θ hθ) (fun i ↦ htb i θ hθ)
      (fun i ↦ hτb i θ hθ) i
  have h := abs_sub_sinForm_le_of_approx
    (continuous_wTrig (wideCoeff isSin Qc
      (psiModel D row0 row1 cwOf A0Of A1Of (fs[a]'(hab.trans_lt hb)).1) (tcOf a)))
    (continuous_wTrig (wideCoeff isSin Qc
      (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1) (tcOf b)))
    (continuous_tableTarget hEc hfac htac cψ) (continuous_tableTarget hEc hfbc htbc cψ)
    hab' haa hbb hWa hWb
  have hnn : ∀ {K S r : ℝ}, |K - S| ≤ r → 0 ≤ S → 0 ≤ K + r := fun hKS hS ↦ by
    linarith [(abs_le.mp hKS).1]
  exact ⟨h, hnn haa (sinForm_self_nonneg _), hnn hbb (sinForm_self_nonneg _)⟩

end Node

/-! ### The table of `601` slots moved up by `99` is a case

`Forcing.rowCoeff isSin Qc pc tc` is `wideCoeff isSin Qc pc (tableShift tc)`
(`rowCoeff_eq_wideCoeff`), and the field of the moved table is the field of the table
(`wideTableTrig_tableShift`). Each `example` below has the statement of a theorem of
`Forcing/RowError.lean` as its type, `type_of% @a`, so Lean reads the statement from that file,
and its proof is the statement here at the table `tableShift tc`, or the general lemma here. -/

/-- `Forcing.abs_rowCoeff_sub_le` is `abs_wideCoeff_sub_le` at the table `tableShift tc`. -/
example : type_of% @abs_rowCoeff_sub_le := by
  intro isSin Qc pc tc i τ x hx
  exact abs_wideCoeff_sub_le (isSin := isSin) Qc pc (tableShift tc) i τ hx

/-- `Forcing.abs_wTrig_sub_forcingSum_le` is `abs_wTrig_wideCoeff_sub_forcingSum_le` at the
table `tableShift tc`. -/
example : type_of% @abs_wTrig_sub_forcingSum_le := by
  intro isSin Qc hQ pc tc i θ
  rw [← wideTableTrig_tableShift]
  exact abs_wTrig_wideCoeff_sub_forcingSum_le hQ pc (tableShift tc) i θ

/-- `Forcing.abs_rowCoeff_reflect_le` is `abs_wideCoeff_reflect_le` at the table
`tableShift tc`, whose reflections are those of the table (level 8's
`abs_tableShift_reflect_le`). -/
example : type_of% @abs_rowCoeff_reflect_le := by
  intro isSin Qc hQ pc tc γ Dp Dt hγ hp ht i τ x hx
  exact abs_wideCoeff_reflect_le (tc := tableShift tc) hQ hγ hp
    (fun i τ _ hx ↦ abs_tableShift_reflect_le ht i τ hx) i τ hx

/-- `Forcing.abs_wTrig_sub_target_le` follows from
`abs_sub_tableTarget_le_of_abs_sub_forcingSum_le` and `Forcing.abs_wTrig_sub_forcingSum_le`. -/
example : type_of% @abs_wTrig_sub_target_le := by
  intro isSin Qc hQ pc tc E f t cψ εQ εψ εt α γ τ θ hE hf hα hγ ht hτ i
  exact abs_sub_tableTarget_le_of_abs_sub_forcingSum_le
    (abs_wTrig_sub_forcingSum_le hQ pc tc i θ) hE hf hα hγ (ht i) (hτ i)

end NavierStokes.Nonuniqueness.Exact.OddBall
