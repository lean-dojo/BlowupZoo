/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentChecks
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Pointwise
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassNodeValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowCover

/-!
# The pointwise bound of the combined even fields

On the quadrant `0 ≤ β, θ ≤ π/2` the sum of the squared tables of `cos β` times the velocities
of the combined fields is at most `supMN / 2^40`, given the moment checks and the row checks
(`sum_sq_supTables_le`): the rows `supPos r` cover the quadrant by cells whose error is
`rowCellError` with the moment bounds `supA`, `supC`; at the vertices the row checks bound the
values of the velocity tables, the words of `cos β` bound the factor `cos β`, and
`supBudgetCheck` compares the result with the budget of every cell. The tables are even or odd
in `θ` about `π/2`, so the bound holds for `0 < θ < π` (`sum_sq_combined_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open MeasureTheory Finset Set PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass NavierStokes.SpectralProfile
open SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The error of the factor rows -/

private theorem betaWeight_nonneg (βk : Bool) (m : ℕ) : 0 ≤ betaWeight βk m := by
  unfold betaWeight
  rcases βk <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity

private theorem abs_div_scale_le {s : ℤ} {κ l : ℕ} (hs : s.natAbs ≤ 19 * (2 ^ 43 * 2 ^ 44)) :
    |(s : ℝ) / (angularScale κ l * 2 ^ (36 + 40))| ≤ 19 * 2 ^ 11 := by
  have h1 := one_le_angularScale κ l
  have hs' : |(s : ℝ)| ≤ 19 * (2 ^ 43 * 2 ^ 44) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hs
  have hd : (0 : ℝ) < angularScale κ l * 2 ^ (36 + 40) := mul_pos (by linarith) (by positivity)
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc |(s : ℝ)| ≤ 19 * (2 ^ 43 * 2 ^ 44) := hs'
    _ = 19 * 2 ^ 11 * (1 * 2 ^ (36 + 40)) := by norm_num
    _ ≤ 19 * 2 ^ 11 * (angularScale κ l * 2 ^ (36 + 40)) := by gcongr

/-- Each velocity component of every combined even field has weighted coefficient sum at most
`2^31`. -/
theorem fieldCoeffSum_combinedEvenField_le {k : ℕ} (hk : k < 19) {v : ℕ} (hv : v < 3) :
    fieldCoeffSum (combinedEvenField k) (factorArray v) (factorBeta v) ≤ 2 ^ 31 := by
  have hF := fieldRows_combinedEvenField hk
  have hw : ∀ m, betaWeight false m = 1 := fun _ ↦ rfl
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    rw [show factorBeta _ = false from rfl] <;> unfold fieldCoeffSum
  · rw [show factorArray 0 = 0 from rfl, show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    calc _ ≤ ∑ _l : Fin 150, ∑ _m : Fin 300, (19 * 2 ^ 11 : ℝ) :=
          sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ by
            rw [hw, mul_one, hF.rad_eq]
            exact abs_div_scale_le (hF.rad_le m m.isLt l l.isLt)
      _ ≤ 2 ^ 31 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  · rw [show factorArray 1 = 1 from rfl, show Nat.beq 1 0 = false from rfl, Bool.cond_false,
      show Nat.beq 1 1 = true from rfl, Bool.cond_true]
    calc _ ≤ ∑ _l : Fin 150, ∑ _m : Fin (300 + 1), (19 * 2 ^ 11 : ℝ) :=
          sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ by
            rw [hw, mul_one, hF.pol_eq]
            exact abs_div_scale_le (hF.pol_le m m.isLt l l.isLt)
      _ ≤ 2 ^ 31 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  · rw [show factorArray 2 = 2 from rfl, show Nat.beq 2 0 = false from rfl, Bool.cond_false,
      show Nat.beq 2 1 = false from rfl, Bool.cond_false]
    calc _ ≤ ∑ _l : Fin 150, ∑ _m : Fin 300, (19 * 2 ^ 11 : ℝ) :=
          sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ by
            rw [hw, mul_one, hF.sw_eq]
            exact abs_div_scale_le (hF.sw_le m m.isLt l l.isLt)
      _ ≤ 2 ^ 31 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

set_option exponentiation.threshold 700 in
/-- Every combined velocity factor has approximation error at most `2^-22` with the stored angular
error budgets. -/
theorem factorError_combinedEvenField_le {k : ℕ} (hk : k < 19) {v : ℕ} (hv : v < 3) :
    factorError (combinedEvenField k) (fun κ ↦ (angularT κ : ℝ)) supAngularError v ≤
      1 / 2 ^ 22 := by
  have hS := fieldCoeffSum_combinedEvenField_le hk hv
  -- Stated for arbitrary coefficients first: with the combined field in place, matching the sum
  -- with `sum_nonneg` makes the kernel evaluate the field, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have key : ∀ {m l : ℕ} (F : DecayingCoefficients m l) (arr : ℕ) (βk : Bool),
      0 ≤ fieldCoeffSum F arr βk := by
    intro m l F arr βk
    unfold fieldCoeffSum
    rcases Nat.beq arr 0 <;> rcases Nat.beq arr 1 <;>
      simp only [Bool.cond_true, Bool.cond_false] <;>
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _)
        (betaWeight_nonneg _ _)
  have hS0 := key (combinedEvenField k) (factorArray v) (factorBeta v)
  have hT : (angularT (factorAngular v) : ℝ) ≤ 192 ∧ supAngularError (factorAngular v) ≤
      193 / 2 ^ 62 := by
    unfold supAngularError
    interval_cases v
    · rw [show angularT (factorAngular 0) = 1 from rfl,
        show angularShift 400 (factorAngular 0) = 400 from rfl,
        show angularDenExp 150 (factorAngular 0) = 600 from rfl]
      norm_num
    · rw [show angularT (factorAngular 1) = 192 from rfl,
        show angularShift 400 (factorAngular 1) = 400 from rfl,
        show angularDenExp 150 (factorAngular 1) = 600 from rfl]
      norm_num
    · rw [show angularT (factorAngular 2) = 1 from rfl,
        show angularShift 400 (factorAngular 2) = 0 from rfl,
        show angularDenExp 150 (factorAngular 2) = 0 from rfl]
      norm_num
  unfold factorError
  have hT0 : (0 : ℝ) ≤ angularT (factorAngular v) := Nat.cast_nonneg _
  have he0 : 0 ≤ supAngularError (factorAngular v) := by
    unfold supAngularError
    have : (1 : ℝ) ≤ 2 ^ angularShift 400 (factorAngular v) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ angularShift 400 (factorAngular v) - 1 := by linarith
    positivity
  beta_reduce
  obtain ⟨hT1, hT2⟩ := hT
  have hm : 0 ≤ 1 / 2 ^ 62 * (angularT (factorAngular v) : ℝ) +
      (1 + 1 / 2 ^ 62) * supAngularError (factorAngular v) :=
    add_nonneg (mul_nonneg (by positivity) hT0) (mul_nonneg (by positivity) he0)
  refine le_trans (mul_le_mul hS (add_le_add (mul_le_mul_of_nonneg_left hT1 (by positivity))
    (mul_le_mul_of_nonneg_left hT2 (by positivity))) hm (by positivity)) ?_
  norm_num

/-! ### The vertices -/

/-- The biased cosine word, enlarged by one unit and divided by `2^62`, bounds the squared cosine at
the corresponding β node. -/
theorem cos_sq_le_cosWord (a : ℕ) :
    Real.cos ((a : ℝ) * Real.pi / (2 * 606)) ^ 2 ≤
      (((biasedAbs (2 ^ 63) (cosWord 606 trigTableLiteral606 a) + 1 : ℕ) : ℝ) / 2 ^ 62) ^ 2 := by
  have h := abs_cos_sub_cosWord (N := 606) (by norm_num) wordsSound_trigTableLiteral606 a
  have hb := congrArg (Int.cast (R := ℝ)) (cast_biasedAbs (2 ^ 63)
    (cosWord 606 trigTableLiteral606 a))
  push_cast at hb h ⊢
  rw [hb]
  have h1 : |Real.cos ((a : ℝ) * Real.pi / (2 * 606))| ≤
      (|(((cosWord 606 trigTableLiteral606 a : ℤ) - 2 ^ 63 : ℤ) : ℝ)| + 1) / 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (Real.cos ((a : ℝ) * Real.pi / (2 * 606)))
      ((((cosWord 606 trigTableLiteral606 a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)] at this
    rw [add_div]
    push_cast at this ⊢
    linarith
  rw [← sq_abs]
  push_cast at h1 ⊢
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The constant of the budget, `8 10^12 2^60 1212^2 1224^2`. -/
def supK : ℕ := 8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2

/-- The numerator of the bound `supMN / 2^40 ≤ 4 π (159/1000)^2`. -/
def supMN : ℕ := 4 * 3141592 * 25281 * 2 ^ 40 / 10 ^ 12

/-- The numerator of the cell error of the cell `r`. -/
def supCell (r : ℕ) : ℕ := supA * (supPos (r + 1) - supPos r) ^ 2 * 1224 ^ 2 + supC * 1212 ^ 2

/-- The bound of the row `x` with the factor `cos β` fits the budget of the cell `r`. -/
def supBudgetOK (r x : ℕ) : Bool :=
  Nat.ble ((biasedAbs (2 ^ 63) (cosWord 606 trigTableLiteral606 (supPos x)) + 1) ^ 2 *
      (2 ^ 16 + 1) * (supThr x + 57 * 2 ^ 412) * (2 ^ 40 * supK) +
      2 ^ 580 * (2 ^ 40 * 3141593 ^ 2 * supCell r))
    (2 ^ 580 * (supMN * supK))

/-- The budgets of the `168` cells, and the rows increase. -/
def supBudgetCheck : Bool :=
  natAll 168 fun r ↦ supBudgetOK r r && supBudgetOK r (r + 1) && Nat.blt (supPos r) (supPos (r + 1))

set_option maxRecDepth 100000 in
/-- The stored supremum budgets leave the required interpolation margin at both endpoints of every β
cell. -/
theorem supBudgetCheck_eq : supBudgetCheck = true := by
  decide +kernel

/-- The supremum row cover begins at β-node index zero. -/
theorem supPos_zero : supPos 0 = 0 := by
  decide +kernel

/-- The supremum row cover ends at β-node index 606. -/
theorem supPos_last : supPos 168 = 606 := by
  decide +kernel

/-- The 169 supremum row positions are strictly increasing. -/
theorem supPos_lt {r : ℕ} (hr : r < 168) : supPos r < supPos (r + 1) := by
  have h := natAll_spec supBudgetCheck_eq hr
  simp only [Bool.and_eq_true] at h
  exact Nat.blt_eq.mp h.2

set_option exponentiation.threshold 2000 in
private theorem budget_real {cw t g A C mN : ℕ}
    (h : cw ^ 2 * (2 ^ 16 + 1) * (t + 57 * 2 ^ 412) * (2 ^ 40 * supK) +
      2 ^ 580 * (2 ^ 40 * 3141593 ^ 2 * (A * g ^ 2 * 1224 ^ 2 + C * 1212 ^ 2)) ≤
        2 ^ 580 * (mN * supK)) :
    ((cw : ℝ) / 2 ^ 62) ^ 2 * ((1 + 1 / 2 ^ 16) * ((t : ℝ) / 2 ^ 440) +
      (1 + 1 / (1 / 2 ^ 16)) * (57 * (1 / 2 ^ 22) ^ 2)) ≤
      (mN : ℝ) / 2 ^ 40 - ((A : ℝ) / 2 ^ 60 * ((g : ℝ) * (Real.pi / (2 * 606))) ^ 2 / 8 +
        (C : ℝ) / 2 ^ 60 * (1 * (Real.pi / (2 * 612))) ^ 2 / 8) := by
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have hp : Real.pi ^ 2 ≤ (3141593 / 10 ^ 6) ^ 2 := pow_le_pow_left₀ hπ0.le (by linarith) 2
  have hK : (supK : ℝ) = 8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2 := by
    unfold supK
    push_cast
    ring
  have hc : (cw : ℝ) ^ 2 * (2 ^ 16 + 1) * (t + 57 * 2 ^ 412) *
      (2 ^ 40 * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2)) +
      2 ^ 580 * (2 ^ 40 * 3141593 ^ 2 * (A * g ^ 2 * 1224 ^ 2 + C * 1212 ^ 2)) ≤
        2 ^ 580 * (mN * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2)) := by
    rw [← hK]
    exact_mod_cast h
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hcell : (A : ℝ) / 2 ^ 60 * ((g : ℝ) * (Real.pi / (2 * 606))) ^ 2 / 8 +
      (C : ℝ) / 2 ^ 60 * (1 * (Real.pi / (2 * 612))) ^ 2 / 8 ≤
      (3141593 / 10 ^ 6) ^ 2 * ((A : ℝ) * g ^ 2 / 1212 ^ 2 + C / 1224 ^ 2) / (8 * 2 ^ 60) := by
    have e : (A : ℝ) / 2 ^ 60 * ((g : ℝ) * (Real.pi / (2 * 606))) ^ 2 / 8 +
        (C : ℝ) / 2 ^ 60 * (1 * (Real.pi / (2 * 612))) ^ 2 / 8 =
        Real.pi ^ 2 * ((A : ℝ) * g ^ 2 / 1212 ^ 2 + C / 1224 ^ 2) / (8 * 2 ^ 60) := by
      ring
    rw [e]
    gcongr
  have key : ((cw : ℝ) / 2 ^ 62) ^ 2 * ((1 + 1 / 2 ^ 16) * ((t : ℝ) / 2 ^ 440) +
      (1 + 1 / (1 / 2 ^ 16)) * (57 * (1 / 2 ^ 22) ^ 2)) +
      (3141593 / 10 ^ 6) ^ 2 * ((A : ℝ) * g ^ 2 / 1212 ^ 2 + C / 1224 ^ 2) / (8 * 2 ^ 60) ≤
        (mN : ℝ) / 2 ^ 40 := by
    have e1 : ((cw : ℝ) / 2 ^ 62) ^ 2 * ((1 + 1 / 2 ^ 16) * ((t : ℝ) / 2 ^ 440) +
        (1 + 1 / (1 / 2 ^ 16)) * (57 * (1 / 2 ^ 22) ^ 2)) +
        (3141593 / 10 ^ 6) ^ 2 * ((A : ℝ) * g ^ 2 / 1212 ^ 2 + C / 1224 ^ 2) / (8 * 2 ^ 60) =
        ((cw : ℝ) ^ 2 * (2 ^ 16 + 1) * (t + 57 * 2 ^ 412) *
          (2 ^ 40 * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2)) +
          2 ^ 580 * (2 ^ 40 * 3141593 ^ 2 * (A * g ^ 2 * 1224 ^ 2 + C * 1212 ^ 2))) /
        (2 ^ 580 * (2 ^ 40 * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2))) := by
      field_simp
      ring
    have e2 : (mN : ℝ) / 2 ^ 40 = 2 ^ 580 * (mN * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2)) /
        (2 ^ 580 * (2 ^ 40 * (8 * 10 ^ 12 * 2 ^ 60 * 1212 ^ 2 * 1224 ^ 2))) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hc (by positivity)
  linarith

/-- A passing endpoint budget bounds the cosine-weighted velocity estimate below the cell target
`supMN / 2^40` minus its interpolation error. -/
theorem budget_of_check {r x : ℕ} (h : supBudgetOK r x = true) (hr : supPos r < supPos (r + 1)) :
    (((biasedAbs (2 ^ 63) (cosWord 606 trigTableLiteral606 (supPos x)) + 1 : ℕ) : ℝ) / 2 ^ 62) ^ 2 *
      ((1 + 1 / 2 ^ 16) * ((supThr x : ℝ) / 2 ^ 440) +
        (1 + 1 / (1 / 2 ^ 16)) * (57 * (1 / 2 ^ 22) ^ 2)) ≤
      (supMN : ℝ) / 2 ^ 40 - rowCellError ((supA : ℝ) / 2 ^ 60) ((supC : ℝ) / 2 ^ 60) supPos
        (fun _ ↦ 1) 606 612 r := by
  have h' := Nat.le_of_ble_eq_true h
  unfold supCell at h'
  have hb := budget_real h'
  unfold rowCellError
  rw [← Nat.cast_sub hr.le]
  push_cast at hb ⊢
  exact hb

/-! ### The quadrant and the half plane -/

/-- The 57 supremum tables represent `cos² β` times the sum of the squared velocities of the 19
combined fields. -/
theorem sum_sq_supTables_eq (β θ : ℝ) :
    ∑ p, (supTables p).eval β θ ^ 2 = Real.cos β ^ 2 *
      ∑ k ∈ range 19, ∑ v : Fin 3, ((combinedEvenField k).velocityTrig v).eval β θ ^ 2 := by
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ v : Fin 3,
    ((combinedEvenField k).velocityTrig v).eval β θ ^ 2), Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [supTables, DecayingCoefficients.eval_physTrig, mul_pow]

/-- Passing all supremum row checks bounds every cell vertex below the target `supMN / 2^40` with
its interpolation margin. -/
theorem sum_sq_supTables_vertex_le
    (hrow : ∀ r < 169, supRowCheck (supPos r) 1 (supThr r) = true) {r x : ℕ} (hr : r < 168)
    (hx : x = r ∨ x = r + 1) {b : ℕ} (hb : b ≤ 612) :
    ∑ p, (supTables p).eval ((supPos x : ℝ) * (Real.pi / (2 * ((606 : ℕ) : ℝ))))
        ((b : ℝ) * (Real.pi / (2 * ((612 : ℕ) : ℝ)))) ^ 2 ≤
      (supMN : ℝ) / 2 ^ 40 - rowCellError ((supA : ℝ) / 2 ^ 60) ((supC : ℝ) / 2 ^ 60) supPos
        (fun _ ↦ 1) 606 612 r := by
  have hv := sum_sq_velocityTrig_le_of_supRowCheck (hrow x (by omega)) hb (Nat.mod_one b)
    (η := 1 / 2 ^ 16) (by positivity) (E := 1 / 2 ^ 22)
    (fun k hk v hv ↦ factorError_combinedEvenField_le hk hv)
  have hc := cos_sq_le_cosWord (supPos x)
  have hcheck := natAll_spec supBudgetCheck_eq hr
  simp only [Bool.and_eq_true] at hcheck
  have hbud := budget_of_check (x := x)
    (by rcases hx with rfl | rfl; exacts [hcheck.1.1, hcheck.1.2]) (Nat.blt_eq.mp hcheck.2)
  rw [Nat.cast_ofNat, Nat.cast_ofNat, ← mul_div_assoc, ← mul_div_assoc, sum_sq_supTables_eq]
  refine le_trans ?_ hbud
  exact mul_le_mul hc hv (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- **The pointwise bound on the quadrant.** -/
theorem sum_sq_supTables_le (hmom : ∀ k < 19, momChecks k)
    (hrow : ∀ r < 169, supRowCheck (supPos r) 1 (supThr r) = true) {β θ : ℝ}
    (hβ : β ∈ Icc 0 (Real.pi / 2)) (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ p, (supTables p).eval β θ ^ 2 ≤ (supMN : ℝ) / 2 ^ 40 :=
  sum_sq_le_of_rowCover supTables (sqSumβBound_supTables_le hmom) (sqSumθBound_supTables_le hmom)
    supPos (fun _ ↦ 1) (R := 168) (Nβ := 606) (Nθ := 612) (by norm_num) (by norm_num) supPos_zero
    supPos_last (fun r hr ↦ supPos_lt hr) (fun _ _ ↦ ⟨one_pos, Nat.mod_one _⟩)
    (fun r hr x hx b hb _ ↦ by
      rcases hx with rfl | hx
      · exact sum_sq_supTables_vertex_le hrow hr (Or.inl rfl) hb
      · rw [Set.mem_singleton_iff.mp hx]
        exact sum_sq_supTables_vertex_le hrow hr (Or.inr rfl) hb) hβ hθ

/-- Reflecting θ about `π/2` preserves the square of each velocity component. -/
theorem sq_eval_velocityTrig_pi_sub {N K : ℕ} (B : DecayingCoefficients N K) (i : Fin 3)
    (β θ : ℝ) :
    (B.velocityTrig i).eval β (Real.pi - θ) ^ 2 = (B.velocityTrig i).eval β θ ^ 2 := by
  rw [show Real.pi - θ = 2 * (Real.pi / 2) - θ by ring]
  fin_cases i
  · change B.radialTrig.eval β _ ^ 2 = B.radialTrig.eval β θ ^ 2
    rw [B.radialTrig_isEvenAtθ_pi_div_two β θ]
  · change B.polarTrig.eval β _ ^ 2 = B.polarTrig.eval β θ ^ 2
    rw [B.polarTrig_isOddAtθ_pi_div_two β θ, neg_sq]
  · change B.swirlTrig.eval β _ ^ 2 = B.swirlTrig.eval β θ ^ 2
    rw [B.swirlTrig_isEvenAtθ_pi_div_two β θ]

/-- **The pointwise bound of the combined fields** for `0 < β < π/2` and `0 < θ < π`. -/
theorem sum_sq_combined_le (hmom : ∀ k < 19, momChecks k)
    (hrow : ∀ r < 169, supRowCheck (supPos r) 1 (supThr r) = true) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) :
    ∑ k ∈ range 19, ∑ i : Fin 3,
      (Real.cos β * ((combinedEvenField k).velocityTrig i).eval β θ) ^ 2 ≤
        (supMN : ℝ) / 2 ^ 40 := by
  have key : ∀ θ' ∈ Icc 0 (Real.pi / 2),
      (∀ k i, ((combinedEvenField k).velocityTrig i).eval β θ ^ 2 =
        ((combinedEvenField k).velocityTrig i).eval β θ' ^ 2) →
      ∑ k ∈ range 19, ∑ i : Fin 3,
        (Real.cos β * ((combinedEvenField k).velocityTrig i).eval β θ) ^ 2 ≤
          (supMN : ℝ) / 2 ^ 40 := by
    intro θ' hθ' he
    have h := sum_sq_supTables_le hmom hrow ⟨hβ.1.le, hβ.2.le⟩ hθ'
    rw [sum_sq_supTables_eq, Finset.mul_sum] at h
    refine le_of_eq_of_le (sum_congr rfl fun k _ ↦ ?_) h
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mul_pow, he]
  rcases le_total θ (Real.pi / 2) with hle | hle
  · exact key θ ⟨hθ.1.le, hle⟩ fun _ _ ↦ rfl
  · exact key (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩ fun k i ↦
      (sq_eval_velocityTrig_pi_sub _ i β θ).symm

/-- After division by the frozen-field normalization `4π`, the stored supremum target is at most
`(159 / 1000)^2`. -/
theorem supMN_le : (supMN : ℝ) / 2 ^ 40 / (4 * Real.pi) ≤ (159 / 1000) ^ 2 := by
  have hπ := Real.pi_gt_d6
  have h1 : (supMN : ℝ) ≤ 4 * 3141592 * 25281 * 2 ^ 40 / 10 ^ 12 := by
    unfold supMN
    exact (Nat.cast_div_le).trans (by norm_num)
  rw [div_div, div_le_iff₀ (by positivity)]
  calc (supMN : ℝ) ≤ 4 * 3141592 * 25281 * 2 ^ 40 / 10 ^ 12 := h1
    _ ≤ (159 / 1000) ^ 2 * (2 ^ 40 * (4 * Real.pi)) := by nlinarith

/-- **The pointwise map norm `G^U_∞` of the frozen even fields**, given the moment checks, the row
checks and an enclosure of the ball Gram matrix of the capture vectors within `2^-14` of the
center `evenGramCenter / 2^60`: the representative of the combination with coefficients
`⟪evenCaptureCoordinates j, g⟫` is bounded almost everywhere by `Frozen.pointwiseMapNorm * ‖g‖`. -/
theorem norm_representative_frozenEvenFields_le_of_checks (hmom : ∀ k < 19, momChecks k)
    (hrow : ∀ r < 169, supRowCheck (supPos r) 1 (supThr r) = true)
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (g : M) :
    ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * ‖g‖ := by
  have hγ : (Frozen.pointwiseMapNorm : ℝ) = 159 / 1000 := by norm_num [Frozen.pointwiseMapNorm]
  rw [hγ]
  refine ae_norm_representative_sum_inner_smul_le frozenEvenFields frozenEvenFields_scale_pos
    (fun j k ↦ (evenMapZ j k : ℝ) / 2 ^ 40) (by norm_num) (evenCapture_form_le hH)
    (fun x _ u ↦ ?_) g
  have h := pointwise_frozenEvenFields_le (fun β hβ θ hθ ↦ sum_sq_combined_le hmom hrow hβ hθ)
    (x := x) u
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [Real.sq_sqrt (by positivity)]
  exact supMN_le

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
