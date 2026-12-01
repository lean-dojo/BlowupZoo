/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientVertices
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables

/-!
# The node tests of one `β` row

`gradientNodesCheck` runs the node test of `GradientNodeCheck` at the nodes `θ = s i π / (2P)`,
`i < n`, of a `β` node `a π / (2N)` from the ten gradient factor rows of a field
(`gradientFactorRow`, stored angular rows at the `P + 1` nodes of the rule in `θ`) and the stored
words of `cos θ`; the factor values are the slots of the rows less `c`, shifted by `sh`
(`gradientSlotValue`). For any field with
certified data rows (`FieldRows`), weighted coefficient sums (`coeffSumCheck`) and angular rows
(`AngularRowsSound`), slots wide enough for the bound `gradientRho` of the first-stage
coefficients (`hfit₁`, `hfit₂`), the shift `sh = D + q + 2` and the slots of the factor rows
below `2^(112 + sh)` (`natAbs_signedSlot_gradientFactorRow_le`, `hXb`), a passing check bounds the
quadratic form of the gradient tables at every node by `gradientVertexBound σ η V s |u|²`
(`quadForm_le_of_gradientNodesCheck`): the factor values are within `η` units of `2^-60` of the
node values by the two-stage error (`abs_gradientFactorValue_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-! ### The slot fits -/

/-- The bound `16 (m + 1) (2^62 + 1)` of the biased coefficient `m` of the first stage. -/
def gradientRho (m : ℕ) : ℕ := 16 * (m + 1) * (2 ^ 62 + 1)

/-- The sum of the first `n` gradient β error weights is `8 * (2^62 + 1) * n * (n + 1)`. -/
theorem sum_range_gradientRho (n : ℕ) :
    ∑ m ∈ range n, gradientRho m = 8 * (2 ^ 62 + 1) * (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, gradientRho]; ring

/-- The sum of nonnegative gradient β error weights increases with its number of terms. -/
theorem sum_range_gradientRho_mono {n₁ n : ℕ} (h : n₁ ≤ n) :
    ∑ m ∈ range n₁, gradientRho m ≤ ∑ m ∈ range n, gradientRho m :=
  sum_le_sum_of_subset (range_subset_range.mpr h)

/-! ### One factor -/

variable {M L : ℕ}

/-- **The error of one gradient factor.** -/
theorem abs_gradientFactor_sub_le {n₁ D w₁ d q w₂ t : ℕ} (hn₁ : n₁ ≤ M + 1)
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    (c : Fin n₁ → Fin L → ℝ) (k : Bool) {κ : ℕ} (hκ : κ < 7) (rows : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w₁ l (rows m) : ℝ) / (angularScale κ l * 2 ^ D))
    (hrows : ∀ m < n₁, rows m < 2 ^ (w₁ * L))
    (hrowsb : ∀ m < n₁, ∀ l < L, (signedSlot w₁ l (rows m)).natAbs ≤ d)
    {P : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {b : ℕ} (hb : b ≤ P) :
    |∑ l : Fin L, (∑ m : Fin n₁, c m l *
        gradientBetaPart k (trigModes ((a : ℕ) * Real.pi / (2 * N))) m) *
        angularPart L κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
      (signedSlot w₂ b (twoStageRow w₁ L n₁ (gradientOffset M)
        (gradientBetaCoef k N M lit a) rows w₂ (P + 1) (Θ κ)) : ℝ) / 2 ^ (D + 62 + q)| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * (16 * ((m : ℝ) + 1))) *
        (1 / 2 ^ 62 * T κ + (1 + 1 / 2 ^ 62) * e κ) := by
  have hmono := sum_range_gradientRho_mono hn₁
  have h₁ : 2 * (∑ m ∈ range n₁, gradientRho m) * d < 2 ^ w₁ :=
    lt_of_le_of_lt (by gcongr) hfit₁
  have h₂ : 2 * L * ((∑ m ∈ range n₁, gradientRho m) * d) * t < 2 ^ w₂ :=
    lt_of_le_of_lt (by gcongr) hfit₂
  have hlam : ∀ l : Fin L, (angularScale κ l : ℝ) ≠ 0 := fun l ↦ by
    have : 0 < angularScale κ l := by
      unfold angularScale; cases (Nat.beq κ 2 || Nat.beq κ 3) <;> simp
    positivity
  exact abs_sepSum_sub_twoStageRow_le c (gradientBetaPart k) (angularPart L κ)
    (trigModes ((a : ℕ) * Real.pi / (2 * N))) (wordModes N lit a)
    (trigModes ((b : ℝ) * Real.pi / (2 * P))) (fun m ↦ 16 * ((m : ℝ) + 1))
    (fun m ↦ abs_gradientBetaPart_trigModes_le k _ m)
    (fun m ↦ abs_gradientBetaPart_trigModes_sub_le hN hlit k a m)
    (fun l ↦ hΘ.part_le κ hκ l _) (fun l ↦ (angularScale κ l : ℝ)) (gradientBetaCoef k N M lit a)
    rows (Θ κ) gradientRho (fun m l ↦ hc m l) hlam
    (fun m hm ↦ gradientBetaCoef_sub k (by omega)) (fun l ↦ hΘ.row_le κ hκ l b hb) hrows
    (fun l hl ↦ hΘ.lt κ hκ l hl) (fun m hm ↦ natAbs_gradientBetaCoef_sub_le hN hlit k (by omega))
    hrowsb (fun l hl n hn ↦ hΘ.slot_le κ hκ l hl n hn) h₁ h₂ (by omega)

/-! ### The ten factors -/


private theorem sum_eight_weight {n₁ : ℕ} (c : Fin n₁ → Fin L → ℝ) :
    ∑ l : Fin L, ∑ m : Fin n₁, |c m l| * (16 * ((m : ℝ) + 1)) =
      8 * ∑ l : Fin L, ∑ m : Fin n₁, |c m l| * betaWeight true m := by
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun m _ ↦ by simp only [betaWeight, Bool.cond_true]; ring

/-- **The ten factor values from their rows.** -/
theorem abs_gradientFactorValue_sub_le (B : DecayingCoefficients M L) {D w₁ d q w₂ t : ℕ}
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw)
    {P : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {b : ℕ} (hb : b ≤ P) {v : ℕ}
    (hv : v < 10) :
    |gradientFactorValue B (trigModes ((a : ℕ) * Real.pi / (2 * N)))
        (trigModes ((b : ℝ) * Real.pi / (2 * P))) v -
      (signedSlot w₂ b (gradientFactorRow N M L lit a w₁ w₂ P rad pol sw Θ v) : ℝ) /
        2 ^ (D + 62 + q)| ≤
      8 * fieldCoeffSum B (gradFactorArray v) true *
        (1 / 2 ^ 62 * T (gradFactorAngular v) + (1 + 1 / 2 ^ 62) * e (gradFactorAngular v)) := by
  interval_cases v
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.radial false
      (κ := 0) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 0 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.radial]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M + 1) (by omega) hfit₁ hfit₂
      B.overwrittenPolar false
      (κ := 2) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 2 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.overwrittenPolar]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.swirl false
      (κ := 4) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 4 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.swirl]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.radial true
      (κ := 1) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 1 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.radial]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M + 1) (by omega) hfit₁ hfit₂
      B.overwrittenPolar true
      (κ := 2) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 2 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.overwrittenPolar]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.swirl true
      (κ := 4) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 4 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.swirl]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M + 1) (by omega) hfit₁ hfit₂
      B.overwrittenPolar true
      (κ := 3) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 3 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.overwrittenPolar]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.radial true
      (κ := 0) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 0 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.radial]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.swirl true
      (κ := 6) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 6 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.swirl]
    rfl
  · have e := abs_gradientFactor_sub_le (n₁ := M) (by omega) hfit₁ hfit₂ B.swirl true
      (κ := 5) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 5 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hΘ hN hlit a hb
    refine e.trans (le_of_eq ?_)
    rw [sum_eight_weight B.swirl]
    rfl

/-! ### The slots of the factor rows -/

/-- Every gradient factor selects one of the seven angular kinds. -/
theorem gradFactorAngular_lt (v : ℕ) : gradFactorAngular v < 7 := by
  unfold gradFactorAngular
  rcases Nat.lt_or_ge v 10 with h | h
  · interval_cases v <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num


private theorem factorData_spec {D w₁ d : ℕ} {B : DecayingCoefficients M L} {rad pol sw : ℕ → ℕ}
    (hB : FieldRows B D w₁ d rad pol sw) {arr : ℕ} (harr : arr < 3) :
    ∀ m < cond (Nat.beq arr 1) (M + 1) M,
      (cond (Nat.beq arr 0) rad (cond (Nat.beq arr 1) pol sw)) m < 2 ^ (w₁ * L) ∧
      ∀ l < L, (signedSlot w₁ l ((cond (Nat.beq arr 0) rad (cond (Nat.beq arr 1) pol sw)) m)).natAbs
        ≤ d := by
  interval_cases arr
  · exact fun m hm ↦ ⟨hB.rad_lt m hm, hB.rad_le m hm⟩
  · exact fun m hm ↦ ⟨hB.pol_lt m hm, hB.pol_le m hm⟩
  · exact fun m hm ↦ ⟨hB.sw_lt m hm, hB.sw_le m hm⟩

/-- Every gradient factor selects one of the three coefficient arrays. -/
theorem gradFactorArray_lt (v : ℕ) : gradFactorArray v < 3 := by
  unfold gradFactorArray
  rcases Nat.lt_or_ge v 10 with h | h
  · interval_cases v <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num

private theorem factorData_weighted {w₁ C₀ : ℕ} {rad pol sw : ℕ → ℕ}
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {arr : ℕ} (harr : arr < 3) :
    rowsWeightedSum (cond (Nat.beq arr 1) (M + 1) M) L w₁
      (cond (Nat.beq arr 0) rad (cond (Nat.beq arr 1) pol sw)) ≤ C₀ := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at hC₀
  obtain ⟨⟨h0, h1⟩, h2⟩ := hC₀
  interval_cases arr
  exacts [h0, h1, h2]

/-- The natural weighted-row program equals the sum of absolute signed coefficients with radial
weight `2m + 2`. -/
theorem cast_rowsWeightedSum (n L w₁ : ℕ) (rows : ℕ → ℕ) :
    ((rowsWeightedSum n L w₁ rows : ℕ) : ℤ) =
      ∑ m ∈ range n, (2 * m + 2 : ℤ) * ∑ l ∈ range L, |signedSlot w₁ l (rows m)| := by
  rw [rowsWeightedSum, natSum_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, Nat.cast_sum]
  push_cast
  simp only [cast_slotAbs]

/-- Every slot of a factor row is at most `8 (2^62 + 1) C₀ t` in absolute value. -/
theorem natAbs_signedSlot_gradientFactorRow_le (B : DecayingCoefficients M L) {D w₁ d q w₂ t : ℕ}
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw) {C₀ : ℕ}
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {P : ℕ} {T e : ℕ → ℝ}
    {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a v : ℕ) {b : ℕ} (hb : b ≤ P) :
    (signedSlot w₂ b (gradientFactorRow N M L lit a w₁ w₂ P rad pol sw Θ v)).natAbs ≤
      8 * (2 ^ 62 + 1) * C₀ * t := by
  have hD := factorData_spec hB (gradFactorArray_lt v)
  have hW := factorData_weighted (M := M) (L := L) hC₀ (gradFactorArray_lt v)
  set n₁ := cond (Nat.beq (gradFactorArray v) 1) (M + 1) M
  set Dr := cond (Nat.beq (gradFactorArray v) 0) rad (cond (Nat.beq (gradFactorArray v) 1) pol sw)
  have hn₁ : n₁ ≤ M + 1 := by
    simp only [n₁]; cases Nat.beq (gradFactorArray v) 1 <;> simp
  have hmono := sum_range_gradientRho_mono hn₁
  have h₁ : 2 * (∑ m ∈ range n₁, gradientRho m) * d < 2 ^ w₁ :=
    lt_of_le_of_lt (by gcongr) hfit₁
  have h₂ : 2 * L * ((∑ m ∈ range n₁, gradientRho m) * d) * t < 2 ^ w₂ :=
    lt_of_le_of_lt (by gcongr) hfit₂
  have hκ := gradFactorAngular_lt v
  set x : ℕ → ℤ := fun m ↦ (gradientBetaCoef (gradFactorBeta v) N M lit a m : ℤ) -
    (gradientOffset M : ℕ)
  have hR : ∀ m < n₁, (x m).natAbs ≤ gradientRho m := fun m hm ↦
    natAbs_gradientBetaCoef_sub_le hN hlit _ (by omega)
  unfold gradientFactorRow
  rw [signedSlot_twoStageRow_le gradientRho (fun m hm ↦ (hD m hm).1)
    (fun l hl ↦ hΘ.lt _ hκ l hl) hR (fun m hm ↦ (hD m hm).2)
    (fun l hl n hn ↦ hΘ.slot_le _ hκ l hl n hn) h₁ h₂ (by omega)]
  have hz : ∀ l < L, |signedSlot w₂ b (Θ (gradFactorAngular v) l)| ≤ (t : ℤ) := fun l hl ↦ by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hΘ.slot_le _ hκ l hl b (by omega)
  have hxr : ∀ m < n₁, |x m| ≤ 8 * (2 ^ 62 + 1) * (2 * (m : ℤ) + 2) := fun m hm ↦ by
    rw [Int.abs_eq_natAbs]
    have := hR m hm
    have e : ((gradientRho m : ℕ) : ℤ) = 8 * (2 ^ 62 + 1) * (2 * (m : ℤ) + 2) := by
      rw [gradientRho]; push_cast; ring
    rw [← e]; exact_mod_cast this
  have ht0 : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg _
  have hW' : ((rowsWeightedSum n₁ L w₁ Dr : ℕ) : ℤ) ≤ (C₀ : ℤ) := by exact_mod_cast hW
  have hs1 : |∑ l ∈ range L, (∑ m ∈ range n₁, x m * signedSlot w₁ l (Dr m)) *
      signedSlot w₂ b (Θ (gradFactorAngular v) l)| ≤
      ∑ l ∈ range L, |∑ m ∈ range n₁, x m * signedSlot w₁ l (Dr m)| * (t : ℤ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz l (mem_range.mp hl)) (abs_nonneg _))
  have hs2 : ∑ l ∈ range L, |∑ m ∈ range n₁, x m * signedSlot w₁ l (Dr m)| * (t : ℤ) ≤
      ∑ l ∈ range L, (∑ m ∈ range n₁, 8 * (2 ^ 62 + 1) * (2 * (m : ℤ) + 2) *
        |signedSlot w₁ l (Dr m)|) * (t : ℤ) :=
    sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun m hm ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hxr m (mem_range.mp hm)) (abs_nonneg _))) ht0
  have hs3 : ∑ l ∈ range L, (∑ m ∈ range n₁, 8 * (2 ^ 62 + 1) * (2 * (m : ℤ) + 2) *
        |signedSlot w₁ l (Dr m)|) * (t : ℤ) =
      8 * (2 ^ 62 + 1) * ((rowsWeightedSum n₁ L w₁ Dr : ℕ) : ℤ) * (t : ℤ) := by
    rw [cast_rowsWeightedSum, ← sum_mul, sum_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have hs4 : 8 * (2 ^ 62 + 1) * ((rowsWeightedSum n₁ L w₁ Dr : ℕ) : ℤ) * (t : ℤ) ≤
      8 * (2 ^ 62 + 1) * (C₀ : ℤ) * (t : ℤ) := by gcongr
  have hbound := ((hs1.trans hs2).trans_eq hs3).trans hs4
  have hK : (8 * (2 ^ 62 + 1) * (C₀ : ℤ) * (t : ℤ)) = ((8 * (2 ^ 62 + 1) * C₀ * t : ℕ) : ℤ) := by
    norm_cast
  rw [hK, Int.abs_eq_natAbs, Nat.cast_le] at hbound
  exact hbound

/-! ### One `β` row -/

/-- The node tests at `θ = s i π / (2P)`, `i < n`, for the factor rows `R` and the words `litθ`
of the rule in `θ`. -/
def gradientNodesCheck (w₂ sh c litθ : ℕ) (R : ℕ → ℕ) (s n σ : ℕ) : Bool :=
  natAll n fun i ↦ gradientNodeCheck (fun v ↦ gradientSlotValue w₂ sh c (s * i) (R v))
    (slot 64 (2 * (s * i)) litθ) (σ * σ)

/-- The bound of the quadratic form at a node from the test target `σ`, the factor error `η` and
the bound `V` of factor `8`. -/
def gradientVertexBound (σ : ℕ) (η V s : ℝ) : ℝ :=
  ((σ + 3 * (3 * η + 1 + V / 4)) / (2 ^ 60 * (8 * s))) ^ 2

private theorem abs_sepSum_le {n₁ : ℕ} (c : Fin n₁ → Fin L → ℝ) (β : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (A Θ : Fin 2 → ℕ → ℝ) (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ) (w : ℕ → ℝ) {T : ℝ}
    (hβ : ∀ m : Fin n₁, |β A m| ≤ w m) (hT : ∀ l, |θp Θ l| ≤ T) :
    |∑ l : Fin L, (∑ m : Fin n₁, c m l * β A m) * θp Θ l| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * T := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul]
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT l)
  refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)) (hT l)
    (abs_nonneg _) (sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hβ m)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hβ m) (abs_nonneg _)

/-- The factor error of a field with coefficient sums `C₀ / 2^D` and angular rows bounded by
`Tm` within `em`, in units of the factor values. -/
def gradientFactorError (D C₀ : ℕ) (Tm em : ℝ) : ℝ :=
  8 * ((C₀ : ℝ) / 2 ^ D) * (1 / 2 ^ 62 * Tm + (1 + 1 / 2 ^ 62) * em)

/-- The gradient-factor error budget is nonnegative for nonnegative angular magnitude and error
budgets. -/
theorem gradientFactorError_nonneg (D C₀ : ℕ) {Tm em : ℝ} (hTm : 0 ≤ Tm) (hem : 0 ≤ em) :
    0 ≤ gradientFactorError D C₀ Tm em := by
  unfold gradientFactorError; positivity

/-- Every radially weighted field coefficient sum is nonnegative. -/
theorem fieldCoeffSum_nonneg (B : DecayingCoefficients M L) (arr : ℕ) :
    0 ≤ fieldCoeffSum B arr true := by
  unfold fieldCoeffSum
  cases Nat.beq arr 0 <;> cases Nat.beq arr 1 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
      (by simp only [betaWeight, Bool.cond_true]; positivity)

/-- **The factor values at a node.** -/
theorem abs_gradientFactorValue_sub_le_error (B : DecayingCoefficients M L) {D w₁ d q w₂ t : ℕ}
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw) {C₀ : ℕ}
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {P : ℕ} {T e : ℕ → ℝ}
    {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {Tm em : ℝ}
    (hTm : 0 ≤ Tm) (hem : 0 ≤ em) (hT : ∀ κ < 7, T κ ≤ Tm) (he : ∀ κ < 7, e κ ≤ em)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {b : ℕ} (hb : b ≤ P) {v : ℕ}
    (hv : v < 10) :
    |gradientFactorValue B (trigModes ((a : ℕ) * Real.pi / (2 * N)))
        (trigModes ((b : ℝ) * Real.pi / (2 * P))) v -
      (signedSlot w₂ b (gradientFactorRow N M L lit a w₁ w₂ P rad pol sw Θ v) : ℝ) /
        2 ^ (D + 62 + q)| ≤ gradientFactorError D C₀ Tm em := by
  refine (abs_gradientFactorValue_sub_le B hfit₁ hfit₂ hB hΘ hN hlit a hb hv).trans ?_
  have hκ := gradFactorAngular_lt v
  have hy : 1 / 2 ^ 62 * T (gradFactorAngular v) + (1 + 1 / 2 ^ 62) * e (gradFactorAngular v) ≤
      1 / 2 ^ 62 * Tm + (1 + 1 / 2 ^ 62) * em := by
    have := hT _ hκ; have := he _ hκ
    gcongr
  have hy0 : 0 ≤ 1 / 2 ^ 62 * Tm + (1 + 1 / 2 ^ 62) * em := by positivity
  have hcs := fieldCoeffSum_le_of_check hB hC₀ (gradFactorArray v) true
  have hcs0 := fieldCoeffSum_nonneg B (gradFactorArray v)
  calc 8 * fieldCoeffSum B (gradFactorArray v) true * (1 / 2 ^ 62 * T (gradFactorAngular v) +
        (1 + 1 / 2 ^ 62) * e (gradFactorAngular v)) ≤
        8 * fieldCoeffSum B (gradFactorArray v) true * (1 / 2 ^ 62 * Tm +
          (1 + 1 / 2 ^ 62) * em) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ gradientFactorError D C₀ Tm em :=
        mul_le_mul_of_nonneg_right (by linarith) hy0

/-- A passing coefficient-sum check and sound angular rows bound the sine-divided swirl factor by
`8 * C₀ / 2^D * Tm`. -/
theorem abs_gradientFactorValue_eight_le (B : DecayingCoefficients M L) {D w₁ d : ℕ}
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw) {C₀ : ℕ}
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {P q w₂ t : ℕ} {T e : ℕ → ℝ}
    {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {Tm : ℝ} (hTm : 0 ≤ Tm)
    (hT : ∀ κ < 7, T κ ≤ Tm) (β θ : ℝ) :
    |gradientFactorValue B (trigModes β) (trigModes θ) 8| ≤ 8 * ((C₀ : ℝ) / 2 ^ D) * Tm := by
  have e8 := abs_sepSum_le B.swirl (gradientBetaPart true) (trigModes β) (trigModes θ)
    (angularPart L 6) (fun m ↦ 16 * ((m : ℝ) + 1))
    (fun m ↦ abs_gradientBetaPart_trigModes_le true _ m) (fun l ↦ hΘ.part_le 6 (by norm_num) l _)
  rw [sum_eight_weight] at e8
  have h6 := hT 6 (by norm_num)
  refine e8.trans ?_
  have hsw : fieldCoeffSum B 2 true =
      ∑ l : Fin L, ∑ m : Fin M, |B.swirl m l| * betaWeight true m := rfl
  have := fieldCoeffSum_le_of_check hB hC₀ 2 true
  have h0 := fieldCoeffSum_nonneg B 2
  rw [hsw] at this h0
  calc 8 * (∑ l : Fin L, ∑ m : Fin M, |B.swirl m l| * betaWeight true m) * T 6 ≤
        8 * (∑ l : Fin L, ∑ m : Fin M, |B.swirl m l| * betaWeight true m) * Tm :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 8 * ((C₀ : ℝ) / 2 ^ D) * Tm :=
        mul_le_mul_of_nonneg_right (by linarith) hTm

/-- A sound stored cosine word approximates its exact θ-mesh value within `2^-62` after bias and
scale decoding. -/
theorem abs_cos_sub_le_of_wordsSound {P litθ : ℕ} (hlitθ : WordsSound P litθ) {b : ℕ}
    (hb : b ≤ P) :
    |((slot 64 (2 * b) litθ : ℕ) - 2 ^ 63 : ℝ) / 2 ^ 62 -
      Real.cos ((b : ℝ) * Real.pi / (2 * P))| ≤ 1 / 2 ^ 62 := by
  have hw := (hlitθ b (by omega)).1
  have hss : (signedSlot 64 (2 * b) litθ : ℝ) = (slot 64 (2 * b) litθ : ℝ) - 2 ^ 63 := by
    rw [signedSlot, slotBias_succ 63]; push_cast; ring
  rw [hss] at hw
  rw [show ((slot 64 (2 * b) litθ : ℕ) - 2 ^ 63 : ℝ) / 2 ^ 62 -
    Real.cos ((b : ℝ) * Real.pi / (2 * P)) =
    (((slot 64 (2 * b) litθ : ℕ) - 2 ^ 63 : ℝ) -
      2 ^ 62 * Real.cos ((b : ℝ) * Real.pi / (2 * P))) / 2 ^ 62 by field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  exact div_le_div_of_nonneg_right hw (by positivity)

/-- Every β-mesh node with index at most `N` belongs to the closed quadrant interval when `N` is
positive. -/
theorem mem_Icc_beta_node {a N : ℕ} (hN : 0 < N) (ha : a ≤ N) :
    (a : ℕ) * Real.pi / (2 * N) ∈ Set.Icc 0 (Real.pi / 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha' : (a : ℝ) ≤ N := by exact_mod_cast ha
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]

/-- Every θ-mesh node with index at most `P` belongs to the closed half-circle interval when `P` is
positive. -/
theorem mem_Icc_theta_node {b P : ℕ} (hP : 0 < P) (hb : b ≤ P) :
    (b : ℝ) * Real.pi / (2 * P) ∈ Set.Icc 0 Real.pi := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hb' : (b : ℝ) ≤ P := by exact_mod_cast hb
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- The node values are within `2^60 η + 1` of `2^60` times the factor values. -/
theorem abs_gradientNodeValue_sub_le {F X : ℝ} {D q sh w₂ c b R : ℕ} {ε : ℝ}
    (hsh : sh = D + q + 2) (hc : c + 2 ^ (112 + sh) = slotBias w₂)
    (hXb : (signedSlot w₂ b R).natAbs < 2 ^ (112 + sh)) (hX : X = (signedSlot w₂ b R : ℝ))
    (hF : |F - X / 2 ^ (D + 62 + q)| ≤ ε) :
    |2 ^ 60 * F - ((gradientSlotValue w₂ sh c b R : ℝ) - 2 ^ 112)| ≤ 2 ^ 60 * ε + 1 := by
  have h2 := (gradientSlotValue_spec hc hXb).2
  rw [← hX] at h2
  set Yv := (gradientSlotValue w₂ sh c b R : ℝ)
  have e2 : 2 ^ 60 * F - (Yv - 2 ^ 112) = 2 ^ 60 * (F - X / 2 ^ (D + 62 + q)) +
      (X / 2 ^ sh - (Yv - 2 ^ 112)) := by
    subst hsh
    rw [show D + 62 + q = 60 + (D + q + 2) by ring, pow_add]
    field_simp
    ring
  rw [e2]
  calc _ ≤ |2 ^ 60 * (F - X / 2 ^ (D + 62 + q))| + |X / 2 ^ sh - (Yv - 2 ^ 112)| :=
        abs_add_le _ _
    _ ≤ 2 ^ 60 * ε + 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
        exact add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) h2

/-- **The node tests of one `β` row.** For any field with certified data rows, coefficient sums
`C₀ / 2^D` and angular rows, a passing check bounds the quadratic form at every tested node of
the row by `gradientVertexBound σ η V s`. -/
theorem quadForm_le_of_gradientNodesCheck (B : DecayingCoefficients M L) (hs : 0 < B.scale)
    {D w₁ d q w₂ t : ℕ}
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw) {C₀ : ℕ}
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {P : ℕ} {T e : ℕ → ℝ}
    {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {Tm em : ℝ}
    (hTm : 0 ≤ Tm) (hem : 0 ≤ em) (hT : ∀ κ < 7, T κ ≤ Tm) (he : ∀ κ < 7, e κ ≤ em)
    {N lit litθ : ℕ} (hN : 0 < N) (hP : 0 < P) (hlit : WordsSound N lit)
    (hlitθ : WordsSound P litθ) {sh c : ℕ} (hsh : sh = D + q + 2)
    (hc : c + 2 ^ (112 + sh) = slotBias w₂) (hXb : 8 * (2 ^ 62 + 1) * C₀ * t < 2 ^ (112 + sh))
    {a s n σ : ℕ} (ha : a ≤ N)
    (h : gradientNodesCheck w₂ sh c litθ (gradientFactorRow N M L lit a w₁ w₂ P rad pol sw Θ)
      s n σ = true)
    {i : ℕ} (hi : i < n) (hsi : s * i ≤ P) (u : Fin 3 → ℝ) :
    quadForm B.gradientTrig ((a : ℕ) * Real.pi / (2 * N)) (((s * i : ℕ) : ℝ) * Real.pi / (2 * P))
      u ≤ gradientVertexBound σ (2 ^ 60 * gradientFactorError D C₀ Tm em + 1)
        (8 * ((C₀ : ℝ) / 2 ^ D) * Tm) B.scale * ∑ k, u k ^ 2 := by
  have hnode := natAll_spec h hi
  set R := gradientFactorRow N M L lit a w₁ w₂ P rad pol sw Θ
  have hXv : ∀ v, (signedSlot w₂ (s * i) (R v)).natAbs < 2 ^ (112 + sh) := fun v ↦
    lt_of_le_of_lt (natAbs_signedSlot_gradientFactorRow_le B hfit₁ hfit₂ hB hC₀ hΘ hN hlit a v
      hsi) hXb
  have hYV : ∀ v < 10, |2 ^ 60 * gradientFactorValue B (trigModes ((a : ℕ) * Real.pi / (2 * N)))
      (trigModes (((s * i : ℕ) : ℝ) * Real.pi / (2 * P))) v -
        (gradientNodeValue (fun v ↦ gradientSlotValue w₂ sh c (s * i) (R v)) v : ℝ)| ≤
      2 ^ 60 * gradientFactorError D C₀ Tm em + 1 := fun v hv ↦ by
    have e1 : (gradientNodeValue (fun v ↦ gradientSlotValue w₂ sh c (s * i) (R v)) v : ℝ) =
        (gradientSlotValue w₂ sh c (s * i) (R v) : ℝ) - 2 ^ 112 := by
      simp only [gradientNodeValue]; push_cast; ring
    rw [e1]
    exact abs_gradientNodeValue_sub_le hsh hc (hXv v) rfl
      (abs_gradientFactorValue_sub_le_error B hfit₁ hfit₂ hB hC₀ hΘ hTm hem hT he hN hlit a hsi
        hv)
  exact quadForm_gradientTrig_le_of_gradientNodeCheck B hs (mem_Icc_beta_node hN ha)
    (mem_Icc_theta_node hP hsi)
    (by positivity [gradientFactorError_nonneg D C₀ hTm hem]) (by positivity)
    (fun v ↦ (gradientSlotValue_spec hc (hXv v)).1) (slot_lt 64 _ _) hYV
    (abs_cos_sub_le_of_wordsSound hlitθ hsi)
    (abs_gradientFactorValue_eight_le B hB hC₀ hΘ hTm hT _ _) hnode u

end NavierStokes.Nonuniqueness.FiniteRank
