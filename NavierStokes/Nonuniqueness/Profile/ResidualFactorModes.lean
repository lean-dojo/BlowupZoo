/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows

/-!
# The factor tables of the residual with replaced modes

Every factor table of the stationary residual (`ResidualFactors`) is a combination of outer
products of one radial mode with one angular series (`CandidateSeparable`), and the derivatives
and quotients act on one factor. With the modes replaced by approximations `A` in `β` and `B` in
`θ`, each factor table therefore evaluates to a double sum over the coefficient array of a
transformed mode value in `β` times a transformed angular sum in `θ`: the derivatives become
`derivModes`, the quotients by the sines `divSinModes`, applied to `A` and `B`, and the angular
sums use the conversion numerators over `2 ^ (4L)` (`AngularConversionRows`). The statements
hold for coefficient arrays of any size, so they serve every candidate.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ}

/-- The swirl angular mode extracts the sine replacement at odd frequency `2l+1`. -/
theorem approxEval_swirlAngularMode (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    (swirlAngularMode (R := ℚ) l).approxEval (trigModes 0) B = B 1 (2 * l + 1) := by
  simp [swirlAngularMode, approxEval_monomial, trigModes, trigMode]

/-- The pressure angular mode extracts the cosine replacement at even frequency `2l`. -/
theorem approxEval_pressureAngularMode (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    (pressureAngularMode (R := ℚ) l).approxEval (trigModes 0) B = B 0 (2 * l) := by
  simp [pressureAngularMode, approxEval_monomial, trigModes, trigMode]

/-- The radial table with replaced modes. -/
theorem approxEval_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (radialTable a).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          B 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_β` of the radial table with replaced modes. -/
theorem approxEval_dβ_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((radialTable a).dβ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      derivModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          B 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_β²` of the radial table with replaced modes. -/
theorem approxEval_dβ_dβ_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((radialTable a).dβ.dβ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      derivModes (derivModes A) 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          B 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_θ` of the radial table with replaced modes. -/
theorem approxEval_dθ_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((radialTable a).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (derivModes B) 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- The radial table over `sin β` with replaced modes. -/
theorem approxEval_divSinβ_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (divSinβ (radialTable a)).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          B 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_θ` of the radial table over `sin β` with replaced modes. -/
theorem approxEval_dθ_divSinβ_radial (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinβ (radialTable a)).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (derivModes B) 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_θ` of the radial table over `sin β sin θ` with replaced modes. -/
theorem approxEval_radialDθDivSinβθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (divSinθ (divSinβ (radialTable a)).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (derivModes (divSinModes B)) 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer, divSinθ_sum,
    divSinθ_smul, divSinθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_dθ, approxEval_divSinθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- `∂_θ` of `∂_θ` of the radial table over `sin β sin θ` with replaced modes. -/
theorem approxEval_dθ_radialDθDivSinβθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinθ (divSinβ (radialTable a)).dθ).dθ).approxEval A B =
      ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (derivModes (divSinModes (derivModes B))) 0 (2 * j) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer, divSinθ_sum,
    divSinθ_smul, divSinθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_dθ, approxEval_divSinθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_scalarAngularTable]
  simp

/-- The polar table with replaced modes. -/
theorem approxEval_polar (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (polarTable b).approxEval A B = ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * B 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- `∂_β` of the polar table with replaced modes. -/
theorem approxEval_dβ_polar (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((polarTable b).dβ).approxEval A B = ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      derivModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * B 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- `∂_β²` of the polar table with replaced modes. -/
theorem approxEval_dβ_dβ_polar (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((polarTable b).dβ.dβ).approxEval A B = ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      derivModes (derivModes A) 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * B 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- `∂_θ` of the polar table with replaced modes. -/
theorem approxEval_dθ_polar (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((polarTable b).dθ).approxEval A B = ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * (derivModes B) 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- The polar table over `sin β sin θ` with replaced modes. -/
theorem approxEval_polarDivSinβθ (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (divSinθ (divSinβ (polarTable b))).approxEval A B =
      ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * (divSinModes B) 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- `∂_θ` of the polar table over `sin β sin θ` with replaced modes. -/
theorem approxEval_dθ_polarDivSinβθ (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinθ (divSinβ (polarTable b))).dθ).approxEval A B =
      ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * (divSinModes (derivModes B)) 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ, approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- `∂_θ²` of the polar table over `sin β sin θ` with replaced modes. -/
theorem approxEval_dθ_dθ_polarDivSinβθ (b : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinθ (divSinβ (polarTable b))).dθ.dθ).approxEval A B =
      ∑ m : Fin (M + 1), ∑ l : Fin L, (b m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * (divSinModes (derivModes (derivModes B))) 1 (2 * j)) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ, approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_polarAngularTable]
  simp

/-- The swirl table with replaced modes. -/
theorem approxEval_swirl (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (swirlTable a).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 1) *
        B 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- `∂_β` of the swirl table with replaced modes. -/
theorem approxEval_dβ_swirl (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((swirlTable a).dβ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      derivModes A 1 (2 * m + 1) *
        B 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- `∂_β²` of the swirl table with replaced modes. -/
theorem approxEval_dβ_dβ_swirl (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((swirlTable a).dβ.dβ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      derivModes (derivModes A) 1 (2 * m + 1) *
        B 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- `∂_θ` of the swirl table with replaced modes. -/
theorem approxEval_dθ_swirl (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((swirlTable a).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 1) *
        (derivModes B) 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- The swirl table over `sin θ` with replaced modes. -/
theorem approxEval_swirlDivSinθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (divSinθ (swirlTable a)).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 1) *
        (divSinModes B) 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinθ_sum, divSinθ_smul, divSinθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- The swirl table over `sin β sin θ` with replaced modes. -/
theorem approxEval_swirlDivSinβθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (divSinθ (divSinβ (swirlTable a))).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        (divSinModes B) 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- `∂_θ` of the swirl table over `sin β sin θ` with replaced modes. -/
theorem approxEval_dθ_swirlDivSinβθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinθ (divSinβ (swirlTable a))).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        (divSinModes (derivModes B)) 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ, approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- `∂_θ²` of the swirl table over `sin β sin θ` with replaced modes. -/
theorem approxEval_dθ_dθ_swirlDivSinβθ (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((divSinθ (divSinβ (swirlTable a))).dθ.dθ).approxEval A B =
      ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      divSinModes A 1 (2 * m + 1) *
        (divSinModes (derivModes (derivModes B))) 1 (2 * l + 1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_divSinβ, approxEval_divSinθ, approxEval_dθ]
  rw [radialSineMode, approxEval_monomial_trigModes_zero_right, approxEval_swirlAngularMode]
  simp

/-- The pressure table with replaced modes. -/
theorem approxEval_pressure (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (pressureTable a).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 0 (2 * m + 1) *
        B 0 (2 * l) := by
  rw [pressureTable_eq_sum_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [radialCosineMode, approxEval_monomial_trigModes_zero_right, approxEval_pressureAngularMode]
  simp

/-- `∂_β` of the pressure table with replaced modes. -/
theorem approxEval_dβ_pressure (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((pressureTable a).dβ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      derivModes A 0 (2 * m + 1) *
        B 0 (2 * l) := by
  rw [pressureTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dβ]
  rw [radialCosineMode, approxEval_monomial_trigModes_zero_right, approxEval_pressureAngularMode]
  simp

/-- `∂_θ` of the pressure table with replaced modes. -/
theorem approxEval_dθ_pressure (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    ((pressureTable a).dθ).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 0 (2 * m + 1) *
        (derivModes B) 0 (2 * l) := by
  rw [pressureTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  rw [approxEval_sum_sum_smul_outer]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [approxEval_dθ]
  rw [radialCosineMode, approxEval_monomial_trigModes_zero_right, approxEval_pressureAngularMode]
  simp

end NavierStokes.SpectralProfile.CompactifiedTrig
