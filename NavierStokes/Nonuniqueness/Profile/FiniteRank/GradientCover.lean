/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMomentChecks
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bands
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The operator norm of the gradient from node tests, moments and bands

The cell inequality of a band with the rational upper bound `31416 / 10000` of `π` is a rational
check (`cellCheck`) that implies the inequality with `π` (`cell_of_cellCheck`). The rational
vertex bound `gradientVertexBoundQ` casts to `gradientVertexBound`. A list of node tests of
`β` rows contains the vertex rows of every band when `bandRowsCheck` passes.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- The rational upper bound `3.1416` of `π`. -/
def piUpper : ℚ := 31416 / 10000

/-- The rational cover constant `piUpper = 3.1416` is an upper bound for π. -/
theorem pi_le_piUpper : Real.pi ≤ (piUpper : ℝ) := by
  have := Real.pi_lt_d4
  rw [piUpper]; push_cast; linarith

/-- The cell inequality of a band at `π = 3.1416`. -/
def cellCheck (N P : ℕ) (A₁ A₂ B₁ B₂ ρ V : ℚ) (band : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (V + ((band.2.2.1 * piUpper / (2 * N)) ^ 2 * A₁ +
      (band.2.2.2 * piUpper / (2 * P)) ^ 2 * A₂) / 4 +
    ((band.2.2.1 * piUpper / (2 * N)) ^ 2 * B₁ + (band.2.2.2 * piUpper / (2 * P)) ^ 2 * B₂) /
      4 * ρ ≤ ρ ^ 2) &&
  decide (((band.2.2.1 * piUpper / (2 * N)) ^ 2 * B₁ +
    (band.2.2.2 * piUpper / (2 * P)) ^ 2 * B₂) / 4 < ρ)

/-- A passing rational cell check gives the two real interpolation inequalities: the corrected
vertex bound is at most `ρ²`, and the quadratic error coefficient is strictly below `ρ`. -/
theorem cell_of_cellCheck {N P : ℕ} {A₁ A₂ B₁ B₂ ρ V : ℚ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hρ : 0 ≤ ρ) {band : ℕ × ℕ × ℕ × ℕ}
    (h : cellCheck N P A₁ A₂ B₁ B₂ ρ V band = true) :
    (V : ℝ) + (((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 * A₁ +
        ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 * A₂) / 4 +
      (((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 * B₁ +
        ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 * B₂) / 4 * ρ ≤ (ρ : ℝ) ^ 2 ∧
    (((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 * B₁ +
      ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 * B₂) / 4 < ρ := by
  simp only [cellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((V + ((band.2.2.1 * piUpper / (2 * N)) ^ 2 * A₁ +
      (band.2.2.2 * piUpper / (2 * P)) ^ 2 * A₂) / 4 +
    ((band.2.2.1 * piUpper / (2 * N)) ^ 2 * B₁ + (band.2.2.2 * piUpper / (2 * P)) ^ 2 * B₂) /
      4 * ρ : ℚ) : ℝ) ≤ ((ρ ^ 2 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((((band.2.2.1 * piUpper / (2 * N)) ^ 2 * B₁ +
    (band.2.2.2 * piUpper / (2 * P)) ^ 2 * B₂) / 4 : ℚ) : ℝ) < ((ρ : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have hp := pi_le_piUpper
  have hp0 := Real.pi_pos.le
  have hN : (0 : ℝ) ≤ 2 * N := by positivity
  have hP : (0 : ℝ) ≤ 2 * P := by positivity
  have e1 : ((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 ≤
      ((band.2.2.1 : ℝ) * (piUpper : ℝ) / (2 * N)) ^ 2 := by
    rw [mul_div_assoc']
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) hN) 2
  have e2 : ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 ≤
      ((band.2.2.2 : ℝ) * (piUpper : ℝ) / (2 * P)) ^ 2 := by
    rw [mul_div_assoc']
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) hP) 2
  have hA₁' : (0 : ℝ) ≤ A₁ := by exact_mod_cast hA₁
  have hA₂' : (0 : ℝ) ≤ A₂ := by exact_mod_cast hA₂
  have hB₁' : (0 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
  have hB₂' : (0 : ℝ) ≤ B₂ := by exact_mod_cast hB₂
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have eB : (((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 * B₁ +
      ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 * B₂) / 4 ≤
      (((band.2.2.1 : ℝ) * (piUpper : ℝ) / (2 * N)) ^ 2 * B₁ +
        ((band.2.2.2 : ℝ) * (piUpper : ℝ) / (2 * P)) ^ 2 * B₂) / 4 := by
    gcongr
  have eA : (((band.2.2.1 : ℝ) * (Real.pi / (2 * N))) ^ 2 * A₁ +
      ((band.2.2.2 : ℝ) * (Real.pi / (2 * P))) ^ 2 * A₂) / 4 ≤
      (((band.2.2.1 : ℝ) * (piUpper : ℝ) / (2 * N)) ^ 2 * A₁ +
        ((band.2.2.2 : ℝ) * (piUpper : ℝ) / (2 * P)) ^ 2 * A₂) / 4 := by
    gcongr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right eB hρ']
  · linarith

/-- The vertex bound `((σ + 3 (3η + 1 + V/4)) / (2^60 · 8 s))²` in rationals. -/
def gradientVertexBoundQ (σ : ℕ) (η V s : ℚ) : ℚ :=
  ((σ + 3 * (3 * η + 1 + V / 4)) / (2 ^ 60 * (8 * s))) ^ 2

/-- Casting the rational gradient vertex budget gives its real-valued specification. -/
theorem cast_gradientVertexBoundQ (σ : ℕ) (η V s : ℚ) :
    ((gradientVertexBoundQ σ η V s : ℚ) : ℝ) = gradientVertexBound σ η V s := by
  unfold gradientVertexBoundQ gradientVertexBound
  push_cast
  ring

/-- Every vertex row `a₀ + s i` of every band is among the rows `(a, t', σ')` with `t' ∣ t` and
`σ' ≤ σ`, for `σ` the value of the band in `sigmas`. -/
def bandRowsCheck (bands : List (ℕ × ℕ × ℕ × ℕ)) (sigmas : List (ℕ × ℕ))
    (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  bands.all fun b ↦ natAll ((b.2.1 - b.1) / b.2.2.1 + 1) fun i ↦
    rows.any fun r ↦ (r.1 == b.1 + b.2.2.1 * i) && (b.2.2.2 % r.2.1 == 0) &&
      Nat.ble r.2.2 ((sigmas.lookup b.1).getD 0)

/-- A passing band-row check supplies each required β row with a θ stride dividing the band stride
and a vertex budget no larger than its band budget. -/
theorem mem_rows_of_bandRowsCheck {bands : List (ℕ × ℕ × ℕ × ℕ)} {sigmas : List (ℕ × ℕ)}
    {rows : List (ℕ × ℕ × ℕ)} (h : bandRowsCheck bands sigmas rows = true)
    {b : ℕ × ℕ × ℕ × ℕ} (hb : b ∈ bands) {i : ℕ} (hi : i ≤ (b.2.1 - b.1) / b.2.2.1) :
    ∃ r ∈ rows, r.1 = b.1 + b.2.2.1 * i ∧ r.2.1 ∣ b.2.2.2 ∧
      r.2.2 ≤ (sigmas.lookup b.1).getD 0 := by
  have h1 := List.all_eq_true.mp h b hb
  have h2 := natAll_spec h1 (show i < (b.2.1 - b.1) / b.2.2.1 + 1 by omega)
  obtain ⟨r, hr, hr'⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hr'
  exact ⟨r, hr, hr'.1.1, Nat.dvd_of_mod_eq_zero hr'.1.2, hr'.2⟩

/-- The rational gradient vertex budget is monotone in its integer vertex threshold for nonnegative
errors and positive spatial scale. -/
theorem gradientVertexBoundQ_mono {σ σ' : ℕ} (h : σ ≤ σ') {η V s : ℚ} (hη : 0 ≤ η) (hV : 0 ≤ V)
    (hs : 0 < s) : gradientVertexBoundQ σ η V s ≤ gradientVertexBoundQ σ' η V s := by
  unfold gradientVertexBoundQ
  have : (σ : ℚ) ≤ σ' := by exact_mod_cast h
  gcongr

/-- Every band in a passing suffix cover satisfies the band well-formedness check. -/
theorem isWellFormedBand_of_mem_bandsCoverFrom {N P : ℕ} :
    ∀ {a : ℕ} {bands : List (ℕ × ℕ × ℕ × ℕ)}, bandsCoverFrom N P a bands = true →
      ∀ b ∈ bands, isWellFormedBand P b = true
  | _, [], _, b, hb => absurd hb (List.not_mem_nil)
  | _, band :: rest, h, b, hb => by
    simp only [bandsCoverFrom, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1.2
    · exact isWellFormedBand_of_mem_bandsCoverFrom h.2 b hb'

/-- Every band in a passing full cover satisfies the band well-formedness check. -/
theorem isWellFormedBand_of_mem_bandsCover {N P : ℕ} {bands : List (ℕ × ℕ × ℕ × ℕ)}
    (h : bandsCover N P bands = true) {b : ℕ × ℕ × ℕ × ℕ} (hb : b ∈ bands) :
    isWellFormedBand P b = true :=
  isWellFormedBand_of_mem_bandsCoverFrom h b hb

end NavierStokes.Nonuniqueness.FiniteRank
