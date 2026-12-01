/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientCover
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientConvRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Fields

/-!
# The operator norm of the gradient of a stored even field from finite checks

The node tests of the `β` rows of a stored even field (`evenOpRowCheck`), its moment checks
(`evenOpMomentX`, `evenOpMomentS`), a cover by bands whose vertex rows are among the tested rows
and the rational cell inequalities give a bound `ρ` of the operator norm of the derivative of
its velocity off the origin (`norm_fderiv_storedEvenField_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)

/-- The node tests of the row `r = (a, s, σ)` of the stored even field `j`. -/
def evenOpRowCheck (j : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble r.1 606 && gradientNodesCheck 233 120 0 trigTableLiteral612
    (gradientFactorRow 606 300 150 trigTableLiteral606 r.1 127 233 612 (evenRad j) (evenPol j)
      (evenSw j) thetaRow) r.2.1 (612 / r.2.1 + 1) r.2.2

/-- The moment checks of the radial and polar arrays of the stored even field `j`. -/
def evenOpMomentX (j : ℕ) (qs : ℕ → ℕ) : Bool :=
  gradMomentCheckX 232 150 300 127 36 coeffBound gradConvRho0 gradConvRho2 (evenRad j)
    (evenPol j) qs

/-- The moment checks of the swirl array of the stored even field `j`. -/
def evenOpMomentS (j : ℕ) (qs : ℕ → ℕ) : Bool := gradMomentCheckS 150 300 127 36 (evenSw j) qs

/-- The moment bound `qs (4 (3 p + q) + o) / (2^30 · 176)` in rationals. -/
def momentQ (qs : ℕ → ℕ) (p q o : ℕ) : ℚ := (qs (4 * (3 * p + q) + o) : ℚ) / (2 ^ 30 * 176)

/-- The sums of the squared moment bounds against `A₁, A₂` and `B₁², B₂²`. -/
def momentSumsCheck (qs : ℕ → ℕ) (A₁ A₂ B₁ B₂ : ℚ) : Bool :=
  decide ((∑ p ∈ range 3, ∑ q ∈ range 3, momentQ qs p q 0 ^ 2) ≤ A₁) &&
  decide ((∑ p ∈ range 3, ∑ q ∈ range 3, momentQ qs p q 2 ^ 2) ≤ A₂) &&
  decide ((∑ p ∈ range 3, ∑ q ∈ range 3, momentQ qs p q 1 ^ 2) ≤ B₁ ^ 2) &&
  decide ((∑ p ∈ range 3, ∑ q ∈ range 3, momentQ qs p q 3 ^ 2) ≤ B₂ ^ 2) &&
  decide (0 ≤ B₁) && decide (0 ≤ B₂)

/-- The factor error of the stored fields in `2^-60` units plus one. -/
def etaQ : ℚ := 2 ^ 60 * (8 * ((coeffBound : ℚ) / 2 ^ 36) *
  (1 / 2 ^ 62 * 45150 + (1 + 1 / 2 ^ 62) * (1 / 2 ^ 46))) + 1

/-- The bound of the factor `8` of the stored fields. -/
def vbQ : ℚ := 8 * ((coeffBound : ℚ) / 2 ^ 36) * 45150

/-- The rational vertex bound of a band with target `σ`. -/
def vertexQ (σ : ℕ) : ℚ := gradientVertexBoundQ σ etaQ vbQ 22

/-- Each of the seven angular coefficient budgets is at most 45150. -/
theorem angularT_le {κ : ℕ} (hκ : κ < 7) : (angularT κ : ℝ) ≤ 45150 := by
  interval_cases κ <;> norm_num [angularT]

set_option exponentiation.threshold 700 in
/-- The combined word, truncation and angular-rounding error is at most `2^-46` for each of the
seven angular kinds. -/
theorem angularErr_le {κ : ℕ} (hκ : κ < 7) :
    (angularT κ : ℝ) / 2 ^ 62 + 2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +
      2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ ≤ 1 / 2 ^ 46 := by
  interval_cases κ <;> norm_num [angularT, angularShift, angularDenExp]

/-- The rational vertex budget equals the real gradient vertex bound with factor scale `2^60`,
spatial scale 22 and the stored error constants. -/
theorem cast_vertexQ (σ : ℕ) : ((vertexQ σ : ℚ) : ℝ) = gradientVertexBound σ
    (2 ^ 60 * gradientFactorError 36 coeffBound 45150 (1 / 2 ^ 46) + 1)
    (8 * ((coeffBound : ℝ) / 2 ^ 36) * 45150) 22 := by
  rw [vertexQ, cast_gradientVertexBoundQ]
  simp only [etaQ, vbQ, gradientFactorError]
  push_cast
  ring_nf

set_option exponentiation.threshold 700 in
/-- Passing the stored-field moment checks bounds each of the four selected moments of every
trace-replaced gradient entry by its rational `momentQ`. -/
theorem moment_le_momentQ (j : Fin 19) {qs : ℕ → ℕ} (hMX : evenOpMomentX j qs = true)
    (hMS : evenOpMomentS j qs = true) (p q : Fin 3) {o : ℕ} (ho : o < 4) :
    ((storedEvenField j).gradientTrigTrace p q).moment (gradMomA o) (gradMomB o) ≤
      (momentQ qs p q o : ℝ) := by
  have h := (storedEvenField j).moment_le_of_gradMomentCheck (storedEvenField_scale_pos j)
    (fieldRows j) (coeffSum j) gradConvRowsSound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hMX hMS p q ho
  rw [storedEvenField_scale] at h
  unfold momentQ
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The stored-field β stage fits its signed 127-bit slots under coefficient bound `2^44`. -/
theorem storedFit₁ : 2 * (∑ m ∈ range (300 + 1), gradientRho m) * 2 ^ 44 < 2 ^ 127 := by
  rw [sum_range_gradientRho]; norm_num

/-- The stored-field θ stage fits its signed 233-bit slots after summing 150 angular terms at scale
`2^99`. -/
theorem storedFit₂ :
    2 * 150 * ((∑ m ∈ range (300 + 1), gradientRho m) * 2 ^ 44) * 2 ^ 99 < 2 ^ 233 := by
  rw [sum_range_gradientRho]; norm_num

set_option exponentiation.threshold 700 in
/-- The quadratic form of the trace tables at the nodes of a tested row. -/
theorem quadForm_le_of_evenOpRowCheck (j : Fin 19) {r : ℕ × ℕ × ℕ}
    (h : evenOpRowCheck j r = true) (hst : 0 < r.2.1) {k : ℕ} (hk : r.2.1 * k ≤ 612)
    (u : Fin 3 → ℝ) :
    quadForm (storedEvenField j).gradientTrigTrace ((r.1 : ℕ) * (Real.pi / (2 * 606)))
      (((r.2.1 * k : ℕ) : ℝ) * (Real.pi / (2 * 612))) u ≤
        (vertexQ r.2.2 : ℝ) * ∑ i, u i ^ 2 := by
  simp only [evenOpRowCheck, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨ha, hc⟩ := h
  have hs := storedEvenField_scale_pos j
  have hk' : k < 612 / r.2.1 + 1 := by
    have := (Nat.le_div_iff_mul_le hst).mpr (show k * r.2.1 ≤ 612 by rw [mul_comm]; exact hk)
    omega
  have hq := quadForm_le_of_gradientNodesCheck (storedEvenField j) hs storedFit₁
    storedFit₂ (fieldRows j) (coeffSum j) evenAngularRowsSound (Tm := 45150)
    (em := 1 / 2 ^ 46) (by norm_num) (by norm_num) (fun κ hκ ↦ angularT_le hκ)
    (fun κ hκ ↦ angularErr_le hκ) (by norm_num) (by norm_num)
    NavierStokes.Nonuniqueness.FiniteRank.wordsSound_trigTableLiteral606
    NavierStokes.Nonuniqueness.FiniteRank.wordsSound_trigTableLiteral612 (by norm_num)
    (by rw [show 233 = 232 + 1 from rfl, slotBias_succ]; norm_num) (by norm_num [coeffBound]) ha hc
    hk' hk u
  rw [storedEvenField_scale] at hq
  have hβ : (r.1 : ℝ) * Real.pi / (2 * 606) ∈ Set.Icc 0 (Real.pi / 2) := by
    have := mem_Icc_beta_node (N := 606) (by norm_num) ha
    push_cast at this ⊢
    exact this
  have hθ : ((r.2.1 * k : ℕ) : ℝ) * Real.pi / (2 * 612) ∈ Set.Icc 0 Real.pi :=
    mem_Icc_theta_node (by norm_num) hk
  rw [show ((r.1 : ℕ) : ℝ) * (Real.pi / (2 * 606)) = (r.1 : ℝ) * Real.pi / (2 * 606) by ring,
    show ((r.2.1 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)) =
      ((r.2.1 * k : ℕ) : ℝ) * Real.pi / (2 * 612) by ring,
    (storedEvenField j).quadForm_gradientTrigTrace hs hβ hθ, cast_vertexQ]
  push_cast at hq ⊢
  exact hq

private theorem sum_fin_three_three (f : ℕ → ℕ → ℚ) :
    ((∑ p ∈ range 3, ∑ q ∈ range 3, f p q : ℚ) : ℝ) =
      ∑ p : Fin 3, ∑ q : Fin 3, ((f p q : ℚ) : ℝ) := by
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q ∈ range 3, ((f p q : ℚ) : ℝ))]
  exact sum_congr rfl fun p _ ↦ (Fin.sum_univ_eq_sum_range (fun q ↦ ((f p q : ℚ) : ℝ)) 3).symm

/-- **The operator norm of the gradient of a stored even field from finite checks.** -/
theorem norm_fderiv_storedEvenField_le (j : Fin 19) {qs : ℕ → ℕ}
    (hMX : evenOpMomentX j qs = true) (hMS : evenOpMomentS j qs = true)
    {rows : List (ℕ × ℕ × ℕ)} (hrows : rows.all (evenOpRowCheck j) = true)
    {bands : List (ℕ × ℕ × ℕ × ℕ)} {sigmas : List (ℕ × ℕ)}
    (hcov : bandsCover 606 612 bands = true) (hin : bandRowsCheck bands sigmas rows = true)
    {A₁ A₂ B₁ B₂ ρ : ℚ} (hsums : momentSumsCheck qs A₁ A₂ B₁ B₂ = true) (hρ : 0 ≤ ρ)
    (hcell : bands.all (fun b ↦ cellCheck 606 612 A₁ A₂ B₁ B₂ ρ
      (vertexQ ((sigmas.lookup b.1).getD 0)) b) = true) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField j).cartesianVelocity x‖ ≤ ρ := by
  set B := storedEvenField j
  have hs : 0 < B.scale := storedEvenField_scale_pos j
  simp only [momentSumsCheck, Bool.and_eq_true, decide_eq_true_eq] at hsums
  obtain ⟨⟨⟨⟨⟨hA₁, hA₂⟩, hB₁⟩, hB₂⟩, hB₁0⟩, hB₂0⟩ := hsums
  have hA₁0 : (0 : ℚ) ≤ A₁ := le_trans (by positivity) hA₁
  have hA₂0 : (0 : ℚ) ≤ A₂ := le_trans (by positivity) hA₂
  have hmom := moment_le_momentQ j hMX hMS
  have hband : ∀ β ∈ Set.Icc 0 (Real.pi / 2), ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      ∀ u : Fin 3 → ℝ, quadForm B.gradientTrigTrace β θ u ≤ (ρ : ℝ) ^ 2 * ∑ k, u k ^ 2 := by
    intro β hβ θ hθ u
    refine quadForm_le_of_bands B.gradientTrigTrace
      (R1 := fun p q ↦ (momentQ qs p q 0 : ℝ)) (R2 := fun p q ↦ (momentQ qs p q 1 : ℝ))
      (S1 := fun p q ↦ (momentQ qs p q 2 : ℝ)) (S2 := fun p q ↦ (momentQ qs p q 3 : ℝ))
      (fun p q ↦ hmom p q (o := 0) (by norm_num)) (fun p q ↦ hmom p q (o := 1) (by norm_num))
      (fun p q ↦ hmom p q (o := 2) (by norm_num)) (fun p q ↦ hmom p q (o := 3) (by norm_num))
      (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) ?_ ?_ (by exact_mod_cast hB₁0) ?_
      (by exact_mod_cast hB₂0) ?_ (N := 606) (P := 612) (by norm_num) (by norm_num) hcov
      (fun b ↦ (vertexQ ((sigmas.lookup b.1).getD 0) : ℝ)) (ρ := ρ) (fun b hb ↦ ?_)
      (fun b hb i hi k hk u ↦ ?_) hβ hθ u
    · have := sum_fin_three_three (fun p q ↦ momentQ qs p q 0 ^ 2)
      push_cast at this
      rw [← this]; exact_mod_cast hA₁
    · have := sum_fin_three_three (fun p q ↦ momentQ qs p q 2 ^ 2)
      push_cast at this
      rw [← this]; exact_mod_cast hA₂
    · have := sum_fin_three_three (fun p q ↦ momentQ qs p q 1 ^ 2)
      push_cast at this
      rw [← this]; exact_mod_cast hB₁
    · have := sum_fin_three_three (fun p q ↦ momentQ qs p q 3 ^ 2)
      push_cast at this
      rw [← this]; exact_mod_cast hB₂
    · exact cell_of_cellCheck hA₁0 hA₂0 hB₁0 hB₂0 hρ (List.all_eq_true.mp hcell b hb)
    · obtain ⟨r, hmem, hra, hrst, hrσ⟩ := mem_rows_of_bandRowsCheck hin hb hi
      have hr := List.all_eq_true.mp hrows r hmem
      have hst : 0 < b.2.2.2 :=
        (isWellFormedBand_spec (isWellFormedBand_of_mem_bandsCover hcov hb)).2.2.2.1
      have hst' : 0 < r.2.1 := Nat.pos_of_dvd_of_pos hrst hst
      have hk' : b.2.2.2 * k ≤ 612 := by
        have := (Nat.le_div_iff_mul_le hst).mp hk
        rw [mul_comm]; exact this
      have hkk : r.2.1 * (b.2.2.2 / r.2.1 * k) = b.2.2.2 * k := by
        rw [← mul_assoc, Nat.mul_div_cancel' hrst]
      have hq := quadForm_le_of_evenOpRowCheck j hr hst' (k := b.2.2.2 / r.2.1 * k)
        (by rw [hkk]; exact hk') u
      rw [hkk, hra] at hq
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact_mod_cast gradientVertexBoundQ_mono hrσ (by unfold etaQ; positivity)
        (by unfold vbQ; positivity) (by norm_num)
  refine B.norm_fderiv_cartesianVelocity_le_of_quadForm_le hs (by exact_mod_cast hρ)
    (fun β hβ θ hθ u ↦ ?_) hx
  rw [← B.quadForm_gradientTrigTrace hs hβ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩]
  exact hband β hβ θ hθ u

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
