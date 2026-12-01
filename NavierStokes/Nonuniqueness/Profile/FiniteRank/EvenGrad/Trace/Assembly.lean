/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientTraceChecks
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedFieldRows
public import CAS.CEGA

/-!
# The summed squared gradient tables of the combined even fields from finite checks

The trace tests of the `β` rows (`traceRowCheck`) on the data rows of the 19 combined fields, their
moment checks (`traceMomentX`, `traceMomentS`, with the coefficient sums checked against
`combinedC0`), a cover by bands and the rational cell inequalities bound
`∑ₖ ∑_{p,q} G^{(k)}_{pq}(β, θ)²` on the quadrant (`sum_sq_gradientTrig_combined_le_of_checks`),
through the `171 × 1` table of all entries (`traceTables`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
open NavierStokes.Nonuniqueness.FiniteRank.EvenSup NavierStokes.Nonuniqueness.FiniteRank.EvenOp
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)

/-- The bound of the weighted coefficient sums of the combined fields. -/
def combinedC0 : ℕ := 914213347768112788346281928

/-- The trace tests of the row `r = (a, s, σ)` for the 19 combined fields. -/
def traceRowCheck (r : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble r.1 606 && gradientTraceNodesCheck 300 160 (2 ^ 299 - 2 ^ 272) trigTableLiteral612
    (fun k ↦ gradientFactorRow 606 300 150 trigTableLiteral606 r.1 175 300 612 (supRad k)
      (supPol k) (supSw k) thetaWideStored) 19 r.2.1 (612 / r.2.1 + 1) r.2.2

/-- The moment checks of the radial and polar arrays of the combined field `k`. -/
def traceMomentX (k : ℕ) (qs : ℕ → ℕ) : Bool :=
  coeffSumCheck 300 150 175 combinedC0 (supRad k) (supPol k) (supSw k) &&
    gradMomentCheckX 232 150 300 175 76 combinedC0 gradConvRho0 gradConvRho2 (supRad k)
      (supPol k) qs

/-- The moment checks of the swirl array of the combined field `k`. -/
def traceMomentS (k : ℕ) (qs : ℕ → ℕ) : Bool := gradMomentCheckS 150 300 175 76 (supSw k) qs

/-- The `171 × 1` table of the entries `(p, q)` of the trace tables of the combined fields. -/
def traceTables (i : Fin 171) (_ : Fin 1) : TrigPoly2 (2 * 300 + 5) (2 * 150 + 1) ℝ :=
  (combinedEvenField (i / 9)).gradientTrigTrace ⟨i % 9 / 3, by omega⟩ ⟨i % 3, by omega⟩

/-- Flatten the 19 fields and their nine gradient entries into 171 coordinates, with row-major
indices `(k, p, q)`. -/
theorem sum_fin171 (f : ℕ → Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 171, f (i / 9) ⟨i % 9 / 3, by omega⟩ ⟨i % 3, by omega⟩ =
      ∑ k ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3, f k p q := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ p : Fin 3, ∑ q : Fin 3, f k p q)]
  rw [← (finProdFinEquiv : Fin 19 × Fin 9 ≃ Fin (19 * 9)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin (3 * 3)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  have hk : ((finProdFinEquiv (k, finProdFinEquiv (p, q)) : Fin 171) : ℕ) / 9 = k := by
    simp [finProdFinEquiv]; omega
  have hp : ((finProdFinEquiv (k, finProdFinEquiv (p, q)) : Fin 171) : ℕ) % 9 / 3 = p := by
    simp [finProdFinEquiv]; omega
  have hq : ((finProdFinEquiv (k, finProdFinEquiv (p, q)) : Fin 171) : ℕ) % 3 = q := by
    simp [finProdFinEquiv]; omega
  have hp' : (⟨((finProdFinEquiv (k, finProdFinEquiv (p, q)) : Fin 171) : ℕ) % 9 / 3, by omega⟩ :
      Fin 3) = p := Fin.ext hp
  have hq' : (⟨((finProdFinEquiv (k, finProdFinEquiv (p, q)) : Fin 171) : ℕ) % 3, by omega⟩ :
      Fin 3) = q := Fin.ext hq
  rw [hp', hq', hk]

/-- Every combined even field has spatial scale 22. -/
theorem combinedEvenField_scale (k : ℕ) : (combinedEvenField k).scale = 22 := rfl

/-- The factor error of the combined fields in `2^-60` units plus one. -/
def etaCQ : ℚ := 2 ^ 60 * (8 * ((combinedC0 : ℚ) / 2 ^ 76) *
  (1 / 2 ^ 62 * 45150 + (1 + 1 / 2 ^ 62) * (1 / 2 ^ 46))) + 1

/-- The bound of the factor `8` of the combined fields. -/
def vbCQ : ℚ := 8 * ((combinedC0 : ℚ) / 2 ^ 76) * 45150

/-- The rational vertex bound of a band of the trace with target `σ`, with `√171 ≤ 13.08`. -/
def traceVertexQ (σ : ℕ) : ℚ :=
  ((σ + 1308 / 100 * (3 * etaCQ + 1 + vbCQ / 4)) / (2 ^ 60 * (8 * 22))) ^ 2

/-- The combined-field β stage fits its signed 175-bit slots, using the 19-field coefficient bound
and the weighted β-row sum. -/
theorem combinedFit₁ :
    2 * (∑ m ∈ range (300 + 1), gradientRho m) * (19 * (2 ^ 43 * 2 ^ 44)) < 2 ^ 175 := by
  rw [sum_range_gradientRho]; norm_num

set_option exponentiation.threshold 700 in
/-- The combined-field θ stage fits its signed 300-bit slots after the 150 angular terms at scale
`2^99`. -/
theorem combinedFit₂ : 2 * 150 * ((∑ m ∈ range (300 + 1), gradientRho m) *
    (19 * (2 ^ 43 * 2 ^ 44))) * 2 ^ 99 < 2 ^ 300 := by
  rw [sum_range_gradientRho]; norm_num

set_option exponentiation.threshold 700 in
/-- The summed squared tables of the combined fields at the nodes of a tested row. -/
theorem sum_sq_le_of_traceRowCheck {r : ℕ × ℕ × ℕ} (h : traceRowCheck r = true)
    (hst : 0 < r.2.1) {k : ℕ} (hk : r.2.1 * k ≤ 612)
    (hC : ∀ c < 19, coeffSumCheck 300 150 175 combinedC0 (supRad c) (supPol c) (supSw c) = true) :
    ∑ c ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3,
      ((combinedEvenField c).gradientTrig p q).eval ((r.1 : ℕ) * (Real.pi / (2 * 606)))
        (((r.2.1 * k : ℕ) : ℝ) * (Real.pi / (2 * 612))) ^ 2 ≤ (traceVertexQ r.2.2 : ℝ) := by
  simp only [traceRowCheck, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨ha, hc⟩ := h
  have hk' : k < 612 / r.2.1 + 1 := by
    have := (Nat.le_div_iff_mul_le hst).mpr (show k * r.2.1 ≤ 612 by rw [mul_comm]; exact hk)
    omega
  have hq := sum_sq_gradientTrig_le_of_gradientTraceNodesCheck combinedEvenField
    (sc := 22) (by norm_num) combinedEvenField_scale (nf := 19) combinedFit₁ combinedFit₂
    (fun c hc ↦ fieldRows_combinedEvenField hc) hC evenAngularRowsSoundWide (Tm := 45150)
    (em := 1 / 2 ^ 46) (by norm_num) (by norm_num) (fun κ hκ ↦ angularT_le hκ)
    (fun κ hκ ↦ angularErr_le hκ) (by norm_num) (by norm_num)
    NavierStokes.Nonuniqueness.FiniteRank.wordsSound_trigTableLiteral606
    NavierStokes.Nonuniqueness.FiniteRank.wordsSound_trigTableLiteral612 (by norm_num)
    (by rw [show 300 = 299 + 1 from rfl, slotBias_succ]; norm_num) (by norm_num [combinedC0])
    ha hc hk' hk
  rw [show ((r.1 : ℕ) : ℝ) * (Real.pi / (2 * 606)) = (r.1 : ℝ) * Real.pi / (2 * 606) by ring,
    show ((r.2.1 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)) =
      ((r.2.1 * k : ℕ) : ℝ) * Real.pi / (2 * 612) by ring]
  push_cast at hq ⊢
  refine hq.trans ?_
  have h171 : √(9 * 19 : ℝ) ≤ 1308 / 100 := by cega
  have hΔ : (0 : ℝ) ≤ 3 * (2 ^ 60 * gradientFactorError 76 combinedC0 45150 (1 / 2 ^ 46) + 1) +
      1 + 8 * ((combinedC0 : ℝ) / 2 ^ 76) * 45150 / 4 := by
    have := gradientFactorError_nonneg 76 combinedC0 (Tm := 45150) (em := 1 / 2 ^ 46)
      (by norm_num) (by norm_num)
    positivity
  have e : ((traceVertexQ r.2.2 : ℚ) : ℝ) = ((r.2.2 + 1308 / 100 * (3 * (2 ^ 60 *
      gradientFactorError 76 combinedC0 45150 (1 / 2 ^ 46) + 1) + 1 +
        8 * ((combinedC0 : ℝ) / 2 ^ 76) * 45150 / 4)) / (2 ^ 60 * (8 * 22))) ^ 2 := by
    simp only [traceVertexQ, etaCQ, vbCQ, gradientFactorError]
    push_cast
    ring
  rw [e]
  gcongr

set_option exponentiation.threshold 700 in
/-- Passing the combined trace moment checks bounds each of the four selected moments of every
trace-replaced gradient entry by its stored rational `momentQ`. -/
theorem moment_le_traceQ {c : ℕ} (hc : c < 19) {qs : ℕ → ℕ} (hMX : traceMomentX c qs = true)
    (hMS : traceMomentS c qs = true) (p q : Fin 3) {o : ℕ} (ho : o < 4) :
    ((combinedEvenField c).gradientTrigTrace p q).moment (gradMomA o) (gradMomB o) ≤
      (momentQ qs p q o : ℝ) := by
  simp only [traceMomentX, Bool.and_eq_true] at hMX
  have h := (combinedEvenField c).moment_le_of_gradMomentCheck (by norm_num [combinedEvenField])
    (fieldRows_combinedEvenField hc) hMX.1 gradConvRowsSound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hMX.2 hMS p q ho
  rw [combinedEvenField_scale] at h
  unfold momentQ
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The sums of the squared moment bounds of the 19 combined fields against `A₁, A₂, B₁², B₂²`. -/
def traceSumsCheck (qs : ℕ → ℕ → ℕ) (A₁ A₂ B₁ B₂ : ℚ) : Bool :=
  decide ((∑ c ∈ range 19, ∑ p ∈ range 3, ∑ q ∈ range 3, momentQ (qs c) p q 0 ^ 2) ≤ A₁) &&
  decide ((∑ c ∈ range 19, ∑ p ∈ range 3, ∑ q ∈ range 3, momentQ (qs c) p q 2 ^ 2) ≤ A₂) &&
  decide ((∑ c ∈ range 19, ∑ p ∈ range 3, ∑ q ∈ range 3, momentQ (qs c) p q 1 ^ 2) ≤ B₁ ^ 2) &&
  decide ((∑ c ∈ range 19, ∑ p ∈ range 3, ∑ q ∈ range 3, momentQ (qs c) p q 3 ^ 2) ≤ B₂ ^ 2) &&
  decide (0 ≤ B₁) && decide (0 ≤ B₂)

private theorem cast_sum_traceQ (f : ℕ → ℕ → ℕ → ℚ) :
    ((∑ c ∈ range 19, ∑ p ∈ range 3, ∑ q ∈ range 3, f c p q : ℚ) : ℝ) =
      ∑ i : Fin 171, ((f (i / 9) (i % 9 / 3) (i % 3) : ℚ) : ℝ) := by
  have h := sum_fin171 (fun c (p q : Fin 3) ↦ ((f c p q : ℚ) : ℝ))
  simp only at h
  rw [h]
  push_cast
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q ∈ range 3, ((f c p q : ℚ) : ℝ))]
  exact sum_congr rfl fun p _ ↦ (Fin.sum_univ_eq_sum_range (fun q ↦ ((f c p q : ℚ) : ℝ)) 3).symm

/-- **The summed squared gradient tables of the combined even fields from finite checks.** -/
theorem sum_sq_gradientTrig_combined_le_of_checks {qs : ℕ → ℕ → ℕ}
    (hMX : ∀ c < 19, traceMomentX c (qs c) = true) (hMS : ∀ c < 19, traceMomentS c (qs c) = true)
    {rows : List (ℕ × ℕ × ℕ)} (hrows : rows.all traceRowCheck = true)
    {bands : List (ℕ × ℕ × ℕ × ℕ)} {sigmas : List (ℕ × ℕ)}
    (hcov : bandsCover 606 612 bands = true) (hin : bandRowsCheck bands sigmas rows = true)
    {A₁ A₂ B₁ B₂ ρ : ℚ} (hsums : traceSumsCheck qs A₁ A₂ B₁ B₂ = true) (hρ : 0 ≤ ρ)
    (hcell : bands.all (fun b ↦ cellCheck 606 612 A₁ A₂ B₁ B₂ ρ
      (traceVertexQ ((sigmas.lookup b.1).getD 0)) b) = true) :
    ∀ β ∈ Set.Icc 0 (Real.pi / 2), ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      ∑ c ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3,
        ((combinedEvenField c).gradientTrig p q).eval β θ ^ 2 ≤ (ρ : ℝ) ^ 2 := by
  intro β hβ θ hθ
  simp only [traceSumsCheck, Bool.and_eq_true, decide_eq_true_eq] at hsums
  obtain ⟨⟨⟨⟨⟨hA₁, hA₂⟩, hB₁⟩, hB₂⟩, hB₁0⟩, hB₂0⟩ := hsums
  have hA₁0 : (0 : ℚ) ≤ A₁ := le_trans (by positivity) hA₁
  have hA₂0 : (0 : ℚ) ≤ A₂ := le_trans (by positivity) hA₂
  have hC : ∀ c < 19, coeffSumCheck 300 150 175 combinedC0 (supRad c) (supPol c) (supSw c) =
      true := fun c hc ↦ by
    have := hMX c hc
    simp only [traceMomentX, Bool.and_eq_true] at this
    exact this.1
  have hmom : ∀ (i : Fin 171) (o : ℕ), o < 4 →
      (traceTables i 0).moment (gradMomA o) (gradMomB o) ≤
        (momentQ (qs (i / 9)) (i % 9 / 3) (i % 3) o : ℝ) := fun i o ho ↦
    moment_le_traceQ (c := i / 9) (by omega) (hMX _ (by omega)) (hMS _ (by omega))
      ⟨i % 9 / 3, by omega⟩ ⟨i % 3, by omega⟩ ho
  have hθ' : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hq := quadForm_le_of_bands traceTables
    (R1 := fun i _ ↦ (momentQ (qs (i / 9)) (i % 9 / 3) (i % 3) 0 : ℝ))
    (R2 := fun i _ ↦ (momentQ (qs (i / 9)) (i % 9 / 3) (i % 3) 1 : ℝ))
    (S1 := fun i _ ↦ (momentQ (qs (i / 9)) (i % 9 / 3) (i % 3) 2 : ℝ))
    (S2 := fun i _ ↦ (momentQ (qs (i / 9)) (i % 9 / 3) (i % 3) 3 : ℝ))
    (fun i k ↦ by fin_cases k; exact hmom i 0 (by norm_num))
    (fun i k ↦ by fin_cases k; exact hmom i 1 (by norm_num))
    (fun i k ↦ by fin_cases k; exact hmom i 2 (by norm_num))
    (fun i k ↦ by fin_cases k; exact hmom i 3 (by norm_num))
    (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) ?_ ?_ (by exact_mod_cast hB₁0) ?_
    (by exact_mod_cast hB₂0) ?_ (N := 606) (P := 612) (by norm_num) (by norm_num) hcov
    (fun b ↦ (traceVertexQ ((sigmas.lookup b.1).getD 0) : ℝ)) (ρ := ρ) (fun b hb ↦ ?_)
    (fun b hb i hi k hk u ↦ ?_) hβ hθ (fun _ ↦ 1)
  · simp only [quadForm, Fin.sum_univ_one, one_mul, one_pow, mul_one] at hq
    have e := sum_fin171 (fun c p q ↦ ((combinedEvenField c).gradientTrigTrace p q).eval β θ ^ 2)
    simp only [traceTables] at hq
    rw [e] at hq
    refine le_of_eq_of_le (sum_congr rfl fun c hc ↦ sum_congr rfl fun p _ ↦ sum_congr rfl
      fun q _ ↦ ?_) hq
    rw [(combinedEvenField c).eval_gradientTrigTrace (by norm_num [combinedEvenField]) hβ hθ']
  · have := cast_sum_traceQ (fun c p q ↦ momentQ (qs c) p q 0 ^ 2)
    simp only [Fin.sum_univ_one]
    push_cast at this ⊢
    rw [← this]; exact_mod_cast hA₁
  · have := cast_sum_traceQ (fun c p q ↦ momentQ (qs c) p q 2 ^ 2)
    simp only [Fin.sum_univ_one]
    push_cast at this ⊢
    rw [← this]; exact_mod_cast hA₂
  · have := cast_sum_traceQ (fun c p q ↦ momentQ (qs c) p q 1 ^ 2)
    simp only [Fin.sum_univ_one]
    push_cast at this ⊢
    rw [← this]; exact_mod_cast hB₁
  · have := cast_sum_traceQ (fun c p q ↦ momentQ (qs c) p q 3 ^ 2)
    simp only [Fin.sum_univ_one]
    push_cast at this ⊢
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
    have hv := sum_sq_le_of_traceRowCheck hr hst' (k := b.2.2.2 / r.2.1 * k)
      (by rw [hkk]; exact hk') hC
    rw [hkk, hra] at hv
    have hv' := hv.trans (show (traceVertexQ r.2.2 : ℝ) ≤
        (traceVertexQ ((sigmas.lookup b.1).getD 0) : ℝ) by
      have : (r.2.2 : ℚ) ≤ ((sigmas.lookup b.1).getD 0 : ℕ) := by exact_mod_cast hrσ
      have h0 : (0 : ℚ) ≤ 1308 / 100 * (3 * etaCQ + 1 + vbCQ / 4) := by
        unfold etaCQ vbCQ; positivity
      unfold traceVertexQ
      exact_mod_cast (by gcongr : ((r.2.2 + 1308 / 100 * (3 * etaCQ + 1 + vbCQ / 4)) /
        (2 ^ 60 * (8 * 22)) : ℚ) ^ 2 ≤ ((((sigmas.lookup b.1).getD 0 : ℕ) + 1308 / 100 *
          (3 * etaCQ + 1 + vbCQ / 4)) / (2 ^ 60 * (8 * 22)) : ℚ) ^ 2))
    have hβn : ((b.1 + b.2.2.1 * i : ℕ) : ℝ) * (Real.pi / (2 * 606)) ∈
        Set.Icc 0 (Real.pi / 2) := by
      have := mem_Icc_beta_node (N := 606) (by norm_num) (show b.1 + b.2.2.1 * i ≤ 606 by
          have h := hr
          simp only [traceRowCheck, Bool.and_eq_true, Nat.ble_eq] at h
          rw [← hra]; exact h.1)
      rw [show ((b.1 + b.2.2.1 * i : ℕ) : ℝ) * (Real.pi / (2 * 606)) =
        ((b.1 + b.2.2.1 * i : ℕ) : ℝ) * Real.pi / (2 * 606) by ring]
      exact_mod_cast this
    have hθn : ((b.2.2.2 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)) ∈ Set.Icc 0 Real.pi := by
      rw [show ((b.2.2.2 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)) =
        ((b.2.2.2 * k : ℕ) : ℝ) * Real.pi / (2 * 612) by ring]
      exact mem_Icc_theta_node (by norm_num) hk'
    simp only [quadForm, Fin.sum_univ_one, traceTables, Nat.cast_ofNat]
    have e := sum_fin171 (fun c p q ↦ (u 0 * ((combinedEvenField c).gradientTrigTrace p q).eval
      (((b.1 + b.2.2.1 * i : ℕ) : ℝ) * (Real.pi / (2 * 606)))
        (((b.2.2.2 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)))) ^ 2)
    rw [e]
    have e2 : ∀ c ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3, (u 0 *
        ((combinedEvenField c).gradientTrigTrace p q).eval
          (((b.1 + b.2.2.1 * i : ℕ) : ℝ) * (Real.pi / (2 * 606)))
          (((b.2.2.2 * k : ℕ) : ℝ) * (Real.pi / (2 * 612)))) ^ 2 =
        u 0 ^ 2 * ∑ p : Fin 3, ∑ q : Fin 3, ((combinedEvenField c).gradientTrig p q).eval
          (((b.1 + b.2.2.1 * i : ℕ) : ℝ) * (Real.pi / (2 * 606)))
          (((b.2.2.2 * k : ℕ) : ℝ) * (Real.pi / (2 * 612))) ^ 2 := fun c _ ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [(combinedEvenField c).eval_gradientTrigTrace (by norm_num [combinedEvenField]) hβn hθn]
      ring
    rw [sum_congr rfl e2, ← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right hv' (sq_nonneg _)

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
