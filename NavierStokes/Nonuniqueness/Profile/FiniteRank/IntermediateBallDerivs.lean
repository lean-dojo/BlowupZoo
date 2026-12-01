/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorBound
public import NavierStokes.Nonuniqueness.Ball.QGram.GramIntegrand
public import PDE.Analysis.SpecialFunctions.Trigonometric.ArctanTrigBounds
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bounds
public import NavierStokes.Nonuniqueness.Ball.QMatrix.RemainderBounds

/-!
# The intermediate fields along the radius

On the meridian at radius `r > 0`, `β = arctan (r / 22)`, the frame component `k` of the table
field of the intermediate table `j` is `cos² β / sin β · T_k(β, θ)` with
`T_k(β, θ) = ∑_l A_{jkl}(β) Θ_{k,l}(θ)` and `A_{jkl}(β) = ∑_m C_{jkml} 2^{-30} cos (2mβ)`
(`interTerms`). Since `r = 22 tan β`, the factors that enter the radial integrand of the ball
rule are smooth in `r`:

* `r² · ⟪e_k, P⟫ = ∑_l R_{jkl}(r) Θ_{k,l}(θ)` with `R_{jkl}(r) = 22 r cos β A_{jkl}(β)`;
* `r² ∫₀^π ∑_k ⟪e_k, P⟫² sin θ = interPPRadial j r`, a sum of the constant angular integrals
  `∫₀^π Θ_{k,l} Θ_{k,l'} sin θ` (at most `2`) times `484 cos² β A_{jkl}(β) A_{jkl'}(β)`
  (`sq_mul_integral_tableField_sq_eq`).

Both are trigonometric sums in `β`, so the derivative bounds of sums in `arctan (r / 22)` apply:
`|R_{jkl}⁽ⁿ⁾| ≤ 22 ‖A_{jkl}‖₁ (32 Π_n + n Π_{n-1})` on `[0, 32]` with `Π_n = ∏_{i<n} (601 + 2i)/22`
(`iteratedDerivBoundOn_interRadialFactor`), and
`|interPPRadial⁽ⁿ⁾| ≤ 968 ∑_k (S_{jk} / 2^30)² ∏_{i<n} (1202 + 2i) / 22` with the absolute
coefficient sums `S_{jk} = coeffAbsSum j k` (`iteratedDerivBoundOn_interPPRadial`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Real Finset PDE.Analysis PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace ContDiff

/-! ### Trigonometric terms -/

/-- Each rational trigonometric term is smooth on ℝ. -/
theorem contDiff_trigTerm (t : TrigTerm) : ContDiff ℝ ∞ t.eval := by
  rcases t with ⟨c, f, b⟩
  cases b
  · change ContDiff ℝ ∞ fun θ ↦ (c : ℝ) * (if false = true then sin (f * θ) else cos (f * θ))
    simp only [Bool.false_eq_true, ↓reduceIte]
    fun_prop
  · change ContDiff ℝ ∞ fun θ ↦ (c : ℝ) * (if true = true then sin (f * θ) else cos (f * θ))
    simp only [↓reduceIte]
    fun_prop

/-- The evaluation of a finite list of rational trigonometric terms is smooth. -/
theorem contDiff_trigTermsEval (l : List TrigTerm) : ContDiff ℝ ∞ (trigTermsEval l) := by
  induction l with
  | nil =>
    change ContDiff ℝ ∞ fun θ ↦ trigTermsEval [] θ
    simp only [trigTermsEval_nil]
    exact contDiff_const
  | cons t l ih =>
    change ContDiff ℝ ∞ fun θ ↦ trigTermsEval (t :: l) θ
    simp only [trigTermsEval_cons]
    exact (contDiff_trigTerm t).add ih

/-- A finite trigonometric expression composed with `arctan(r / a)` is smooth for every real `a`,
including zero. -/
theorem contDiff_trigTermsEval_arctan (l : List TrigTerm) (a : ℝ) :
    ContDiff ℝ ∞ fun r ↦ trigTermsEval l (arctan (r / a)) :=
  (contDiff_trigTermsEval l).comp (Real.contDiff_arctan.comp (contDiff_id.div_const a))

/-- Multiplying trigonometric term lists increases the frequency-degree bound by at most the sum of
their degrees. -/
theorem trigTermsDegree_trigTermsMul_le (l m : List TrigTerm) :
    trigTermsDegree (trigTermsMul l m) ≤ trigTermsDegree l + trigTermsDegree m := by
  apply trigTermsDegree_le
  intro u hu
  simp only [trigTermsMul, List.mem_flatMap] at hu
  obtain ⟨s, hs, t, ht, hu⟩ := hu
  exact (natAbs_freq_le_of_mem_mul hu).trans
    (add_le_add (natAbs_freq_le_trigTermsDegree hs) (natAbs_freq_le_trigTermsDegree ht))

/-- The cosine terms `c m cos (f m · θ)`, `m < n`. -/
def cosTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) : List TrigTerm :=
  (List.range n).map fun m ↦ ⟨c m, f m, false⟩

/-- The cosine-term list evaluates to its specified finite rational cosine series. -/
theorem trigTermsEval_cosTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) (θ : ℝ) :
    trigTermsEval (cosTerms n c f) θ = ∑ m ∈ range n, (c m : ℝ) * cos (f m * θ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cosTerms, List.range_succ, List.map_append, trigTermsEval_append, ← cosTerms, ih,
      sum_range_succ]
    simp [trigTermsEval, TrigTerm.eval]

/-- The coefficient norm of a cosine-term list is the sum of the absolute rational coefficients. -/
theorem trigTermsNorm_cosTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) :
    trigTermsNorm (cosTerms n c f) = ∑ m ∈ range n, |c m| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cosTerms, List.range_succ, List.map_append, trigTermsNorm_append, ← cosTerms, ih,
      sum_range_succ]
    simp [trigTermsNorm]

/-- A uniform bound on the listed frequencies bounds the degree of the cosine-term list. -/
theorem trigTermsDegree_cosTerms_le {n : ℕ} (c : ℕ → ℚ) {f : ℕ → ℕ} {D : ℕ}
    (hf : ∀ m < n, f m ≤ D) : trigTermsDegree (cosTerms n c f) ≤ D := by
  apply trigTermsDegree_le
  intro t ht
  simp only [cosTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨m, hm, rfl⟩ := ht
  simpa using hf m hm

/-! ### The intermediate tables in the polar angle -/

/-- The terms of `A_{jkl}(β) = ∑_m C_{jkml} 2^{-30} cos (2mβ)`, the coefficient of `Θ_{k,l}` in
the intermediate table of the field `j`. -/
def interTerms (j : Fin 19) (k : Fin 3) (l : ℕ) : List TrigTerm :=
  cosTerms 301 (fun m ↦ (intermediateCoeffNat j k m l : ℚ) / 2 ^ 30) fun m ↦ 2 * m

/-- The intermediate radial term list evaluates to its 301 even cosine modes with coefficient scale
`2^30`. -/
theorem trigTermsEval_interTerms (j : Fin 19) (k : Fin 3) (l : ℕ) (β : ℝ) :
    trigTermsEval (interTerms j k l) β =
      ∑ m ∈ range 301, (intermediateCoeffNat j k m l : ℝ) / 2 ^ 30 * cos (2 * m * β) := by
  rw [interTerms, trigTermsEval_cosTerms]
  push_cast
  rfl

/-- Every intermediate radial term list has degree at most 600. -/
theorem trigTermsDegree_interTerms_le (j : Fin 19) (k : Fin 3) (l : ℕ) :
    trigTermsDegree (interTerms j k l) ≤ 600 :=
  trigTermsDegree_cosTerms_le _ fun m hm ↦ by omega

/-- The norm of the terms of `A_{jkl}`. -/
def interNorm (j : Fin 19) (k : Fin 3) (l : ℕ) : ℚ :=
  ∑ m ∈ range 301, |(intermediateCoeffNat j k m l : ℚ)| / 2 ^ 30

/-- The coefficient norm of the intermediate radial term list equals its stored `interNorm`
expression. -/
theorem trigTermsNorm_interTerms (j : Fin 19) (k : Fin 3) (l : ℕ) :
    trigTermsNorm (interTerms j k l) = interNorm j k l := by
  rw [interTerms, trigTermsNorm_cosTerms, interNorm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 30)]

/-- The norms of the 150 intermediate radial term lists sum to the component coefficient budget
divided by `2^30`. -/
theorem sum_interNorm (j : Fin 19) (k : Fin 3) :
    ∑ l ∈ range 150, interNorm j k l = (coeffAbsSum j k : ℚ) / 2 ^ 30 := by
  unfold interNorm coeffAbsSum
  rw [sum_comm]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- Each intermediate table evaluates as a sum of 150 radial trigonometric expressions times their
component-specific angular modes. -/
theorem eval_intermediateTables_eq_sum (j : Fin 19) (k : Fin 3) (β θ : ℝ) :
    (intermediateTables j k).eval β θ =
      ∑ l ∈ range 150, trigTermsEval (interTerms j k l) β * thetaMode k l θ := by
  rw [eval_intermediateTables, eval_intermediateTable, Finset.sum_comm,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ trigTermsEval (interTerms j k l) β * thetaMode k l θ)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [trigTermsEval_interTerms, sum_mul, ← Fin.sum_univ_eq_sum_range (fun m ↦
    (intermediateCoeffNat j k m l : ℝ) / 2 ^ 30 * cos (2 * m * β) * thetaMode k l θ)]
  refine sum_congr rfl fun m _ ↦ ?_
  unfold intermediateCoeffs
  ring

/-! ### The frame components along the radius -/

/-- `cos β` as a list of terms. -/
def cosOneTerms : List TrigTerm := [⟨1, 1, false⟩]

/-- The single-cosine term list evaluates to `cos θ`. -/
theorem trigTermsEval_cosOneTerms (θ : ℝ) : trigTermsEval cosOneTerms θ = cos θ := by
  simp [cosOneTerms, trigTermsEval, TrigTerm.eval]

/-- The terms of `cos β · A_{jkl}(β)`. -/
def interRadialTerms (j : Fin 19) (k : Fin 3) (l : ℕ) : List TrigTerm :=
  trigTermsMul cosOneTerms (interTerms j k l)

/-- The radial factor `R_{jkl}(r) = 22 r cos β A_{jkl}(β)`, `β = arctan (r / 22)`. -/
def interRadialFactor (j : Fin 19) (k : Fin 3) (l : ℕ) (r : ℝ) : ℝ :=
  22 * r * trigTermsEval (interRadialTerms j k l) (arctan (r / 22))

/-- The intermediate radial factor has the division-free expression `22r cos(arctan(r/22))` times
its radial trigonometric series. -/
theorem interRadialFactor_eq (j : Fin 19) (k : Fin 3) (l : ℕ) (r : ℝ) :
    interRadialFactor j k l r =
      22 * r * cos (arctan (r / 22)) * trigTermsEval (interTerms j k l) (arctan (r / 22)) := by
  rw [interRadialFactor, interRadialTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosOneTerms]
  ring

/-- A positive radius compactifies into the open interval `(0, π/2)` at spatial scale 22. -/
theorem arctan_div_mem {r : ℝ} (hr : 0 < r) : arctan (r / 22) ∈ Ioo 0 (π / 2) :=
  ⟨arctan_pos.mpr (by positivity), arctan_lt_pi_div_two _⟩

/-- The table field of the intermediate table on the meridian. -/
theorem inner_frame_tableField_eq (j : Fin 19) (k : Fin 3) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    ⟪frame θ 0 k, tableField 22 (intermediateTables j) (point r θ 0)⟫ =
      cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
        (intermediateTables j k).eval (arctan (r / 22)) θ := by
  have hβ := arctan_div_mem hr
  have hsn : sin (arctan (r / 22)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hcs : cos (arctan (r / 22)) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  have h := inner_frame_compactifiedFrameField (s := 22)
    (T := fun k β θ ↦ (intermediateTables j k).eval β θ) (by norm_num) hβ hθ 0 k
  rw [tan_arctan, show (22 : ℝ) * (r / 22) = r by ring] at h
  change ⟪frame θ 0 k, compactifiedFrameField 22 (fun k β θ ↦ (intermediateTables j k).eval β θ)
    (point r θ 0)⟫ = _
  rw [← h]
  field_simp

/-- For positive radius, the apparent sine denominator in the radial energy factor cancels to
`22r cos(arctan(r/22))`. -/
theorem sq_mul_cos_sq_div_sin {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22))) =
      22 * r * cos (arctan (r / 22)) := by
  have hβ := arctan_div_mem hr
  have hsn : sin (arctan (r / 22)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hcs : cos (arctan (r / 22)) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  have ht : sin (arctan (r / 22)) / cos (arctan (r / 22)) = r / 22 := by
    rw [← tan_eq_sin_div_cos, tan_arctan]
  have key : r * cos (arctan (r / 22)) = 22 * sin (arctan (r / 22)) := by
    field_simp at ht
    linarith
  field_simp
  linear_combination key

/-! ### The squared table field along the radius -/

/-- The angular integral `∫₀^π Θ_{k,l} Θ_{k,l'} sin θ`. -/
def thetaGram (k : Fin 3) (l l' : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, thetaMode k l θ * thetaMode k l' θ * sin θ

/-- Every intermediate angular mode has absolute value at most one. -/
theorem abs_thetaMode_le (k : Fin 3) (l : ℕ) (θ : ℝ) : |thetaMode k l θ| ≤ 1 := by
  unfold thetaMode
  exact abs_trigMode_le_one _ _

/-- Every sine-weighted angular Gram entry has magnitude at most two. -/
theorem abs_thetaGram_le (k : Fin 3) (l l' : ℕ) : |thetaGram k l l'| ≤ 2 := by
  unfold thetaGram
  have hc : Continuous fun θ ↦ thetaMode k l θ * thetaMode k l' θ * sin θ :=
    ((continuous_thetaMode k l).mul (continuous_thetaMode k l')).mul continuous_sin
  calc |∫ θ in (0 : ℝ)..π, thetaMode k l θ * thetaMode k l' θ * sin θ|
      ≤ ∫ θ in (0 : ℝ)..π, |thetaMode k l θ * thetaMode k l' θ * sin θ| :=
        intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..π, sin θ := by
        refine intervalIntegral.integral_mono_on pi_pos.le (hc.abs.intervalIntegrable 0 π)
          (continuous_sin.intervalIntegrable 0 π) fun θ hθ ↦ ?_
        have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
        rw [abs_mul, abs_mul, abs_of_nonneg hs]
        have h1 := abs_thetaMode_le k l θ
        have h2 := abs_thetaMode_le k l' θ
        have h3 : |thetaMode k l θ| * |thetaMode k l' θ| ≤ 1 := by
          nlinarith [abs_nonneg (thetaMode k l θ), abs_nonneg (thetaMode k l' θ)]
        nlinarith
    _ = 2 := by rw [integral_sin, cos_zero, cos_pi]; norm_num

/-- The terms of `cos² β A_{jkl}(β) A_{jkl'}(β)`. -/
def interPPTerms (j : Fin 19) (k : Fin 3) (l l' : ℕ) : List TrigTerm :=
  trigTermsMul cosSqTerms (trigTermsMul (interTerms j k l) (interTerms j k l'))

/-- The smooth radial function `484 cos² β ∑_k ∫₀^π T_k(β, θ)² sin θ` of the squared table
field, `β = arctan (r / 22)`. -/
def interPPRadial (j : Fin 19) (r : ℝ) : ℝ :=
  484 * ∑ k : Fin 3, ∑ l ∈ range 150, ∑ l' ∈ range 150,
    thetaGram k l l' * trigTermsEval (interPPTerms j k l l') (arctan (r / 22))

/-- The sine-weighted integral of the square of a finite continuous expansion equals its angular
Gram quadratic form. -/
theorem integral_sum_range_mul_sum_range_mul_sin (n : ℕ) (u : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ t, Continuous (φ t)) :
    ∫ θ in (0 : ℝ)..π, (∑ t ∈ range n, u t * φ t θ) * (∑ t' ∈ range n, u t' * φ t' θ) * sin θ =
      ∑ t ∈ range n, ∑ t' ∈ range n, u t * u t' * ∫ θ in (0 : ℝ)..π, φ t θ * φ t' θ * sin θ := by
  have hpt (θ : ℝ) : (∑ t ∈ range n, u t * φ t θ) * (∑ t' ∈ range n, u t' * φ t' θ) * sin θ =
      ∑ t ∈ range n, ∑ t' ∈ range n, u t * u t' * (φ t θ * φ t' θ * sin θ) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    ring
  have hc (t t' : ℕ) : Continuous fun θ ↦ φ t θ * φ t' θ * sin θ :=
    ((hφ t).mul (hφ t')).mul continuous_sin
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum fun t _ ↦
    (continuous_finsetSum _ fun t' _ ↦ (hc t t').const_mul _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun t' _ ↦
    ((hc t t').const_mul _).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun t' _ ↦ intervalIntegral.integral_const_mul _ _

/-- **The squared table field of the intermediate table along the radius.** -/
theorem sq_mul_integral_tableField_sq_eq (j : Fin 19) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ k, ⟪frame θ 0 k, tableField 22 (intermediateTables j) (point r θ 0)⟫ ^ 2) * sin θ =
      interPPRadial j r := by
  set β := arctan (r / 22)
  set c := cos β ^ 2 / sin β
  have hpt : ∀ θ ∈ Ioo 0 π,
      (∑ k, ⟪frame θ 0 k, tableField 22 (intermediateTables j) (point r θ 0)⟫ ^ 2) * sin θ =
      ∑ k : Fin 3, c ^ 2 * ((∑ l ∈ range 150, trigTermsEval (interTerms j k l) β *
        thetaMode k l θ) * (∑ l ∈ range 150, trigTermsEval (interTerms j k l) β *
          thetaMode k l θ) * sin θ) := by
    intro θ hθ
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [inner_frame_tableField_eq j k hr hθ, eval_intermediateTables_eq_sum]
    ring
  rw [intervalIntegral_congr_Ioo pi_pos.le hpt]
  have hc (k : Fin 3) : Continuous fun θ ↦ (∑ l ∈ range 150, trigTermsEval (interTerms j k l) β *
      thetaMode k l θ) * (∑ l ∈ range 150, trigTermsEval (interTerms j k l) β *
        thetaMode k l θ) * sin θ :=
    ((continuous_finsetSum _ fun l _ ↦ (continuous_thetaMode k l).const_mul _).mul
      (continuous_finsetSum _ fun l _ ↦ (continuous_thetaMode k l).const_mul _)).mul
      continuous_sin
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((hc k).const_mul _).intervalIntegrable _ _,
    mul_sum]
  unfold interPPRadial
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_sum_range_mul_sum_range_mul_sin 150 _ _ (fun l ↦ continuous_thetaMode k l)]
  simp only [mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ ?_
  have hsq : r ^ 2 * c ^ 2 = 484 * cos β ^ 2 := by
    have h := sq_mul_cos_sq_div_sin hr
    have hβ := arctan_div_mem hr
    have hcs : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
    have hsn : sin β ≠ 0 := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
    have ht : sin β / cos β = r / 22 := by rw [← tan_eq_sin_div_cos, tan_arctan]
    have hr' : r = 22 * (sin β / cos β) := by rw [ht]; ring
    simp only [c]
    rw [hr']
    field_simp
    norm_num
  simp only [interPPTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosSqTerms]
  unfold thetaGram
  linear_combination (trigTermsEval (interTerms j k l) β * trigTermsEval (interTerms j k l') β *
    ∫ θ in (0 : ℝ)..π, thetaMode k l θ * thetaMode k l' θ * sin θ) * hsq

/-! ### Smoothness and derivative bounds -/

/-- Every intermediate radial factor is smooth, including at radius zero. -/
theorem contDiff_interRadialFactor (j : Fin 19) (k : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ (interRadialFactor j k l) :=
  (contDiff_const.mul contDiff_id).mul (contDiff_trigTermsEval_arctan _ 22)

/-- The intermediate field self-pairing radial integrand is smooth on ℝ. -/
theorem contDiff_interPPRadial (j : Fin 19) : ContDiff ℝ ∞ (interPPRadial j) :=
  contDiff_const.mul (ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
    contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))

/-- The derivative bounds of a trigonometric sum in `arctan (r / 22)` of degree at most `D`. -/
theorem iteratedDerivBoundOn_trigTerms_arctan (L : List TrigTerm) {D : ℕ}
    (hD : trigTermsDegree L ≤ D) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ trigTermsEval L (arctan (r / 22))) s
      fun n ↦ (trigTermsNorm L : ℝ) * ∏ t ∈ range n, ((D + 2 * t : ℕ) : ℝ) / 22 := by
  have h := iteratedDerivBoundOn_trigTermsEval_arctan (a := 22) (by norm_num) L s
  have e : (fun r ↦ trigTermsEval L (arctan (r / ((22 : ℚ) : ℝ)))) =
      fun r ↦ trigTermsEval L (arctan (r / 22)) := by
    funext r; norm_num
  rw [e] at h
  refine h.mono fun n ↦ mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun t _ ↦ by positivity)
    fun t _ ↦ ?_) (by exact_mod_cast trigTermsNorm_nonneg L)
  have : ((trigTermsDegree L : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  norm_num
  linarith

/-- The single-cosine term list has coefficient norm one. -/
theorem trigTermsNorm_cosOneTerms : trigTermsNorm cosOneTerms = 1 := by
  simp [trigTermsNorm, cosOneTerms]

/-- The single-cosine term list has degree one. -/
theorem trigTermsDegree_cosOneTerms : trigTermsDegree cosOneTerms = 1 := by
  simp [trigTermsDegree, cosOneTerms]

/-- The squared-cosine term list has coefficient norm one. -/
theorem trigTermsNorm_cosSqTerms : trigTermsNorm cosSqTerms = 1 := by
  simp [trigTermsNorm, cosSqTerms]; norm_num

/-- The squared-cosine term list has degree two. -/
theorem trigTermsDegree_cosSqTerms : trigTermsDegree cosSqTerms = 2 := by
  simp [trigTermsDegree, cosSqTerms]

/-- **The derivative bounds of the radial factors.** -/
theorem iteratedDerivBoundOn_interRadialFactor (j : Fin 19) (k : Fin 3) (l : ℕ) :
    IteratedDerivBoundOn (interRadialFactor j k l) (Icc 0 32) fun n ↦
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        ((interNorm j k l : ℝ) * ∏ t ∈ range (n - i), ((601 + 2 * t : ℕ) : ℝ) / 22) := by
  have hr : IteratedDerivBoundOn (fun r ↦ 22 * r) (Icc 0 32) fun i ↦ 22 * (32 * (1 / 32) ^ i) := by
    have h := (iteratedDerivBoundOn_pow (R := 32) (s := Icc 0 32) (by norm_num)
      (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 1).const_mul 22
    refine (h.congr (funext fun r ↦ by ring)).mono fun i ↦ le_of_eq ?_
    norm_num
  have hdeg : trigTermsDegree (interRadialTerms j k l) ≤ 601 :=
    (trigTermsDegree_trigTermsMul_le _ _).trans (by
      rw [trigTermsDegree_cosOneTerms]; have := trigTermsDegree_interTerms_le j k l; omega)
  have hg := iteratedDerivBoundOn_trigTerms_arctan (interRadialTerms j k l) hdeg (Icc 0 32)
  rw [interRadialTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_cosOneTerms, one_mul,
    trigTermsNorm_interTerms] at hg
  exact hr.mul (contDiff_const.mul contDiff_id) (contDiff_trigTermsEval_arctan _ 22) hg

/-- **The derivative bounds of the squared table field along the radius.** -/
theorem iteratedDerivBoundOn_interPPRadial (j : Fin 19) (s : Set ℝ) :
    IteratedDerivBoundOn (interPPRadial j) s fun n ↦
      968 * (∑ k : Fin 3, ((coeffAbsSum j k : ℝ) / 2 ^ 30) ^ 2) *
        ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 := by
  have hterm (k : Fin 3) (l l' : ℕ) : IteratedDerivBoundOn
      (fun r ↦ thetaGram k l l' * trigTermsEval (interPPTerms j k l l') (arctan (r / 22))) s
      fun n ↦ 2 * ((interNorm j k l : ℝ) * interNorm j k l') *
        ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 := by
    have hdeg : trigTermsDegree (interPPTerms j k l l') ≤ 1202 :=
      (trigTermsDegree_trigTermsMul_le _ _).trans (by
        rw [trigTermsDegree_cosSqTerms]
        have := (trigTermsDegree_trigTermsMul_le (interTerms j k l) (interTerms j k l')).trans
          (Nat.add_le_add (trigTermsDegree_interTerms_le j k l)
            (trigTermsDegree_interTerms_le j k l'))
        omega)
    have h := (iteratedDerivBoundOn_trigTerms_arctan _ hdeg s).const_mul (thetaGram k l l')
    rw [interPPTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_trigTermsMul,
      trigTermsNorm_cosSqTerms, one_mul, trigTermsNorm_interTerms, trigTermsNorm_interTerms] at h
    refine h.mono fun n ↦ ?_
    have hN : (0 : ℝ) ≤ (interNorm j k l : ℝ) * interNorm j k l' := by
      have h1 : (0 : ℚ) ≤ interNorm j k l := sum_nonneg fun _ _ ↦ by positivity
      have h2 : (0 : ℚ) ≤ interNorm j k l' := sum_nonneg fun _ _ ↦ by positivity
      positivity
    have hP : (0 : ℝ) ≤ ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 :=
      prod_nonneg fun _ _ ↦ by positivity
    rw [Rat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_thetaGram_le k l l') hN) hP
  have hsum := (Ball.IteratedDerivBoundOn.finsetSum (t := (univ : Finset (Fin 3)))
    (fun _ _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
      contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
    fun k _ ↦ Ball.IteratedDerivBoundOn.finsetSum (t := range 150)
      (fun _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
      fun l _ ↦ Ball.IteratedDerivBoundOn.finsetSum (t := range 150)
        (fun _ _ ↦ contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
        fun l' _ ↦ hterm k l l').const_mul 484
  refine (hsum.congr rfl).mono fun n ↦ le_of_eq ?_
  have e (k : Fin 3) : ∑ l ∈ range 150, ∑ l' ∈ range 150,
      2 * ((interNorm j k l : ℝ) * interNorm j k l') *
        ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 =
      2 * ((coeffAbsSum j k : ℝ) / 2 ^ 30) ^ 2 * ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 := by
    have hs := sum_interNorm j k
    have hs' : ∑ l ∈ range 150, (interNorm j k l : ℝ) = (coeffAbsSum j k : ℝ) / 2 ^ 30 := by
      have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hs
      push_cast at h
      exact h
    rw [← hs', sq, sum_mul_sum]
    simp only [mul_sum, sum_mul]
  simp only [e]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 484), ← sum_mul, ← mul_sum]
  ring

end NavierStokes.Nonuniqueness.FiniteRank
