/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Cutoffs
import NavierStokes.Analysis.Extensions.DiagonalScale
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# A compactly supported Taylor-Borel extension

The series (10.11) in the proof of Lemma 10.3 has a one-variable form: for an arbitrary sequence `a`
in a real Banach space, `extension a` is smooth, supported in `[-1, 1]`, and has `k`-th derivative
`a k` at zero.

The summands are `χ₀ (b_j s) s^j / j! • a j`. Each is a rescaled template, so its `k`-th derivative
is at most `b_j^k / b_j^j` times a fixed bound, the estimate (10.12). The integer scales `b_j`
increase, at least double, and are chosen so that the finitely many constraints of degree `j` are at
most `2^{-j}`, as after (10.12). Every fixed differentiated tail is then dominated by a geometric
series, which gives smoothness and term-by-term differentiation.

The version with a spatial variable, shifted to a joining time `T`, is
`SpatialBorelExtension.rightExtension`.

## Main definitions

* `term`, `template`: the summands and their unit-scale templates.
* `scale`: the scales `b_j`.
* `extension`: the Taylor-Borel series.

## Main results

* `extension_contDiff`: the series is smooth.
* `extension_jets`: its `k`-th derivative at zero is `a k`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.3: the series (10.11), the bound (10.12) and the choice of the scales `b_j`,
  in one variable.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BorelExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor monomial `s^j / j! • v`. -/
@[expose] def monomial (j : ℕ) (v : E) (s : ℝ) : E := (s ^ j / (j.factorial : ℝ)) • v

/-- Taylor monomials are smooth. -/
private theorem monomial_contDiff (j : ℕ) (v : E) : ContDiff ℝ ∞ (monomial j v) := by
  exact ((contDiff_id.pow j).div_const _).smul contDiff_const

/-- The `n`-th derivative at zero of the degree `j` monomial is `v` if `n = j` and zero
otherwise. -/
private theorem iteratedDeriv_monomial_zero (n j : ℕ) (v : E) :
    iteratedDeriv n (monomial j v) 0 = if n = j then v else 0 := by
  unfold monomial
  rw [iteratedDeriv_smul_const ((contDiff_id.pow j).div_const _).contDiffAt,
    iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp [Nat.factorial_ne_zero]

/-- The degree-`j` summand `χ₀ (b s) s^j / j! • v` at scale `b`. -/
@[expose] def term (b : ℝ) (j : ℕ) (v : E) (s : ℝ) : E :=
  SmoothCutoffs.cutoff (b * s) • monomial j v s

/-- The summand at unit scale. -/
def template (j : ℕ) (v : E) (s : ℝ) : E :=
  SmoothCutoffs.cutoff s • monomial j v s

/-- Each summand is smooth. -/
theorem term_contDiff (b : ℝ) (j : ℕ) (v : E) : ContDiff ℝ ∞ (term b j v) :=
  (SmoothCutoffs.scaledCutoff_contDiff b).smul (monomial_contDiff j v)

/-- The template is smooth. -/
theorem template_contDiff (j : ℕ) (v : E) : ContDiff ℝ ∞ (template j v) :=
  SmoothCutoffs.cutoff_contDiff.smul (monomial_contDiff j v)

/-- Every derivative of the template has compact support. -/
private theorem template_iteratedDeriv_hasCompactSupport (j k : ℕ) (v : E) :
    HasCompactSupport (iteratedDeriv k (template j v)) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; exact SmoothCutoffs.cutoff_hasCompactSupport.smul_right
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Every derivative of the template is bounded. -/
theorem exists_template_bound (j k : ℕ) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖iteratedDeriv k (template j v) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (template_iteratedDeriv_hasCompactSupport j k v).exists_bound_of_continuous
    ((template_contDiff j v).continuous_iteratedDeriv k (by simp))
  exact ⟨max C 0, le_max_right _ _, fun s ↦ (hC s).trans (le_max_left _ _)⟩

/-- A chosen nonnegative bound for the `k`-th derivative of the template of degree `j`. -/
def templateBound (j k : ℕ) (v : E) : ℝ :=
  Classical.choose (exists_template_bound j k v)

/-- The template bound is nonnegative. -/
theorem templateBound_nonneg (j k : ℕ) (v : E) : 0 ≤ templateBound j k v :=
  (Classical.choose_spec (exists_template_bound j k v)).1

/-- The `k`-th derivative of the template is bounded by `templateBound`. -/
private theorem norm_template_iteratedDeriv_le (j k : ℕ) (v : E) (s : ℝ) :
    ‖iteratedDeriv k (template j v) s‖ ≤ templateBound j k v :=
  (Classical.choose_spec (exists_template_bound j k v)).2 s

/-- The summand at scale `b` is `b^{-j}` times the template at `b s`. -/
private theorem term_eq_scaled_template {b : ℝ} (hb : b ≠ 0) (j : ℕ) (v : E) :
    term b j v = fun s ↦ (b ^ j)⁻¹ • template j v (b * s) := by
  funext s
  simp only [term, template, monomial, smul_smul, mul_pow]
  congr 1
  field_simp

/-- The `k`-th derivative of the summand at scale `b` is `b^k / b^j` times that of the template. -/
private theorem iteratedDeriv_term {b : ℝ} (hb : b ≠ 0) (j k : ℕ) (v : E) (s : ℝ) :
    iteratedDeriv k (term b j v) s =
      (b ^ k / b ^ j) • iteratedDeriv k (template j v) (b * s) := by
  rw [term_eq_scaled_template hb]
  have ht : ContDiff ℝ (k : WithTop ℕ∞) (template j v) :=
    (template_contDiff j v).of_le (by simp)
  have hc : ContDiff ℝ (k : WithTop ℕ∞) (fun x : ℝ ↦ template j v (b * x)) :=
    ht.comp (contDiff_const.mul contDiff_id)
  change iteratedDeriv k ((b ^ j)⁻¹ • (fun x : ℝ ↦ template j v (b * x))) s = _
  rw [iteratedDeriv_const_smul hc.contDiffAt, iteratedDeriv_comp_const_smul ht]
  simp only [smul_smul]
  congr 1
  ring

/-- At zero the summand has the jets of its monomial, since the cutoff is one near zero. -/
theorem iteratedDeriv_term_zero (b : ℝ) (j k : ℕ) (v : E) :
    iteratedDeriv k (term b j v) 0 = if k = j then v else 0 := by
  have heq : term b j v =ᶠ[𝓝 0] monomial j v := by
    filter_upwards [SmoothCutoffs.scaledCutoff_eventually_one_at_zero b] with s hs
    change SmoothCutoffs.cutoff (b * s) = 1 at hs
    simp only [term, hs, one_smul]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_monomial_zero]

/-- The scaling estimate (10.12) for one summand. -/
theorem norm_iteratedDeriv_term_le {b : ℝ} (hb : 0 < b)
    (j k : ℕ) (v : E) (s : ℝ) :
    ‖iteratedDeriv k (term b j v) s‖ ≤
      (b ^ k / b ^ j) * templateBound j k v := by
  rw [iteratedDeriv_term (ne_of_gt hb), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b ^ k / b ^ j)]
  exact mul_le_mul_of_nonneg_left (norm_template_iteratedDeriv_le j k v (b * s))
    (by positivity)

/-- For `b ≥ 1` and `k < j`, `b^k / b^j ≤ 1 / b`. -/
theorem power_ratio_le {b : ℝ} (hb : 1 ≤ b) {k j : ℕ} (hkj : k < j) :
    b ^ k / b ^ j ≤ 1 / b := by
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  apply (le_div_iff₀ hbpos).2
  calc
    (b ^ k / b ^ j) * b = b ^ (k + 1) / b ^ j := by rw [pow_succ]; ring
    _ ≤ 1 := (div_le_one (pow_pos hbpos j)).2
      (pow_le_pow_right₀ hb (Nat.succ_le_of_lt hkj))

/-- The constraint sum of degree `j`: the template bounds for all derivative orders below `j`. -/
def boundSum (j : ℕ) (v : E) : ℝ :=
  ∑ k ∈ Finset.range j, templateBound j k v

/-- An integer exceeding `2^j` times the constraint sum of degree `j`. -/
def localScale (a : ℕ → E) (j : ℕ) : ℕ :=
  Classical.choose (exists_nat_gt ((2 : ℝ) ^ j * boundSum j (a j)))

/-- The defining inequality of `localScale`. -/
theorem localScale_bound (a : ℕ → E) (j : ℕ) :
    (2 : ℝ) ^ j * boundSum j (a j) < localScale a j :=
  Classical.choose_spec (exists_nat_gt ((2 : ℝ) ^ j * boundSum j (a j)))

/-- The scales `b_j`: the doubling envelope of `localScale`, so they increase strictly and are
positive integers. -/
def scale (a : ℕ → E) : ℕ → ℕ := DiagonalScale.doublingEnvelope (localScale a)

/-- Every scale is positive. -/
theorem scale_pos (a : ℕ → E) (j : ℕ) : 0 < scale a j :=
  DiagonalScale.doublingEnvelope_pos (localScale a) j

/-- The constraint sum of degree `j` is at most `2^{-j}` times the scale. -/
theorem boundSum_le_scale (a : ℕ → E) (j : ℕ) :
    boundSum j (a j) ≤ (1 / 2 : ℝ) ^ j * scale a j := by
  have hscale : (2 : ℝ) ^ j * boundSum j (a j) ≤ scale a j := by
    exact (localScale_bound a j).le.trans
      (by exact_mod_cast DiagonalScale.doublingEnvelope_ge (localScale a) j)
  calc
    boundSum j (a j) = (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ j * boundSum j (a j)) := by simp
    _ ≤ (1 / 2 : ℝ) ^ j * scale a j :=
      mul_le_mul_of_nonneg_left hscale (by positivity)

/-- The all-order diagonal estimate: for each fixed derivative order the tail
is bounded uniformly on the whole real line by a geometric series. -/
theorem term_derivative_tail_bound (a : ℕ → E) {j k : ℕ} (hkj : k < j) (s : ℝ) :
    ‖iteratedDeriv k (term (scale a j) j (a j)) s‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hb : (1 : ℝ) ≤ scale a j := by exact_mod_cast scale_pos a j
  have hbpos : (0 : ℝ) < scale a j := zero_lt_one.trans_le hb
  calc
    _ ≤ (((scale a j : ℝ) ^ k) / (scale a j : ℝ) ^ j) * templateBound j k (a j) :=
      norm_iteratedDeriv_term_le hbpos j k (a j) s
    _ ≤ (1 / (scale a j : ℝ)) * boundSum j (a j) :=
      mul_le_mul (power_ratio_le hb hkj)
        (Finset.single_le_sum (fun i _ ↦ templateBound_nonneg j i (a j))
          (Finset.mem_range.mpr hkj))
        (templateBound_nonneg j k (a j)) (by positivity)
    _ ≤ (1 / (scale a j : ℝ)) * ((1 / 2 : ℝ) ^ j * scale a j) :=
      mul_le_mul_of_nonneg_left (boundSum_le_scale a j) (by positivity)
    _ = (1 / 2 : ℝ) ^ j := by field_simp

/-- The summable majorant of the `k`-th derivatives: `2^{-j}` for `k < j`, and the scaling estimate
for the finitely many earlier degrees. -/
def majorant (a : ℕ → E) (k j : ℕ) : ℝ :=
  if k < j then (1 / 2 : ℝ) ^ j
  else (((scale a j : ℝ) ^ k) / (scale a j : ℝ) ^ j) * templateBound j k (a j)

/-- The majorant is summable. -/
theorem majorant_summable (a : ℕ → E) (k : ℕ) : Summable (majorant a k) := by
  apply summable_geometric_two.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with j hj
  simp only [majorant, ite_eq_left hj]

/-- The `k`-th derivative of each summand is bounded by the majorant on the whole line. -/
theorem norm_iteratedDeriv_term_le_majorant (a : ℕ → E) (k j : ℕ) (s : ℝ) :
    ‖iteratedDeriv k (term (scale a j) j (a j)) s‖ ≤ majorant a k j := by
  unfold majorant
  split_ifs with hkj
  · exact term_derivative_tail_bound a hkj s
  · exact norm_iteratedDeriv_term_le
      (by exact_mod_cast scale_pos a j) j k (a j) s

section Complete

variable [CompleteSpace E]

/-- The Taylor-Borel series of cutoff monomials with the chosen scales. -/
def extension (a : ℕ → E) (s : ℝ) : E :=
  ∑' j : ℕ, term (scale a j) j (a j) s

/-- The series is smooth, by uniform convergence of every differentiated series. -/
theorem extension_contDiff (a : ℕ → E) : ContDiff ℝ ∞ (extension a) := by
  apply contDiff_tsum (N := ⊤) (v := majorant a)
    (fun j ↦ term_contDiff (scale a j) j (a j))
    (fun k _ ↦ majorant_summable a k)
  intro k j s _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedDeriv_term_le_majorant a k j s

/-- The series may be differentiated term by term. -/
theorem iteratedDeriv_extension (a : ℕ → E) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (extension a) s =
      ∑' j : ℕ, iteratedDeriv k (term (scale a j) j (a j)) s := by
  have hF := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := ⊤) (v := majorant a)
    (fun j ↦ term_contDiff (scale a j) j (a j))
    (fun n _ ↦ majorant_summable a n)
    (fun n j x _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact norm_iteratedDeriv_term_le_majorant a n j x)
    (k := k) le_top s
  simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
  change (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm
      (iteratedFDeriv ℝ k (fun x ↦ ∑' j : ℕ, term (scale a j) j (a j) x) s) = _
  rw [hF]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toContinuousLinearEquiv.map_tsum

/-- The `k`-th derivative of the series at zero is `a k`. -/
theorem extension_jets (a : ℕ → E) (k : ℕ) :
    iteratedDeriv k (extension a) 0 = a k := by
  rw [iteratedDeriv_extension]
  simp only [iteratedDeriv_term_zero]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [Ne.symm hj]

end Complete

end NavierStokes.BorelExtension
