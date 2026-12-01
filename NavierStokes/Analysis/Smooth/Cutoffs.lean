/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth cutoffs for the diagonal sum and the time switch

Lemma 5.4 of the paper sums the corrections with factors `χ(a_j q)`, where `χ` is a fixed smooth
cutoff equal to one on `[0, 1/2]` and zero on `[1, ∞)`. Here `χ` is a Mathlib `ContDiffBump`
centered at zero with radii `1/2` and `1`.

Its support is `(-1, 1)`, its derivatives vanish away from the transition region, and each
derivative is uniformly bounded. The scaled cutoff `q ↦ χ(a q)` has `n`-th derivative
`a^n χ^(n)(a q)`, which on the transition region is bounded by a constant times `q^{-n}`. Any finite
family of scaled cutoffs is identically one near `q = 0`, and scales tending to infinity eventually
vanish beyond any positive radius, which gives the local finiteness in Lemma 5.4. The time switch
`1 - χ(4t/3)` is zero near `t = 0` and one for `t ≥ 3/4`.

## Main definitions

* `cutoff`: the fixed cutoff `χ`.
* `scaledCutoff`: the scaled cutoff `q ↦ χ(a q)`.
* `timeSwitch`: the time switch `1 - χ(4t/3)`.

## Main results

* `cutoff_iteratedDeriv_bounded`: every derivative of `χ` is bounded.
* `scaledCutoff_iteratedDeriv_bound`: the scale-independent derivative bound.
* `finite_scaledCutoffs_eventually_one`: finitely many scaled cutoffs share a plateau at zero.
* `scaledCutoffs_zero_on_common_neighborhood`: diverging scales vanish near each positive radius.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: the cutoff `χ` and the scaled factors `χ(a_j q)` of equation (5.34).
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace NavierStokes.SmoothCutoffs

/-- The bump centered at zero with inner radius `1/2` and outer radius `1`. -/
def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The fixed cutoff `χ` of Lemma 5.4. -/
@[expose] def cutoff : ℝ → ℝ := cutoffBump

/-- The cutoff is smooth. -/
theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := cutoffBump.contDiff

/-- The cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (x : ℝ) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoffBump.nonneg, cutoffBump.le_one⟩

/-- The cutoff equals one for `|x| ≤ 1/2`. -/
theorem cutoff_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : cutoff x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, cutoffBump] using hx

/-- The cutoff vanishes for `|x| ≥ 1`. -/
theorem cutoff_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : cutoff x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simpa [Real.dist_eq, cutoffBump] using hx

/-- The cutoff vanishes for `x ≥ 1`. -/
theorem cutoff_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : cutoff x = 0 :=
  cutoff_zero_of_one_le_abs (hx.trans (le_abs_self x))

/-- The support of the cutoff is the open interval `(-1, 1)`. -/
theorem cutoff_support : support cutoff = Ioo (-1 : ℝ) 1 := by
  change support (cutoffBump : ℝ → ℝ) = _
  rw [cutoffBump.support_eq]
  ext x
  simp [Metric.mem_ball, cutoffBump, abs_lt]

/-- The closed support of the cutoff is `[-1, 1]`. -/
private theorem cutoff_tsupport : tsupport cutoff = Icc (-1 : ℝ) 1 := by
  change tsupport (cutoffBump : ℝ → ℝ) = _
  rw [cutoffBump.tsupport_eq]
  ext x
  simp [Metric.mem_closedBall, cutoffBump, abs_le]

/-- The cutoff has compact support. -/
theorem cutoff_hasCompactSupport : HasCompactSupport cutoff :=
  cutoffBump.hasCompactSupport

/-- The cutoff is identically one near any point with `|x| < 1/2`. -/
private theorem cutoff_eventually_one {x : ℝ} (hx : |x| < 1 / 2) :
    cutoff =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  apply cutoffBump.eventuallyEq_one_of_mem_ball
  simpa [Metric.mem_ball, cutoffBump] using hx

/-- The cutoff is identically zero near any point with `|x| > 1`. -/
theorem cutoff_eventually_zero {x : ℝ} (hx : 1 < |x|) :
    cutoff =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  rw [cutoff_tsupport]
  intro hmem
  exact (not_le_of_gt hx) (abs_le.mpr hmem)

/-- Every positive-order derivative is supported in a fixed collar away from zero. -/
private theorem cutoff_iteratedDeriv_support (n : ℕ) :
    support (iteratedDeriv (n + 1) cutoff) ⊆ {x : ℝ | 1 / 2 ≤ |x| ∧ |x| ≤ 1} := by
  intro x hx
  refine ⟨le_of_not_gt fun h ↦ hx ?_, le_of_not_gt fun h ↦ hx ?_⟩
  · simp [(cutoff_eventually_one h).iteratedDeriv_eq (n + 1), iteratedDeriv_const]
  · simp [(cutoff_eventually_zero h).iteratedDeriv_eq (n + 1)]

/-- Every derivative of the cutoff has compact support. -/
private theorem cutoff_iteratedDeriv_hasCompactSupport (n : ℕ) :
    HasCompactSupport (iteratedDeriv n cutoff) := by
  induction n with
  | zero => simpa using cutoff_hasCompactSupport
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Every derivative of the cutoff is bounded on the line. -/
private theorem cutoff_iteratedDeriv_bounded (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n cutoff x| ≤ C := by
  obtain ⟨C, hC⟩ := (cutoff_iteratedDeriv_hasCompactSupport n).exists_bound_of_continuous
    (cutoff_contDiff.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- The scaled cutoff `q ↦ χ(a q)`. -/
@[expose] def scaledCutoff (a : ℝ) : ℝ → ℝ := fun q ↦ cutoff (a * q)

/-- The scaled cutoff is smooth. -/
theorem scaledCutoff_contDiff (a : ℝ) : ContDiff ℝ ∞ (scaledCutoff a) :=
  cutoff_contDiff.comp (contDiff_const.mul contDiff_id)

/-- The scaled cutoff takes values in `[0, 1]`. -/
theorem scaledCutoff_mem_Icc (a q : ℝ) : scaledCutoff a q ∈ Icc (0 : ℝ) 1 :=
  cutoff_mem_Icc (a * q)

/-- The scaled cutoff equals one where `|a q| ≤ 1/2`. -/
private theorem scaledCutoff_one_of_abs_le {a q : ℝ} (hq : |a * q| ≤ 1 / 2) :
    scaledCutoff a q = 1 := cutoff_one_of_abs_le hq

/-- The scaled cutoff vanishes where `|a q| ≥ 1`. -/
theorem scaledCutoff_zero_of_one_le_abs {a q : ℝ} (hq : 1 ≤ |a * q|) :
    scaledCutoff a q = 0 := cutoff_zero_of_one_le_abs hq

/-- For `a > 0` the scaled cutoff vanishes for `q ≥ 1/a`. -/
theorem scaledCutoff_zero_of_inv_le {a q : ℝ} (ha : 0 < a) (hq : 1 / a ≤ q) :
    scaledCutoff a q = 0 := by
  apply cutoff_zero_of_one_le
  have hprod := (div_le_iff₀ ha).mp hq
  nlinarith

/-- The scaled cutoff is identically one near any `q` with `|a q| < 1/2`. -/
theorem scaledCutoff_eventually_one {a q : ℝ} (hq : |a * q| < 1 / 2) :
    scaledCutoff a =ᶠ[𝓝 q] (fun _ ↦ 1) :=
  (cutoff_eventually_one hq).comp_tendsto
    (continuous_const.mul continuous_id).continuousAt

/-- The scaled cutoff is identically zero near any `q` with `|a q| > 1`. -/
theorem scaledCutoff_eventually_zero {a q : ℝ} (hq : 1 < |a * q|) :
    scaledCutoff a =ᶠ[𝓝 q] (fun _ ↦ 0) :=
  (cutoff_eventually_zero hq).comp_tendsto
    (continuous_const.mul continuous_id).continuousAt

/-- Every scaled cutoff is identically one near `q = 0`. -/
theorem scaledCutoff_eventually_one_at_zero (a : ℝ) :
    scaledCutoff a =ᶠ[𝓝 0] (fun _ ↦ 1) :=
  scaledCutoff_eventually_one (by simp)

/-- Every finite list of stage cutoffs has a common plateau around zero. -/
theorem finite_scaledCutoffs_eventually_one {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∀ᶠ q in 𝓝 0, ∀ i ∈ s, scaledCutoff (a i) q = 1 :=
  (eventually_all_finset s).2 fun i _ ↦ scaledCutoff_eventually_one_at_zero (a i)

/-- If the scales diverge, a common neighborhood of each positive `q₀` meets
only finitely many stage cutoffs. The neighborhood is explicitly `q > q₀/2`. -/
theorem scaledCutoffs_zero_on_common_neighborhood (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℝ, q₀ / 2 < q → scaledCutoff (a n) q = 0 := by
  have htail : ∀ᶠ n in atTop, (2 / q₀ : ℝ) ≤ a n :=
    ha.eventually (eventually_ge_atTop (2 / q₀))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  refine ⟨N, fun n hn q hq ↦ ?_⟩
  have ha' : 0 < a n := lt_of_lt_of_le (div_pos (by norm_num) hq₀) (hN n hn)
  apply cutoff_zero_of_one_le
  calc
    (1 : ℝ) = (2 / q₀) * (q₀ / 2) := by field_simp
    _ ≤ a n * q := mul_le_mul (hN n hn) hq.le (half_pos hq₀).le ha'.le

/-- The exact all-order chain rule for the scale used in Sections 7 and 11. -/
private theorem scaledCutoff_iteratedDeriv (a : ℝ) (n : ℕ) :
    iteratedDeriv n (scaledCutoff a) =
      fun q ↦ a ^ n * iteratedDeriv n cutoff (a * q) :=
  iteratedDeriv_comp_const_mul
    (cutoff_contDiff.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) a

/-- Uniform scale-independent derivative loss used by the diagonal cutoff argument. -/
theorem scaledCutoff_iteratedDeriv_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : ℝ, 0 ≤ a → 0 < q →
      |iteratedDeriv (n + 1) (scaledCutoff a) q| ≤ C * (1 / q) ^ (n + 1) := by
  obtain ⟨C, hC, hbound⟩ := cutoff_iteratedDeriv_bounded (n + 1)
  refine ⟨C, hC, fun a q ha hq ↦ ?_⟩
  rw [scaledCutoff_iteratedDeriv, abs_mul, abs_of_nonneg (pow_nonneg ha _), mul_comm C]
  by_cases hz : iteratedDeriv (n + 1) cutoff (a * q) = 0
  · rw [hz, abs_zero, mul_zero]
    positivity
  · -- On the transition region `a q ≤ 1`, so `a ≤ 1 / q`.
    have hup := (cutoff_iteratedDeriv_support n hz).2
    rw [abs_of_nonneg (mul_nonneg ha hq.le)] at hup
    exact mul_le_mul (pow_le_pow_left₀ ha ((le_div_iff₀ hq).mpr hup) _) (hbound _) (abs_nonneg _)
      (by positivity)

/-- Zero near time zero, and one for every time at least `3/4`. -/
def timeSwitch (t : ℝ) : ℝ := 1 - scaledCutoff (4 / 3) t

/-- The time switch is smooth. -/
theorem timeSwitch_contDiff : ContDiff ℝ ∞ timeSwitch :=
  contDiff_const.sub (scaledCutoff_contDiff (4 / 3))

/-- The time switch vanishes for `|t| ≤ 3/8`. -/
theorem timeSwitch_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 8) : timeSwitch t = 0 := by
  have hs : |(4 / 3 : ℝ) * t| ≤ 1 / 2 := by grind
  simp [timeSwitch, scaledCutoff_one_of_abs_le hs]

/-- The time switch equals one for `t ≥ 3/4`. -/
theorem timeSwitch_one_of_three_quarters_le {t : ℝ} (ht : 3 / 4 ≤ t) :
    timeSwitch t = 1 := by
  have hs : (1 : ℝ) ≤ (4 / 3) * t := by linarith
  simp [timeSwitch, scaledCutoff, cutoff_zero_of_one_le hs]

/-- The time switch is identically zero near `t = 0`. -/
theorem timeSwitch_eventually_zero : timeSwitch =ᶠ[𝓝 0] (fun _ ↦ 0) := by
  filter_upwards [scaledCutoff_eventually_one_at_zero (4 / 3)] with t ht
  simp [timeSwitch, ht]

/-- The time switch is identically one near any `t > 3/4`. -/
theorem timeSwitch_eventually_one {t : ℝ} (ht : 3 / 4 < t) :
    timeSwitch =ᶠ[𝓝 t] (fun _ ↦ 1) := by
  have hs : (1 : ℝ) < |(4 / 3) * t| := by grind
  filter_upwards [scaledCutoff_eventually_zero hs] with s hs
  simp [timeSwitch, hs]

end NavierStokes.SmoothCutoffs
