module

public import PDE.Analysis.Evolution.FiniteRankResponse.Discontinuous

/-!
# The sharp finite-time budget for scalar responses

## Motivation
Which check on the fixed modes controls every bounded coefficient history?

## The idea
Reverse time and bound each product by its absolute majorant. Choosing each coefficient with
the sign of its time-reversed kernel attains the sum of these majorants at the specified time.

## Main results
* `forall_abs_sum_response_lt_iff` (all): a strict uniform-history test is exactly a strict
  finite-time order-zero test, for any finite family of integrable real kernels.

## Relations
`HasDerivWithJump.intervalIntegrable` supplies integrability for the truncated mode histories.

## What stays open
There is no claim that one history maximizes all spatial evaluations or all observation times.
-/

@[expose] public section

namespace PDE.Analysis.Evolution

open MeasureTheory Set

/-- A primitive with one jump is integrable on each finite forward interval: its continuous
primitive and its single step are separately integrable. -/
theorem HasDerivWithJump.intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {T : ℝ} {J : E} (h : HasDerivWithJump G G' T J) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable G volume 0 t := by
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (h.integrableOn t)
  have hp := intervalIntegral.continuousOn_primitive_interval' hd left_mem_uIcc
  rw [uIcc_of_le ht] at hp
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
  have hs : IntegrableOn ((Ici T).indicator (fun _ : ℝ ↦ J)) (Icc 0 t) :=
    (integrable_const J).indicator measurableSet_Ici
  refine (((continuousOn_const (c := G 0)).add hp).integrableOn_Icc.add hs).congr_fun
    ?_ measurableSet_Icc
  intro s hs'
  simpa [indicator_apply] using (h.eq_add s hs'.1).symm

/-- A strict bound for all scalar response histories holds exactly when the sum of their
finite-time absolute mode integrals lies below the bound. Each sign history attains its own
mode budget, so the criterion loses nothing at a fixed observation. -/
theorem forall_abs_sum_response_lt_iff {ι : Type*} [Fintype ι] {G : ι → ℝ → ℝ}
    {c : ι → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hc : ∀ m, 0 ≤ c m)
    (hi : ∀ m, IntervalIntegrable (G m) volume 0 t) :
    (∀ a : ι → ℝ → ℝ, (∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) →
      |∑ m, ∫ s in 0..t, a m s * G m (t - s)| < K) ↔
    ∑ m, c m * (∫ s in 0..t, |G m s|) < K := by
  have rev (a : ι → ℝ → ℝ) (m : ι) : (∫ s in 0..t, a m s * G m (t-s)) =
      ∫ s in 0..t, a m (t-s) * G m s := by
    simpa using (intervalIntegral.integral_comp_sub_left
      (f := fun s ↦ a m s * G m (t-s)) (a := 0) (b := t) t).symm
  constructor
  · intro h
    let a (m : ι) (s : ℝ) := if 0 ≤ G m (t-s) then c m else -c m
    have ha (m : ι) (s : ℝ) : |a m s| ≤ c m := by simp [a, apply_ite abs, abs_of_nonneg (hc m)]
    have he (m : ι) : (∫ s in 0..t, a m s * G m (t-s)) = c m * (∫ s in 0..t, |G m s|) := by
      rw [rev, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      by_cases hs : 0 ≤ G m s
      · simp [a, hs, abs_of_nonneg hs]
      · simp [a, hs, abs_of_neg (lt_of_not_ge hs)]
    have hsum := h a (fun m s _ ↦ ha m s)
    simp_rw [he] at hsum
    exact (le_abs_self _).trans_lt hsum
  · intro h a ha
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)).trans_lt h
    rw [rev, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_)
    · exact (hi m).norm.const_mul _
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (ha m _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩)
        (abs_nonneg _)

end PDE.Analysis.Evolution
