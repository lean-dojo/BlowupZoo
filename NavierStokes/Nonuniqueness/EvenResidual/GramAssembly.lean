/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.GramEnclosure
public import NavierStokes.Nonuniqueness.EvenResidual.GramRows
public import NavierStokes.Nonuniqueness.EvenResidual.ThetaWeights
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramAssembly

/-!
# The even residual energies from the kernel

The energy `∫ ‖L_Ū F_a + ∇π_a - T_a‖²` of the even paper field `a` less its table (the negated
intermediate table) is `4π s³` times the split form of its node values
(`integral_sq_fieldOperator_sub_eq_evSplitForm`), the kernel sum `evKernelGram a` the split
form of the decoded node values less that of their other parity (`evKernelGram_eq_splitForm`);
with pointwise errors `e_x`, `e_y` of the decoded values the energy is within
`4π s³ residualGramErr` of `4π s³ evKernelGram a` (**`abs_evResidual_sub_le`**), every term of
the bound explicit as for the odd fields.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open CAS.Analysis
open NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients tableField VelocityParity
  intermediateTable velocityParity_intermediateTable)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)

/-- The negated intermediate table has the even-field velocity parity in both variables, so its
subtraction satisfies the parity hypothesis of the exact energy quadrature. -/
theorem velocityParity_evPTab (a : ℕ) : VelocityParity (evPTab a) := by
  have h := VelocityParity.zero.sub (velocityParity_intermediateTable (interCoeffsN a)
    (Dβ := 3006) (Dθ := 601) (by norm_num) (by norm_num))
  have e : (fun k ↦ (0 : TrigPoly2 3006 601 ℝ) - (intermediateTable (interCoeffsN a) k).resize) =
      evPTab a := funext fun k ↦ by rw [zero_sub]; rfl
  rwa [e] at h

/-- The kernel sum is the split form of the decoded node values less that of the other
parity. -/
theorem evKernelGram_eq_splitForm {a : ℕ} (ha : a < 19) :
    evKernelGram a =
      splitForm (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evKernelXA a) (evKernelYA a) (evKernelXA a) (evKernelYA a) -
        splitForm (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evKernelZA a) (evKernelZyA a) (evKernelZA a) (evKernelZyA a) := by
  rw [← evStoredGram_eq_splitForm _ _ _ ha]
  unfold evKernelGram evLitVel evLitPress evLitMix evPairWord
  push_cast
  rfl

/-- The pressure values of a node square-sum to the stored pressure pairing. -/
theorem sum_evKernelY_sq_sub {a : ℕ} (ha : a < 19) (i : Fin 1807) :
    ∑ n : Fin 613, evThetaWeight n * ∑ k : Fin 3,
        (evKernelYA a n i k * evKernelYA a n i k - evKernelZyA a n i k * evKernelZyA a n i k) =
      (evLitPress i a : ℝ) / 2 ^ 152 := by
  have hc : evNodeCheck evenRows (evStAt i) (evPstAt i) i (evNodeLitN i) = true :=
    evNode_check i.isLt
  obtain ⟨hg, hs⟩ := evNodeCheck_decode hc
  obtain ⟨-, hp, -⟩ := hs a ha
  have e := (evPressPair_div_eq (i := i) (hg a ha)).symm
  unfold evLitPress evPairWord
  rw [hp]
  refine e.trans ?_
  push_cast
  ring

/-- The kernel defect sum is the defect form of the pressure values less that of their other
parity. -/
theorem evKernelDefectSum_eq {a : ℕ} (ha : a < 19) :
    evKernelDefectSum a =
      defectForm (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evKernelYA a) (evKernelYA a) -
        defectForm (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evKernelZyA a) (evKernelZyA a) := by
  unfold evKernelDefectSum defectForm
  rw [← sum_sub_distrib]
  have e : ∀ n : Fin 613, evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
      splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i *
        (evKernelYA a n i k * evKernelYA a n i k) -
      evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
      splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i *
        (evKernelZyA a n i k * evKernelZyA a n i k) =
      ∑ i : Fin 1807, splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i *
        (evThetaWeight n * ∑ k : Fin 3, (evKernelYA a n i k * evKernelYA a n i k -
          evKernelZyA a n i k * evKernelZyA a n i k)) := by
    intro n
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [sum_congr rfl fun n _ ↦ e n, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sum_evKernelY_sq_sub ha i]
  ring

/-- **An even residual energy from the kernel and the node errors** (kernel units: the energy is
`4π s³` times them). -/
theorem abs_evResidual_sub_le {a : ℕ} (ha : a < 19) {ex ey t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hx : ∀ n i k, |evExactX a n i k - evKernelXA a n i k| ≤ ex)
    (hz : ∀ n i k, |evKernelZA a n i k| ≤ ex)
    (hy : ∀ n i k, |evExactY a n i k - evKernelYA a n i k| ≤ ey)
    (hzy : ∀ n i k, |evKernelZyA a n i k| ≤ ey) :
    |(∫ x, ‖fieldOperator refinedCandidate (paperEvenFieldN a) x -
          tableField 22 (evPTab a) x‖ ^ 2) - 4 * Real.pi * 22 ^ 3 * evKernelGram a| ≤
      4 * Real.pi * 22 ^ 3 * residualGramErr
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a))
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a))
        (evKernelGram a) (evKernelGram a) (evKernelDefectSum a) (evKernelDefectSum a)
        (evKernelDefectAbs a) (evKernelDefectAbs a) ex ey t t' := by
  have hs : 0 < (paperEvenFieldN a).scale := by rw [paperEvenFieldN_scale]; norm_num
  have hA : refinedCandidate.scale = (paperEvenFieldN a).scale := by
    rw [paperEvenFieldN_scale]; rfl
  have hint := integral_sq_fieldOperator_sub_eq_evSplitForm (B := paperEvenFieldN a)
    (A := refinedCandidate) hs hA (velocityParity_evPTab a) (Nn := 1806) (P := 612)
    (by norm_num) (by norm_num)
  rw [paperEvenFieldN_scale] at hint
  rw [hint, evKernelGram_eq_splitForm ha, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hτ : ∀ i : Fin 1807, splitTau 1806 i ≠ 0 := fun i ↦ (splitTau_pos i).ne'
  set S : ℝ := Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2
  set SY : ℝ := Real.pi / 2 * ey ^ 2
  have hQZ : qPlus (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806)
      (splitMix 1 1806) (evKernelZA a) (evKernelZyA a) ≤ 3 * S := by
    have h := qPlus_le_of_abs (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806)
      (splitMix 1 1806) (fun n ↦ evThetaWeight_nonneg n) splitTau_pos abs_splitMix_one_le
      (ex := fun _ ↦ ex) (ey := fun _ ↦ ey) hz hzy
    rw [sum_evThetaWeight, sum_splitTau_mul_const] at h
    simpa using h
  have hQ : qPlus (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806) (splitMix 1 1806)
      (evKernelXA a) (evKernelYA a) ≤ evKernelGram a - evKernelDefectSum a + 3 * S := by
    rw [qPlus_eq_kernel _ _ (splitPress 1 1806) _ hτ (evKernelXA a) (evKernelYA a)
      (evKernelZA a) (evKernelZyA a), ← evKernelGram_eq_splitForm ha, ← evKernelDefectSum_eq ha]
    linarith [hQZ]
  have hP : ∑ n : Fin 613, evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
      |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
        evKernelYA a n i k ^ 2 ≤ evKernelDefectAbs a + 4 / 10 ^ 8 * 3 * SY := by
    have hz2 := sum_defect_sq_le (fun n : Fin 613 ↦ evThetaWeight n) (splitTau 1806)
      (splitPress 1 1806) (splitMix 1 1806) (fun n ↦ evThetaWeight_nonneg n)
      abs_splitDefect_one_le_global (ey := fun _ ↦ ey) hzy
    rw [sum_evThetaWeight, one_mul, ← sum_mul, sum_splitTau] at hz2
    have e : ∀ n : Fin 613, evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
        |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
          evKernelYA a n i k ^ 2 =
        ∑ i : Fin 1807,
          |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
          (evThetaWeight n * ∑ k : Fin 3, (evKernelYA a n i k * evKernelYA a n i k -
            evKernelZyA a n i k * evKernelZyA a n i k)) +
        evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
          |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
            evKernelZyA a n i k ^ 2 := by
      intro n
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
      ring
    rw [sum_congr rfl fun n _ ↦ e n, sum_add_distrib, sum_comm]
    have h1 : ∑ i : Fin 1807, ∑ n : Fin 613,
        |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
          (evThetaWeight n * ∑ k : Fin 3, (evKernelYA a n i k * evKernelYA a n i k -
            evKernelZyA a n i k * evKernelZyA a n i k)) ≤ evKernelDefectAbs a := by
      unfold evKernelDefectAbs
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_sum, sum_evKernelY_sq_sub ha i, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hz3 : ∑ n : Fin 613, evThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
        |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
          evKernelZyA a n i k ^ 2 ≤ 4 / 10 ^ 8 * 3 * SY := by
      refine hz2.trans (le_of_eq ?_)
      simp only [Fintype.card_fin, SY]
      ring
    linarith
  have hF : ∀ n : Fin 613, 2 * |splitInner (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806)
      (evExactX a) (evExactY a) (evExactX a) (evExactY a) n| ≤
      splitInner (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) (evExactX a) (evExactY a)
        (evExactX a) (evExactY a) n + splitInner (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a) n := by
    intro n
    have h0 := evSplitInner_nonneg (B := paperEvenFieldN a) (A := refinedCandidate)
      (velocityParity_evPTab a) (Nn := 1806) (P := 612) (by norm_num) n
    unfold evExactX evExactY
    rw [abs_of_nonneg h0]
    linarith
  have hx' : ∀ c ∈ ({a, a} : Set ℕ), ∀ n i k, |evExactX c n i k - evKernelXA c n i k| ≤ ex := by
    rintro c (rfl | rfl) <;> exact hx
  have hz' : ∀ c ∈ ({a, a} : Set ℕ), ∀ n i k, |evKernelZA c n i k| ≤ ex := by
    rintro c (rfl | rfl) <;> exact hz
  have hy' : ∀ c ∈ ({a, a} : Set ℕ), ∀ n i k, |evExactY c n i k - evKernelYA c n i k| ≤ ey := by
    rintro c (rfl | rfl) <;> exact hy
  have hzy' : ∀ c ∈ ({a, a} : Set ℕ), ∀ n i k, |evKernelZyA c n i k| ≤ ey := by
    rintro c (rfl | rfl) <;> exact hzy
  have hη : ∀ n : Fin 613, |evThetaWeight n - quarterSinWeight 612 n| ≤
      thetaEta * quarterSinWeight 612 n := by
    intro n
    refine (abs_evThetaWeight_sub_le n).trans (mul_le_mul_of_nonneg_right ?_
      (quarterSinWeight_pos (by norm_num) n).le)
    unfold evThetaEta thetaEta; norm_num
  have h := abs_splitForm_sub_kernel_le (fun n : Fin 613 ↦ quarterSinWeight 612 n)
    (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806)
    (fun n : Fin 613 ↦ evThetaWeight n) evExactX evExactY evKernelXA evKernelYA evKernelZA
    evKernelZyA (η := thetaEta) (A := 101 / 100) (dR := 4 / 10 ^ 8) (ex := fun _ ↦ ex)
    (ey := fun _ ↦ ey) (fun n ↦ evThetaWeight_nonneg n) hη
    sum_evThetaWeight splitTau_pos abs_splitMix_one_le abs_splitDefect_one_le_global ht ht' a a
    hF hx' hy' hz' hzy' hQ hQ hP hP
  have e1 : ∑ i : Fin 1807, splitTau 1806 i * (ex + 101 / 100 * ey) ^ 2 = S :=
    sum_splitTau_mul_const _
  have e2 : ∑ i : Fin 1807, splitTau 1806 i * ey ^ 2 = SY := sum_splitTau_mul_const _
  refine h.trans (le_of_eq ?_)
  rw [e1, e2, Fintype.card_fin, ← evKernelGram_eq_splitForm ha]
  unfold residualGramErr
  push_cast
  ring

end NavierStokes.Nonuniqueness.EvenResidual
