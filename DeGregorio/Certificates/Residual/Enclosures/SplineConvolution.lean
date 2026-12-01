/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.MidpointTable
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Centered spline moments on the uniform mesh

Each source polynomial is expanded once at its own midpoint. Translation of
the integral leaves four logarithmic moments depending only on the difference
between source and target indices. Reflection gives the corresponding sum of
indices. This separates the coefficient data from the kernel data used in
batched convolution.

The identities include the singular source panel. Its logarithm is integrable;
there is no omitted diagonal or principal-value approximation.
-/

@[expose] public section

open MeasureTheory PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles
open scoped Polynomial

namespace DeGregorio.Certificates.Residual

/-- A centered monomial integrated against a translated logarithmic kernel. -/
noncomputable def centeredLogMoment (w : ℝ) (r : ℕ) (d : ℝ) : ℝ :=
  ∫ t in -w..w, t ^ r * Real.log (t + d)

/-- The moment integrand is integrable even when its logarithmic singularity lies inside. -/
private theorem centeredLogMoment_integrable (w : ℝ) (r : ℕ) (d : ℝ) :
    IntervalIntegrable (fun t ↦ t ^ r * Real.log (t + d)) volume (-w) w := by
  simpa using intervalIntegrable_polynomial_mul_log (Polynomial.X ^ r) (-w) w (-d)

/-- Expanding a polynomial at the source center separates all target dependence into moments. -/
private theorem polynomialLogPanel_eq_centered_moments {n : ℕ} (p : ℝ[X])
    (c : Fin n → ℝ) (w z x : ℝ)
    (hc : ∀ t, p.eval (t + z) = ∑ r : Fin n, c r * t ^ r.val) :
    polynomialLogPanel p (z - w) (z + w) x =
      ∑ r : Fin n, c r * centeredLogMoment w r.val (z - x) := by
  have hlog (t : ℝ) : Real.log (x - (t + z)) = Real.log (t + (z - x)) := by
    rw [show x - (t + z) = -(t + (z - x)) by cas, Real.log_neg_eq_log]
  calc
    _ = ∫ t in -w..w, p.eval (t + z) * Real.log (x - (t + z)) := by
      rw [intervalIntegral.integral_comp_add_right
        (f := fun y ↦ p.eval y * Real.log (x - y)) z,
        integral_polynomial_mul_log_sub]
      congr 1 <;> ring
    _ = ∑ r : Fin n, c r * centeredLogMoment w r.val (z - x) := by
      simp_rw [hc, hlog, Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum]
      · simp only [centeredLogMoment, intervalIntegral.integral_const_mul]
      · intro r _
        exact (centeredLogMoment_integrable w r.val (z - x)).const_mul (c r)

/-- Source-centered rational coefficients, shared across all target midpoints. -/
def candidateCenteredCoefficients (k : ℕ) (i : Fin 8000) : Fin 4 → ℚ :=
  differentiateCubicCoefficients^[k] (candidatePanelCoefficients i (referenceMidpointQ i))

/-- The complete derivative polynomial is represented by its source-centered coefficients. -/
theorem candidateCenteredCoefficients_sound (k : ℕ) (i : Fin 8000) (t : ℝ) :
    (Polynomial.derivative^[k] (profilePanel GlobalReplay.candidateSlopes i)).eval
        (t + (referenceMidpointQ i : ℝ)) =
      ∑ r : Fin 4, (candidateCenteredCoefficients k i r : ℝ) * t ^ r.val := by
  simpa only [candidateCenteredCoefficients, add_sub_cancel_right] using
    candidatePanelCoefficients_sound k i (referenceMidpointQ i) (t + (referenceMidpointQ i : ℝ))

/-- One translation-invariant moment kernel on the exact mesh, indexed by an integer distance. -/
noncomputable def logMoment (r : ℕ) (d : ℤ) : ℝ :=
  centeredLogMoment (1 / 1600) r ((d : ℝ) / 800)

/-- Every source-panel integral is a contraction with the shared moment kernel. -/
private theorem candidateMidpointPanel_eq_moments (k : ℕ) (reflected : Bool) (i j : Fin 8000) :
    polynomialLogPanel (Polynomial.derivative^[k]
        (profilePanel GlobalReplay.candidateSlopes i))
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
      (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j) =
      ∑ r : Fin 4, (candidateCenteredCoefficients k i r : ℝ) *
        logMoment r.val
          (if reflected then (i.val : ℤ) + j.val + 1 else (i.val : ℤ) - j.val) := by
  have hl : referenceMesh.panelLeft i = (referenceMidpointQ i : ℝ) - 1 / 1600 := by
    rw [← panelLeftQ_cast]
    unfold panelLeftQ referenceMidpointQ
    push_cast
    cas
  have hr : referenceMesh.panelRight i = (referenceMidpointQ i : ℝ) + 1 / 1600 := by
    rw [← panelRightQ_cast]
    unfold panelRightQ referenceMidpointQ
    push_cast
    cas
  rw [hl, hr, polynomialLogPanel_eq_centered_moments _ _ _ _ _
    (candidateCenteredCoefficients_sound k i)]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  unfold logMoment
  congr 1
  cases reflected <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  · unfold referenceMidpointQ
    push_cast
    cas
  · unfold referenceMidpointQ
    push_cast
    cas

/-- A product coefficient is the full finite convolution whenever no input index is clipped. -/
private theorem ofFn_mul_coeff_eq_sum {R : Type*} [Semiring R] [DecidableEq R]
    {n m k : ℕ} (a : Fin n → R) (b : Fin m → R)
    (hl : ∀ i : Fin n, i.val ≤ k) (hr : k < m) :
    (Polynomial.ofFn n a * Polynomial.ofFn m b).coeff k =
      ∑ i : Fin n, a i * b ⟨k - i.val, (Nat.sub_le k i.val).trans_lt hr⟩ := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = a i * (Polynomial.ofFn m b).coeff (k - i.val) := by
      simpa only [Nat.sub_add_cancel (hl i)] using
        Polynomial.coeff_monomial_mul (Polynomial.ofFn m b) i.val (k - i.val) (a i)
    _ = _ := by rw [Polynomial.ofFn_coeff_eq_val_of_lt b ((Nat.sub_le k i.val).trans_lt hr)]

/-- A single polynomial product supplies both the direct and reflected source sums. -/
noncomputable def candidateMomentProduct (k : ℕ) (r : Fin 4) : ℝ[X] :=
  Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients k i r : ℝ)) *
    Polynomial.ofFn 24000 (fun i ↦ logMoment r.val (15999 - (i.val : ℤ)))

/-- The coefficient addresses used by the positive and reflected targets. -/
def momentProductIndex (reflected : Bool) (j : Fin 8000) : ℕ :=
  if reflected then 15998 - j.val else 15999 + j.val

/-- Exact spline-to-convolution identification for every target and derivative order. -/
private theorem candidateMidpointSum_eq_convolution (k : ℕ) (reflected : Bool) (j : Fin 8000) :
    (∑ i : Fin 8000,
      polynomialLogPanel (Polynomial.derivative^[k]
          (profilePanel GlobalReplay.candidateSlopes i))
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
        (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) =
      ∑ r : Fin 4, (candidateMomentProduct k r).coeff (momentProductIndex reflected j) := by
  simp_rw [candidateMidpointPanel_eq_moments]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hl (i : Fin 8000) : i.val ≤ momentProductIndex reflected j := by
    unfold momentProductIndex
    split <;> omega
  have hr : momentProductIndex reflected j < 24000 := by
    unfold momentProductIndex
    split <;> omega
  rw [candidateMomentProduct, ofFn_mul_coeff_eq_sum _ _ hl hr]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  have he :
      (15999 : ℤ) - ((momentProductIndex reflected j - i.val : ℕ) : ℤ) =
        if reflected then (i.val : ℤ) + j.val + 1 else (i.val : ℤ) - j.val := by
    rw [Int.natCast_sub (hl i)]
    unfold momentProductIndex
    cases reflected <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
    · omega
    · rw [Int.natCast_sub (by omega : j.val ≤ 15998)]
      omega
  exact he.symm

/-- Kernel approximation error is amplified only by the source coefficient mass. -/
private theorem ofFn_mul_coeff_error {n m k : ℕ} (a : Fin n → ℝ)
    (b c : Fin m → ℝ) (ε : ℝ) (hl : ∀ i : Fin n, i.val ≤ k) (hr : k < m)
    (herror : ∀ i, |b i - c i| ≤ ε) :
    |(Polynomial.ofFn n a * Polynomial.ofFn m b).coeff k -
      (Polynomial.ofFn n a * Polynomial.ofFn m c).coeff k| ≤
        (∑ i : Fin n, |a i|) * ε := by
  rw [ofFn_mul_coeff_eq_sum _ _ hl hr, ofFn_mul_coeff_eq_sum _ _ hl hr,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (herror _) (abs_nonneg _)

/-- Four coefficient-mass bounds control the full spline sum uniformly in the target. -/
theorem candidateMidpointSum_error (k : ℕ) (reflected : Bool) (j : Fin 8000)
    (moments : Fin 4 → Fin 24000 → ℝ) (ε : Fin 4 → ℝ)
    (herror : ∀ r i, |logMoment r.val (15999 - (i.val : ℤ)) - moments r i| ≤ ε r) :
    |(∑ i : Fin 8000,
        polynomialLogPanel (Polynomial.derivative^[k]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
          (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) -
      ∑ r : Fin 4,
        (Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients k i r : ℝ)) *
          Polynomial.ofFn 24000 (moments r)).coeff (momentProductIndex reflected j)| ≤
      ∑ r : Fin 4,
        (∑ i : Fin 8000, |(candidateCenteredCoefficients k i r : ℝ)|) * ε r := by
  rw [candidateMidpointSum_eq_convolution, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  apply ofFn_mul_coeff_error _ _ _ _ _ _ (herror r)
  · intro i
    unfold momentProductIndex
    split <;> omega
  · unfold momentProductIndex
    split <;> omega

end DeGregorio.Certificates.Residual
