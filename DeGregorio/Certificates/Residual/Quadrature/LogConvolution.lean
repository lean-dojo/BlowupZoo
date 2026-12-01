/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.Fourier.HilbertTransform.LogPotential.TranslatedPolynomial
public import DeGregorio.Certificates.Residual.Quadrature.LogTranslation
public import DeGregorio.Profiles.Data.Replay

/-!
# A common translation estimate for the reflected spline convolutions

The source bound is a parameter, so the profile, first jet, second jet, and
their approximation errors share one proof. Summing source intervals before
applying the kernel modulus counts the moving logarithmic singularity once.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set CAS.Analysis CAS.Splines
open DeGregorio.Profiles
open scoped Polynomial

namespace DeGregorio.Certificates.Residual

/-- Exact assembly of an integrable function over the paper's adjacent source panels. -/
theorem sum_integral_reference_panels {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∑ i : Fin 8000, ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, f y) =
      ∫ y in (0 : ℝ)..10, f y := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ (i : ℝ) / 800) (n := 8000)
    (fun i _ ↦ hf ((i : ℝ) / 800) (((i + 1 : ℕ) : ℝ) / 800))
  rw [Finset.sum_range] at h
  simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, zero_div,
    Nat.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num] using h

/-- The direct source sum with a signed reflected copy. -/
def reflectedPolynomialLogSum (p : Fin 8000 → ℝ[X]) (s x : ℝ) : ℝ :=
  ∑ i : Fin 8000,
    (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
      s * polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))

/-- A uniform source bound controls both reflected convolutions by one full-support integral. -/
theorem abs_reflectedPolynomialLogSum_sub_le (p : Fin 8000 → ℝ[X])
    {s M : ℝ} (hs : |s| ≤ 1)
    (hp : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |(p i).eval y| ≤ M) (x m : ℝ) :
    |reflectedPolynomialLogSum p s x - reflectedPolynomialLogSum p s m| ≤
      M * ∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)| := by
  let e (y : ℝ) := |Real.log (x - y) - Real.log (m - y)|
  have he (a b : ℝ) : IntervalIntegrable e volume a b :=
    intervalIntegrable_abs_log_sub a b x m
  have heneg (a b : ℝ) : IntervalIntegrable (fun y ↦ e (-y)) volume a b := by
    simpa only [zero_sub, neg_neg] using (he (-a) (-b)).comp_sub_left 0
  have hpanel (i : Fin 8000) :
      |(polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          s * polynomialLogPanel (p i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-x)) -
        (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m +
          s * polynomialLogPanel (p i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-m))| ≤
        M * ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
          ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) := by
    have hd := abs_polynomialLogPanel_sub_le (p i) (x := x) (m := m)
      (referenceMesh.panelLeft_lt_panelRight i).le (hp i)
    have hr := abs_polynomialLogPanel_sub_le (p i) (x := -x) (m := -m)
      (referenceMesh.panelLeft_lt_panelRight i).le (hp i)
    have hlogs (z y : ℝ) : Real.log (-z - y) = Real.log (z - -y) := by
      rw [show -z - y = -(z - -y) by cas, Real.log_neg_eq_log]
    simp only [hlogs] at hr
    have ht := abs_add_le
      (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m)
      (s * (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x) -
        polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m)))
    have hmul := mul_le_mul_of_nonneg_right hs
      (abs_nonneg
        (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x) -
          polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m)))
    simp only [abs_mul, one_mul] at ht hmul
    rw [show ∀ a b c d : ℝ, (a + s * b) - (c + s * d) =
      (a - c) + s * (b - d) by intros; cas]
    change |_ - _| ≤ M * ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y at hd
    change |_ - _| ≤ M * ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y) at hr
    linarith
  calc
    _ ≤ ∑ i : Fin 8000, M *
        ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
          ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) := by
      rw [reflectedPolynomialLogSum, reflectedPolynomialLogSum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpanel i)
    _ = M * ((∫ y in (0 : ℝ)..10, e y) + ∫ y in (0 : ℝ)..10, e (-y)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        sum_integral_reference_panels he, sum_integral_reference_panels heneg]
    _ = _ := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, add_comm,
        intervalIntegral.integral_add_adjacent_intervals (he _ _) (he _ _)]

/-- The sharp modulus applies to every bounded polynomial jet on every target cell. -/
theorem abs_reflectedPolynomialLogSum_sub_le_half_cell (p : Fin 8000 → ℝ[X])
    {s M x m : ℝ} (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hp : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |(p i).eval y| ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600) :
    |reflectedPolynomialLogSum p s x - reflectedPolynomialLogSum p s m| ≤ M / 64 := by
  have h := abs_reflectedPolynomialLogSum_sub_le p hs hp x m
  have hk := integral_abs_log_sub_le_half_cell hx hm hxm
  have hmul := mul_le_mul_of_nonneg_left hk hM
  linarith

end DeGregorio.Certificates.Residual
