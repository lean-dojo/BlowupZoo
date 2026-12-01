/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationBlocks
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCertificates
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationFrame

/-!
# The fluid compensation inequality

For the frozen candidate and the published compensation, at every point `x ≠ 0` and for every
`v`, `⟪∇U(x) v + Q(x) v, v⟫ ≥ -(199 / 1000) |v| ^ 2` (`frozen_fluid_compensation`, HWY (4.71)
with `η₁ = 199 / 1000`). In the spherical frame the form is the form of the symmetric part of
the frame matrix of the velocity derivative plus the compensation matrix; inside the ball of
radius `32` it is bounded on the cover in `(t, θ)`, `t = π r / 64`, and outside, where the
compensation vanishes, on the cover in `(u, θ)`, `u = 22 / r`.

`Computation/Compensation/generate-fluid-compensation-modules.py` designs the cover and writes
its tables and mechanical modules; the certificates check the stored tables, the `1025 + 177`
radial nodes (`1,180,498` vertex tests) and the budgets of every block.

## Implementation notes

Section 7.4 checks `Q_res ⪰ 0` with the interpolation bound (7.1) and Bernstein's inequality in the
mixed coordinates `β` and `r`. We check it for the frozen candidate rather than the published
profile, on the two covers above, with interpolation remainders bounded through certified moment
bounds of the coefficients.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 7.4: equation (4.71), there with `η₁ = 0.1909`; `η₁ = 0.199` is the value of arXiv v2.
-/

public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis Finset Nonuniqueness
open scoped RealInnerProductSpace

/-- The frame form of the velocity derivative is the form of its symmetric part. -/
theorem sum_mul_gradientTrig_eq (β θ : ℝ) (w : Fin 3 → ℝ) :
    ∑ i, ∑ j, w i * w j * (frozenCandidate.gradientTrig i j).eval β θ =
      ∑ s, symmetricSixWeight w s * fluidSymGrad s β θ := by
  simp [Fin.sum_univ_three, Fin.sum_univ_six, symmetricSixWeight, fluidSymGrad, fluidSixPair]
  ring

/-- The frame form of the compensation matrix in its six entries. -/
theorem sum_mul_sphericalMatrix_eq (r θ : ℝ) (w : Fin 3 → ℝ) :
    ∑ i, ∑ j, w i * w j * publishedCompensation.sphericalMatrix r θ i j =
      ∑ s, symmetricSixWeight w s * publishedCompensation.sphericalEntry s r θ := by
  rw [← quadForm_symmetricMatrixFromSix_eq_sum]
  unfold CompensationCoefficients.sphericalMatrix
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The inner radial rescaling converts the ball angle `πr/64` to the candidate coordinate
`r/22`. -/
theorem fluidInnerScale_radius (r : ℝ) :
    fluidInnerScale * (Real.pi / 2 * (r / 32)) = r / 22 := by
  unfold fluidInnerScale
  field_simp
  ring

/-- **The fluid compensation inequality** (HWY (4.71), with `η₁ = 199 / 1000`). -/
theorem frozen_fluid_compensation (x : ℝ^3) (hx : x ≠ 0) (v : ℝ^3) :
    -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫ := by
  have hbudI : ∀ p < 64, ∀ q < 64, fluidInnerBudgetCheck p q = true := by
    intro p hp q hq
    have h := fluidInnerBudgetCheck_all ⟨64 * p + q, by omega⟩
    simp only at h
    rwa [show (64 * p + q) / 64 = p by omega, show (64 * p + q) % 64 = q by omega] at h
  have hbudO : ∀ p < 22, ∀ q < 64, fluidOuterBudgetCheck p q = true := by
    intro p hp q hq
    have h := fluidOuterBudgetCheck_all ⟨64 * p + q, by omega⟩
    simp only at h
    rwa [show (64 * p + q) / 64 = p by omega, show (64 * p + q) % 64 = q by omega] at h
  refine frozen_fluid_compensation_of_quarter (fun r hr θ hθ w ↦ ?_) x hx v
  have hsplit : ∑ i, ∑ j, w i * w j * ((frozenCandidate.gradientTrig i j).eval
      (Real.arctan (r / 22)) θ + publishedCompensation.sphericalMatrix r θ i j) =
      ∑ i, ∑ j, w i * w j * (frozenCandidate.gradientTrig i j).eval (Real.arctan (r / 22)) θ +
        ∑ i, ∑ j, w i * w j * publishedCompensation.sphericalMatrix r θ i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, sum_mul_gradientTrig_eq, sum_mul_sphericalMatrix_eq]
  by_cases hr32 : r ≤ 32
  · have ht : Real.pi / 2 * (r / 32) ∈ Set.Icc 0 (Real.pi / 2) := by
      constructor
      · positivity
      · have : r / 32 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hr32
        nlinarith [Real.pi_pos]
    have h := fluidInner_quadForm_ge fluidTableFacts (fun m hm ↦ fluidInnerNodeCheck_all hm)
      hbudI ht hθ w
    have hentry : ∀ s, publishedCompensation.sphericalEntry s r θ =
        publishedCompensation.normalizedEntry s (Real.pi / 2 * (r / 32)) θ :=
      fun s ↦ publishedCompensation.sphericalEntry_eq_unitRadialEntry s hr32 _
    rw [fluidInnerScale_radius] at h
    simp only [hentry]
    have e : ∀ s, symmetricSixWeight w s * (publishedCompensation.normalizedEntry s
        (Real.pi / 2 * (r / 32)) θ + fluidSymGrad s (Real.arctan (r / 22)) θ) =
        symmetricSixWeight w s * fluidSymGrad s (Real.arctan (r / 22)) θ +
          symmetricSixWeight w s * publishedCompensation.normalizedEntry s
            (Real.pi / 2 * (r / 32)) θ := fun s ↦ by ring
    simp only [e, Finset.sum_add_distrib] at h
    exact h
  · have hr32' : 32 ≤ r := (not_le.mp hr32).le
    have hu : 22 / r ∈ Set.Icc 0 (11 / 16) := by
      constructor
      · positivity
      · rw [div_le_iff₀ hr]; linarith
    have h := fluidOuter_quadForm_ge fluidTableFacts (fun m hm ↦ fluidOuterNodeCheck_all hm)
      hbudO hu hθ w
    have hβ : Real.arctan (r / 22) = Real.pi / 2 - Real.arctan (22 / r) := by
      rw [← Real.arctan_inv_of_pos (by positivity), inv_div]
    have hzero : ∀ s, publishedCompensation.sphericalEntry s r θ = 0 :=
      fun s ↦ publishedCompensation.sphericalEntry_eq_zero_of_le s hr32' θ
    simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero, hβ]
    exact h

end NavierStokes.SpectralProfile
