/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.HigherOrder
public import PDE.Analysis.Calculus.RightDerivativeIBP
import CAS.ExactTactic

/-!
# Transport identities for the refined derivative estimate

The monotone comparison function in (8.7) of the supplementary material of Chen, Hou and Huang
may be piecewise linear. Right
derivatives suffice for the integration by parts; continuity is imposed separately.
The endpoint fluxes are limits from the interior, allowing singular profile weights.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equations (8.7), (8.8), (8.13) and (8.14).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DeGregorio.LinearStability

/-- Equation (8.7), retaining both endpoint terms. The interpolant `K` need only
have right derivatives, as is the case for the paper's monotone linear spline. -/
private theorem integral_profile_cross_eq_comparison
    {L left right : ℝ} {B K KX omega omegaX : ℝ → ℝ}
    (hL : 0 < L) (hK : ContinuousOn K (Ioo 0 L))
    (hKd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt K (KX x) (Ioi x) x)
    (homega : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hbulk : IntegrableOn (fun x ↦ KX x * omega x ^ 2) (Ioo 0 L))
    (hcross : IntegrableOn (fun x ↦ omega x * omegaX x * K x) (Ioo 0 L))
    (herror : IntegrableOn (fun x ↦ omega x * omegaX x * (B x - K x)) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[>] 0) (𝓝 left))
    (hright : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[<] L) (𝓝 right)) :
    (∫ x in Ioo 0 L, omega x * omegaX x * B x) =
      (∫ x in Ioo 0 L, omega x * omegaX x * (B x - K x)) +
        (right - left) / 2 - (1 / 2 : ℝ) * ∫ x in Ioo 0 L, KX x * omega x ^ 2 := by
  have hsq : ∀ x ∈ Ioo 0 L,
      HasDerivWithinAt (fun y ↦ omega y ^ 2) (2 * omega x * omegaX x) (Ioi x) x := by
    intro x hx
    convert ((homega x hx).hasDerivWithinAt.pow 2) using 1
    simp
  have hint : IntegrableOn (fun x ↦ K x * (2 * omega x * omegaX x)) (Ioo 0 L) := by
    apply (hcross.const_mul 2).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have h := PDE.Analysis.integral_Ioo_mul_deriv_right hL hK
    ((HasDerivAt.continuousOn homega).pow 2) hKd hsq hbulk hint hleft hright
  have htwice : (∫ x in Ioo 0 L, K x * (2 * omega x * omegaX x)) =
      2 * ∫ x in Ioo 0 L, omega x * omegaX x * K x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  rw [htwice] at h
  simp only [Pi.pow_apply] at h
  have hexpand : (∫ x in Ioo 0 L, omega x * omegaX x * B x) =
      (∫ x in Ioo 0 L, omega x * omegaX x * (B x - K x)) +
        ∫ x in Ioo 0 L, omega x * omegaX x * K x := by
    rw [← integral_add herror hcross]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  rw [hexpand]
  linarith

/-- Equation (8.13) with the choices `d₀ = 0.15` and error `0.1`.
The coefficient approximation and its nonnegative slope are profile certificates;
the pairing estimate follows from IBP and weighted Cauchy–Schwarz. -/
theorem integral_profile_cross_le_refined
    {L : ℝ} {B K KX omega omegaX phi psi : ℝ → ℝ}
    (hL : 0 < L) (hK : ContinuousOn K (Ioo 0 L))
    (hKd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt K (KX x) (Ioi x) x)
    (homegaD : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hmono : ∀ x ∈ Ioo 0 L, 0 ≤ KX x)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hpsi : ∀ x ∈ Ioo 0 L, 0 ≤ psi x)
    (hcompare : ∀ x ∈ Ioo 0 L,
      |B x - K x| ≤ (1 / 10 : ℝ) * √(phi x) * √(psi x))
    (homega : MemLp (fun x ↦ omega x * √(phi x)) 2 (volume.restrict (Ioo 0 L)))
    (homegaX : MemLp (fun x ↦ omegaX x * √(psi x)) 2 (volume.restrict (Ioo 0 L)))
    (hbulk : IntegrableOn (fun x ↦ KX x * omega x ^ 2) (Ioo 0 L))
    (hcross : IntegrableOn (fun x ↦ omega x * omegaX x * K x) (Ioo 0 L))
    (herror : IntegrableOn (fun x ↦ omega x * omegaX x * (B x - K x)) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun x ↦ K x * omega x ^ 2) (𝓝[<] L) (𝓝 0)) :
    (∫ x in Ioo 0 L, omega x * omegaX x * B x) ≤
      (3 / 20 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2 * phi x) +
        (1 / 60 : ℝ) * ∫ x in Ioo 0 L, omegaX x ^ 2 * psi x := by
  have hid := integral_profile_cross_eq_comparison hL hK hKd homegaD hbulk hcross herror
    hleft hright
  have hn : 0 ≤ ∫ x in Ioo 0 L, KX x * omega x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo (fun x hx ↦ mul_nonneg (hmono x hx) (sq_nonneg _))
  have hcs := abs_integral_mixed_weight_le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    hphi hpsi hcompare homega homegaX
  have hy := derivative_cross_young (C₁ := 1 / 10) (ε := 1 / 60)
    (integral_weighted_sq_nonneg (omega := omega) hphi)
    (integral_weighted_sq_nonneg (omega := omegaX) hpsi) (by norm_num)
  have hnum : (4 * (1 / 60 : ℝ))⁻¹ * (1 / 10 : ℝ) ^ 2 = 3 / 20 := by cas
  rw [hnum] at hy
  linarith [le_abs_self (∫ x in Ioo 0 L, omega x * omegaX x * (B x - K x))]

/-- Equation (8.14) from the product derivative, with endpoint fluxes.
Here `A = ω̄xx ψ`; a right derivative admits continuous piecewise smooth coefficients. -/
theorem integral_velocity_profile_derivative_eq
    {L c left right : ℝ} {u uX A AX omega omegaX : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (uX x) x)
    (hA : ContinuousOn A (Ioo 0 L))
    (hAd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt A (AX x) (Ioi x) x)
    (homega : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hfirst : IntegrableOn (fun x ↦ (c + uX x) * A x * omega x) (Ioo 0 L))
    (hsecond : IntegrableOn (fun x ↦ transportProfile c u x * AX x * omega x) (Ioo 0 L))
    (hraw : IntegrableOn (fun x ↦ transportProfile c u x * A x * omegaX x) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ transportProfile c u x * A x * omega x)
      (𝓝[>] 0) (𝓝 left))
    (hright : Tendsto (fun x ↦ transportProfile c u x * A x * omega x)
      (𝓝[<] L) (𝓝 right)) :
    -(∫ x in Ioo 0 L, transportProfile c u x * A x * omegaX x) =
      (∫ x in Ioo 0 L, (c + uX x) * A x * omega x) +
        (∫ x in Ioo 0 L, transportProfile c u x * AX x * omega x) + left - right := by
  have ht : ∀ x ∈ Ioo 0 L,
      HasDerivAt (transportProfile c u) (c + uX x) x :=
    fun x hx ↦ (hasDerivAt_const_mul c).add (hu x hx)
  have hi : IntegrableOn (fun x ↦
      ((c + uX x) * A x + transportProfile c u x * AX x) * omega x) (Ioo 0 L) := by
    apply (hfirst.add hsecond).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have h := PDE.Analysis.integral_Ioo_mul_deriv_right hL
    ((HasDerivAt.continuousOn ht).mul hA) (HasDerivAt.continuousOn homega)
    (fun x hx ↦ (ht x hx).hasDerivWithinAt.mul (hAd x hx))
    (fun x hx ↦ (homega x hx).hasDerivWithinAt) hi hraw hleft hright
  have hexpand : (∫ x in Ioo 0 L,
      ((c + uX x) * A x + transportProfile c u x * AX x) * omega x) =
      (∫ x in Ioo 0 L, (c + uX x) * A x * omega x) +
        ∫ x in Ioo 0 L, transportProfile c u x * AX x * omega x := by
    rw [← integral_add hfirst hsecond]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  rw [hexpand] at h
  simp only [Pi.mul_apply] at h
  linarith

end DeGregorio.LinearStability
