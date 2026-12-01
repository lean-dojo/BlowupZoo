/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.WeakProductBound
public import DeGregorio.Certificates.WeightFloor
public import DeGregorio.Certificates.PsiFloor.Conclusion
public import DeGregorio.Stability.TimeDerivative.Coercivity.CanonicalSpatial

/-!
# A concrete velocity constant for the canonical paper energy

The certified floors are `φ ≥ 1/650` and `σ = ψ/50 ≥ 97/250000`.
Their product gives a weak Sobolev velocity constant less than 36.
The canonical specialization uses a compact C¹ odd function minus the compact
spline and its principal-value velocity. Derivatives need not match at the
support endpoints.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the bound of `‖u_x‖_{L^∞}` by `E(t)` through `‖φ⁻¹‖_{L^∞}` and `‖ψ⁻¹‖_{L^∞}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.TimeDerivative.Coercivity

open _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes

/-- The canonical ψ comparison gives the uniform floor for the mixed
derivative weight. -/
theorem derivativeWeight_uniform_floor {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (97 / 250000 : ℝ) ≤ derivativeWeight x := by
  have hxsq : x ^ 2 ≤ 100 := by nlinarith [hx.1, hx.2]
  have hinv : (1 / 100 : ℝ) ≤ 1 / x ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hx.1) hxsq
  have hpsi := comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx
  unfold comparisonPsi at hpsi
  rw [derivativeWeight_eq]
  nlinarith

/-- The product of the proved canonical floors gives a velocity constant
strictly below 36. -/
private theorem product_velocity_constant_lt_thirty_six :
    √(√(1 / ((1 / 650 : ℝ) * (97 / 250000)))) < 36 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 36)).mpr
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 36 ^ 2)).mpr
  norm_num

/-- The canonical principal-value velocity derivative is bounded by
36 times the combined paper energy amplitude. -/
theorem abs_deriv_hilbertPVVelocity_sub_canonical_le
    {g : ℝ → ℝ} {E : ℝ}
    (hg : ContDiff ℝ 1 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (hE : 0 ≤ E)
    (hspatial : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (hbackground : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g x - f₀ x) ≤ E ^ 2) (x : ℝ) :
    |deriv (hilbertPVVelocity (fun y ↦ g y - f₀ y)) x| ≤ 36 * E := by
  have hgc := hasCompactSupport_of_odd hgodd hgsupport
  let ω : ℝ → ℝ := fun y ↦ g y - f₀ y
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  have hcompact := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd ω := odd_sub_interpolatedProfile hgodd exactSlopes
  have hsupport : ∀ y, 10 ≤ y → ω y = 0 := sub_interpolatedProfile_eq_zero hgsupport exactSlopes
  have hu : ContDiff ℝ 1 (hilbertPVVelocity ω) :=
    contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hcompact
  have hp : IsHilbertPair ω (deriv (hilbertPVVelocity ω)) :=
    isHilbertPair_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hcompact
  have hωX : IntegrableOn (fun y ↦ deriv ω y ^ 2 * derivativeWeight y) (Ioo 0 10) :=
    integrableOn_deriv_sq_mul_derivativeWeight hspatial.derivative
  have hφ : ∀ y ∈ Ioo (0 : ℝ) 10, (1 / 650 : ℝ) ≤ weight y :=
    fun _ hy ↦ TimeCoercivity.one_div_650_le_weight hy
  rw [weightedEnergySquared_eq_weak_energies] at hbackground
  have hbound := IsHilbertPair.velocity_le_of_product_lipschitz_energy
    (by norm_num : (0 : ℝ) < 1 / 650) (by norm_num : (0 : ℝ) < 97 / 250000) hE
    hK hcompact hodd hsupport hp hu.continuous_deriv_one hφ
    (fun _ hy ↦ derivativeWeight_uniform_floor hy) hspatial.vorticity hωX hbackground x
  exact hbound.trans
    (mul_le_mul_of_nonneg_right product_velocity_constant_lt_thirty_six.le hE)

end DeGregorio.Stability.TimeDerivative.Coercivity
