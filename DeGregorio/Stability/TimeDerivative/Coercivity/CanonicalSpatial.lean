/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.Profile
public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Stability.Refined.EnergyDomain

/-!
# Canonical perturbations and their spatial energy

A smooth compact slice minus the canonical spline is compact Lipschitz, with its
total derivative as global weak derivative. The mixed derivative weight
identifies the paper energy with the sum used by the sharp Hilbert product estimate.
These spatial facts are independent of the evolution and its damping certificate.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, the energy `E(t)² = ⟨ω², φ⟩ + µ ⟨ω_x², ψ⟩` defined before (4.45), and Section 4.4.1,
  the choice `µ = 0.02`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal

namespace DeGregorio.Stability.TimeDerivative.Coercivity

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The derivative weight includes the paper's energy mixing factor. -/
def derivativeWeight : ℝ → ℝ :=
  fun x ↦ energyMix * derivativeEnergyWeight 10 f₀ x

/-- The canonical derivative weight is exactly `ψ/50`. -/
theorem derivativeWeight_eq (x : ℝ) :
    derivativeWeight x = (1 / 50 : ℝ) * derivativeEnergyWeight 10 f₀ x := rfl

/-- The mixed derivative weight is positive at every interior point. -/
theorem derivativeWeight_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < derivativeWeight x := by
  rw [derivativeWeight_eq]
  exact mul_pos (by norm_num)
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx))

/-- Integration with the mixed weight agrees with the derivative summand in
`weightedEnergySquared`, including its factor `μ = 1/50`. -/
private theorem integral_derivativeWeight (ω : ℝ → ℝ) :
    (∫ x in Ioo 0 10, deriv ω x ^ 2 * derivativeWeight x) =
      energyMix * ∫ x in Ioo 0 10, deriv ω x ^ 2 * derivativeEnergyWeight 10 f₀ x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold derivativeWeight
  cas

/-- The paper energy is the sum of the two energies used by weak coercivity. -/
theorem weightedEnergySquared_eq_weak_energies (ω : ℝ → ℝ) :
    weightedEnergySquared originCutoff rightCutoff f₀ ω =
      (∫ x in Ioo 0 10, ω x ^ 2 * weight x) +
        ∫ x in Ioo 0 10, deriv ω x ^ 2 * derivativeWeight x := by
  rw [integral_derivativeWeight]
  rfl

/-- A derivative energy density that is integrable for the weight `ψ` is integrable for the
mixed weight `μ ψ`. -/
theorem integrableOn_deriv_sq_mul_derivativeWeight {ω : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ deriv ω x ^ 2 * derivativeEnergyWeight 10 f₀ x) (Ioo 0 10)) :
    IntegrableOn (fun x ↦ deriv ω x ^ 2 * derivativeWeight x) (Ioo 0 10) := by
  refine (h.const_mul energyMix).congr ?_
  filter_upwards with x
  unfold derivativeWeight
  change energyMix * (deriv ω x ^ 2 * derivativeEnergyWeight 10 f₀ x) =
    deriv ω x ^ 2 * (energyMix * derivativeEnergyWeight 10 f₀ x)
  cas

variable {g : ℝ → ℝ}

local notation "ω" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity ω

/-- Subtracting the canonical compact spline from a compact C¹ slice gives a
compact Lipschitz perturbation, without a derivative matching condition at ±10. -/
theorem exists_lipschitzWith_sub_canonical
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ K : ℝ≥0, LipschitzWith K ω := by
  obtain ⟨Kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨Kg, hgl⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  exact ⟨Kg + Kf, hgl.sub hf⟩

/-- The canonical difference has its total derivative as a global weak
H¹ derivative. This identity remains valid across the support endpoint corners. -/
theorem weak_derivative_sub_canonical
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Evolution.HasWeakTimeDerivativeOn univ ω (deriv ω) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  exact Calculus.hasWeakTimeDerivativeOn_of_lipschitzWith_compactSupport hK
    (hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes))

/-- The local origin C² hypothesis used by singular origin arguments follows
from the canonical spline equations; no endpoint derivative is involved. -/
theorem contDiffAt_two_sub_canonical_origin (hg : ContDiff ℝ 2 g) :
    ContDiffAt ℝ 2 ω 0 :=
  hg.contDiffAt.sub (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
    (Ioo_mem_nhds (by norm_num) (by norm_num)))

/-- Finite paper derivative energy forces the perturbation's origin slope to
vanish. -/
theorem deriv_sub_canonical_zero_of_weighted_energy
    (hg : ContDiff ℝ 2 g)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ ω) :
    deriv ω 0 = 0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  exact derivative_zero_of_derivativeEnergy (by norm_num : (0 : ℝ) < 10) hK
    (odd_interpolatedProfile exactSlopes).map_zero
    (interpolatedProfile_eq_zero exactSlopes (by norm_num))
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
    ((contDiffAt_two_sub_canonical_origin hg).derivWithin
      (m := 1) (by norm_num)).continuousAt henergy.derivative

end DeGregorio.Stability.TimeDerivative.Coercivity
