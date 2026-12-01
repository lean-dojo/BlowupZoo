/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.DynamicRescaling.TimeDerivative
public import PDE.Analysis.MeasureTheory.Lp.IntegralEnergy

/-!
# Weighted energy evolution for the time-differentiated fields

The differentiated transport and spectral relations are obtained from the
solution. Common local `L²` majorants, taken after multiplication by the
square root of the weight, justify the weighted energy derivative under an
arbitrary spatial measure, including a singular weighted measure. The result is the identity
(12.2) of the supplementary material of Chen, Hou and Huang, with the whole right side
`timeTransportProduction` in place of its two parts `Lω_t` and `∂ₜN(ω)`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the equation for `∂ₜ ω_t` before (12.2) and
  equation (12.2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio

/-- Right-hand side obtained by differentiating the rescaled PDE.
The coefficients are the current fields and derivatives of the rates. -/
def timeTransportProduction (a : ℝ) (fields : Fields)
    (spatialRate vorticityRate : ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearizedTransport a (spatialRate t) (vorticityRate t)
    (deriv spatialRate t) (deriv vorticityRate t)
    (fun y ↦ fields.vorticity y t) (fun y ↦ fields.velocity y t)
    (fun y ↦ (timeDifferentiatedFields fields).vorticity y t)
    (fun y ↦ (timeDifferentiatedFields fields).velocity y t) x

/-- The weighted energy derivative, using common `L²` majorants
after multiplication by the square root of the spatial weight. The measure
can be restricted to the open support interval, so endpoint singularities
of the weight are allowed. -/
theorem hasDerivAt_weighted_time_vorticity_energy_of_rescaledTransport
    {a t : ℝ} {fields : Fields} {spatialRate vorticityRate A B φ : ℝ → ℝ}
    {times : Set ℝ} {μ : Measure ℝ} (hopen : IsOpen times) (ht : t ∈ times)
    (htransport :
      SatisfiesRescaledTransportEquationOn a fields spatialRate vorticityRate times)
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (hω : ∀ᵐ x ∂μ, ∀ s ∈ times,
      ContDiffAt ℝ 2 (Function.uncurry fields.vorticity) (x, s))
    (hu : ∀ᵐ x ∂μ, ∀ s ∈ times,
      ContDiffAt ℝ 2 (Function.uncurry fields.velocity) (x, s))
    (hL : ∀ s ∈ times, DifferentiableAt ℝ spatialRate s)
    (hW : ∀ s ∈ times, DifferentiableAt ℝ vorticityRate s)
    (hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun x ↦ (timeDifferentiatedFields fields).vorticity x s * √(φ x)) μ)
    (hproduction : AEStronglyMeasurable
      (fun x ↦ timeTransportProduction a fields spatialRate vorticityRate x t * √(φ x)) μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hbound : ∀ᵐ x ∂μ, ∀ s ∈ times,
      |(timeDifferentiatedFields fields).vorticity x s * √(φ x)| ≤ A x ∧
        |timeTransportProduction a fields spatialRate vorticityRate x s * √(φ x)| ≤ B x) :
    HasDerivAt
      (fun s ↦ ∫ x, (timeDifferentiatedFields fields).vorticity x s ^ 2 * φ x ∂μ)
      (2 * ∫ x, (timeDifferentiatedFields fields).vorticity x t *
        timeTransportProduction a fields spatialRate vorticityRate x t * φ x ∂μ) t := by
  have hderiv := hasDerivAt_integral_sq_of_memLp_bounds
    (hopen.mem_nhds ht) hmeas hproduction hA hB hbound (by
      filter_upwards [hω, hu] with x hx hux
      intro s hs
      exact (hasDerivAt_time_vorticity_of_rescaledTransport (hopen.mem_nhds hs)
        htransport (hx s hs) (hux s hs) (hL s hs).hasDerivAt
          (hW s hs).hasDerivAt).mul_const (√(φ x)))
  have henergy : (fun s ↦ ∫ x,
      ((timeDifferentiatedFields fields).vorticity x s * √(φ x)) ^ 2 ∂μ) =
      fun s ↦ ∫ x, (timeDifferentiatedFields fields).vorticity x s ^ 2 * φ x ∂μ := by
    funext s
    apply integral_congr_ae
    filter_upwards [hφ] with x hx
    simp only [mul_pow, Real.sq_sqrt hx]
  rw [henergy] at hderiv
  apply hderiv.congr_deriv
  congr 1
  apply integral_congr_ae
  filter_upwards [hφ] with x hx
  calc
    _ = (timeDifferentiatedFields fields).vorticity x t *
        timeTransportProduction a fields spatialRate vorticityRate x t *
          (√(φ x)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

end DeGregorio
