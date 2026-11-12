/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Energy.Majorants
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Scalar form of the correction energy estimate

The right-hand side of the correction energy estimate is bounded by the shrinking-radius expression
`C (X + X² + r) + (Ṙ / R + C (R⁻¹ + R_c) (B₀ + X)) Y`, where `X` is the metric energy, `Y` the
radius loss, `r` the residual and `C` the combined constant. The zero-initial mild formula has zero
trace, and an affine radius has its time derivative at every interior point after clamped
extension.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionEnergyScalar

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.GevreyMetricEstimate Euler.VolterraConvolution Euler.SobolevHeat
  Euler.GevreyMetricComparison Euler.GevreyDifferentiatedEquation Euler.WeightedCylinderEnergy
  Euler.FiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The finite metric energy of zero is zero. -/
theorem energyNorm_zero {q : ℕ} (N : ℕ) (hN : N + 6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) : energyNorm period N hN ρ K
    (0 : SobolevSpace period q) = 0 := by
  unfold energyNorm weightedMetricSum
  apply Finset.sum_eq_zero
  intro I _
  have hzero : energyValues period 6 N hN (0 : SobolevSpace period q) I = fun _ ↦ 0 := by
    funext a
    rw [← energyWordOperator_apply, map_zero]
  rw [hzero]
  simp [familyMetricNorm, familyEnergy]

/-- The zero-initial mild formula has zero trace. -/
theorem zero_mild_trace {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T, e t = heatOperator period (q+1) (2*ν*t.val).toNNReal 0 +
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    e ⟨0,le_rfl,hT⟩ = 0 := by
  have h := hsol ⟨0,le_rfl,hT⟩
  simpa only [map_zero, intervalIntegral.integral_same, add_zero] using h

/-- A prescribed affine radius has its time derivative at every interior point after clamped
extension. -/
theorem affine_radius_derivative (T : ℝ) (hT : 0 ≤ T) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (ρ0 A : ℝ) (hR : ∀ t, R t = ρ0 - A * t.val) (hRdot : ∀ t, Rdot t = -A)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t := by
  have hm : HasDerivAt (fun r : ℝ ↦ A*r) A t := by cas
  have ha : HasDerivAt (fun r : ℝ ↦ ρ0-A*r) (-A) t := HasDerivAt.const_sub ρ0 hm
  have he : extendPath T hT R =ᶠ[𝓝 t] fun r ↦ ρ0-A*r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    change R (projIcc 0 T hT r) = _
    rw [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]
    exact hR ⟨r,hr.1.le,hr.2.le⟩
  exact (ha.congr_of_eventuallyEq he).congr_deriv (hRdot (projIcc 0 T hT t)).symm

end Euler.CorrectionEnergyScalar
