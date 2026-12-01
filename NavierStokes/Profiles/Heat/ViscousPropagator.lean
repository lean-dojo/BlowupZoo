/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Pulse.Envelope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Energy estimates for the viscous two-mode equation

Section 7.2 reduces the pulse equation (7.5) to a linear ODE `u' = A(t) u + f` along each pulse and
controls its solutions through the envelope `P` of (7.12). A quadratic-form inequality
`⟪x, A x⟫ ≤ (rate + μ)‖x‖²` and a positive envelope with `P' = rate · P` give the envelope estimate
(7.14), which is LeanPDE's `norm_le_envelope_mul_integral`. Both inputs hold for the two-mode
equation. The specialization uses the Euclidean, not product-sup, norm on `ℝ^2` with the coefficient
`coefficient λ damping E = diag(λ, -λ) - damping·I + E` (`coefficient_energy_le`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.2, Step 1: the Euclidean norm inequality behind (7.19), with the
  envelope (7.12) and the damping of the harmonics in (7.18).
-/

public section

namespace NavierStokes.ViscousPropagator

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Reflection in the growing coordinate. -/
@[expose] noncomputable def reflection : ℝ^2 →L[ℝ] ℝ^2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ !₂[x 0, -x 1]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp }

/-- The diagonal operator `diag(λ, -λ)` on `ℝ^2`. -/
@[expose] noncomputable def diagonal (lam : ℝ) : ℝ^2 →L[ℝ] ℝ^2 := lam • reflection

/-- The two-mode coefficient `diag(λ, -λ) - damping·I + E`, with scalar damping and error operator
`E`. -/
@[expose] noncomputable def coefficient (lam damping : ℝ) (E : ℝ^2 →L[ℝ] ℝ^2) :
    ℝ^2 →L[ℝ] ℝ^2 :=
  diagonal lam - damping • ContinuousLinearMap.id ℝ ℝ^2 + E

/-- For `λ ≥ 0`, the two-mode coefficient satisfies `⟪x, A x⟫ ≤ (λ - damping + ‖E‖)‖x‖²`. -/
theorem coefficient_energy_le {lam : ℝ} (hlam : 0 ≤ lam)
    (damping : ℝ) (E : ℝ^2 →L[ℝ] ℝ^2) (x : ℝ^2) :
    ⟪x, coefficient lam damping E x⟫_ℝ ≤ (lam - damping + ‖E‖) * ‖x‖ ^ 2 := by
  simp only [coefficient, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hd : ⟪x, diagonal lam x⟫_ℝ = lam * ((x 0) ^ 2 - (x 1) ^ 2) := by
    simp [diagonal, reflection, PiLp.inner_apply, Fin.sum_univ_two, pow_two]
    ring
  have hE : ⟪x, E x⟫_ℝ ≤ ‖x‖ * (‖E‖ * ‖x‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (E.le_opNorm x) (norm_nonneg x))
  rw [hd]
  nlinarith [EuclideanSpace.norm_sq_fin_two x, mul_nonneg hlam (sq_nonneg (x 1))]

/-- The exponential-integral envelope has the required scalar ODE exactly. -/
theorem hasDerivAt_envelope {rate : ℝ → ℝ} (hrate : Continuous rate)
    (midpoint t : ℝ) :
    HasDerivAt (GaussianEnvelope.envelope rate midpoint)
      (rate t * GaussianEnvelope.envelope rate midpoint t) t := by
  have h := (intervalIntegral.integral_hasDerivAt_right
    (hrate.intervalIntegrable midpoint t) (hrate.stronglyMeasurableAtFilter _ _)
    hrate.continuousAt).exp
  unfold GaussianEnvelope.envelope
  simpa only [mul_comm] using h

/-- A nonzero integer harmonic only increases nonnegative fundamental damping. -/
theorem high_harmonic_damping {j : ℤ} (hj : j ≠ 0) {D d δ : ℝ}
    (hD : 0 ≤ D) (hd : d - δ ≤ D) : d - δ ≤ (j : ℝ) ^ 2 * D := by
  have hjZ : (1 : ℤ) ≤ j ^ 2 := by
    have := sq_pos_of_ne_zero hj
    omega
  have hjR : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast hjZ
  exact hd.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hjR hD)

/-- The positive reference eigenvalue appearing in the Gaussian construction. -/
@[expose] noncomputable def referenceEigenvalue (lam u ell t : ℝ) : ℝ :=
  lam / Real.sqrt (1 + (PulseGrowth.slotMagnitude u ell t) ^ 2)

/-- The fundamental damping `λ(1 + s²)/(1 + u²)^{3/2}`, where `s` is the slot magnitude. -/
noncomputable def referenceViscosity (lam u ell t : ℝ) : ℝ :=
  lam * (1 + (PulseGrowth.slotMagnitude u ell t) ^ 2) /
    ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- For `λ ≥ 0` the reference eigenvalue `λ/√(1 + s²)` is nonnegative. -/
theorem referenceEigenvalue_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (u ell t : ℝ) :
    0 ≤ referenceEigenvalue lam u ell t :=
  div_nonneg hlam (Real.sqrt_nonneg _)

/-- The reference growth rate of the Gaussian envelope is continuous in time. -/
theorem continuous_referenceRate (lam u ell : ℝ) :
    Continuous (GaussianEnvelope.referenceRate lam u ell) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (GaussianEnvelope.hasDerivAt_referenceRate lam u ell t).continuousAt

end NavierStokes.ViscousPropagator
