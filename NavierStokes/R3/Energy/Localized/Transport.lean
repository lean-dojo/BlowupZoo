/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.Compact

/-!
# Transport and pressure with a compact spatial weight

Only the scalar weight has compact support. The velocity, transported field,
and pressure may be arbitrary smooth functions on Euclidean three-space.

## Main results

* `integral_weighted_transport`: the transport energy as a flux through the weight.
-/

noncomputable section

open PDE (partialDeriv)
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.LocalizedDifferenceEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness PDE

/-- The divergence of a scalar-weighted vector field. -/
theorem divergence_weighted {χ : ℝ^3 → ℝ} {v : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v) (x : ℝ^3) :
    (∑ i : Fin 3, ∂[i] (fun y ↦ χ y • v y) x i) =
      fderiv ℝ χ x (v x) + χ x * ∑ i : Fin 3, ∂[i] v x i := by
  have hpartial (i : Fin 3) :
      ∂[i] (fun y ↦ χ y • v y) x i = χ x * ∂[i] v x i + ∂[i] χ x * v x i := by
    change (EuclideanSpace.proj i)
      (fderiv ℝ (fun y ↦ χ y • v y) x (coordinateVector i)) = _
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x)
      (hv.differentiable (by simp) x)]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul,
      partialDeriv]
    rfl
  simp_rw [hpartial]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, fderiv_apply_eq_sum_partialDeriv_mul]
  exact add_comm _ _

/-- A compact scalar weight transfers a directional derivative to the weight
when the vector field is divergence free. -/
theorem integral_weighted_fderiv_apply {χ f : ℝ^3 → ℝ} {v : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hcχ : HasCompactSupport χ)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] v x i) = 0) :
    (∫ x, χ x * fderiv ℝ f x (v x)) =
      -(∫ x, f x * fderiv ℝ χ x (v x)) := by
  have h := CompactEnergy.integral_fderiv_apply hf (hχ.smul hv)
    (show HasCompactSupport (fun x ↦ χ x • v x) from hcχ.smul_right)
  change (∫ x, fderiv ℝ f x (χ x • v x)) =
    -(∫ x, f x * ∑ i : Fin 3, ∂[i] (fun y ↦ χ y • v y) x i) at h
  simpa only [map_smul, smul_eq_mul, divergence_weighted hχ hv, hdiv,
    mul_zero, add_zero] using h

/-- The transport energy becomes a flux through the compact weight. No support
or global integrability assumption is imposed on either vector field. -/
theorem integral_weighted_transport {χ : ℝ^3 → ℝ} {w v : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v)
    (hcχ : HasCompactSupport χ)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] v x i) = 0) :
    (∫ x, χ x * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) =
      -(1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 * fderiv ℝ χ x (v x) := by
  have h := integral_weighted_fderiv_apply hχ (hw.norm_sq ℝ) hv hcχ hdiv
  have hfun : (fun x ↦ χ x * fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) x (v x)) =
      (fun x ↦ 2 * (χ x * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ)) := by
    funext x
    rw [fderiv_normsq hw]
    ring
  rw [hfun, integral_const_mul] at h
  linarith

end NavierStokesR3.LocalizedDifferenceEnergy
