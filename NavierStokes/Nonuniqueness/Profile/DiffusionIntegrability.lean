/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.HessianWeakDerivatives
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Finite whole-space diffusion norm of the exact velocity

Every classical second partial derivative of the exact velocity is square integrable, so the full
coordinate Laplacian has finite `L²` norm. The bound is an integrability result, separate from the
small numerical residual.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter PDE
open scoped BigOperators ENNReal

/-- Every full vector-valued mixed second partial of the actual velocity belongs to `L²`. -/
theorem CandidateCoefficients.memLp_two_secondPartialDeriv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (j k : Fin 3) :
    MemLp (PDE.partialDeriv k (PDE.partialDeriv j B.cartesianVelocity)) 2 volume := by
  apply memLp_piLp_iff.mpr
  intro i
  apply MemLp.ae_eq ?_ (B.memLp_two_secondPartialDeriv_cartesianVelocity_component
    hscale i j k)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  have hU : ContDiffAt ℝ 2 B.cartesianVelocity x :=
    (B.contDiffAt_cartesianVelocity hx).of_le (by simp)
  rw [secondPartialDeriv_component_eq_hessian hU i j k,
    secondPartialDeriv_eq_fderiv k j (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]

/-- The actual Cartesian coordinate Laplacian has finite whole-space `L²` norm. -/
theorem CandidateCoefficients.memLp_two_laplacian_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (PDE.laplacian B.cartesianVelocity) 2 volume :=
  memLp_finsetSum Finset.univ (fun i _ ↦
    B.memLp_two_secondPartialDeriv_cartesianVelocity hscale i i)

end NavierStokes.SpectralProfile
