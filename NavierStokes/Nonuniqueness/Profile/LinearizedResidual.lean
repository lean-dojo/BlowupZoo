/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientIntegrability
public import NavierStokes.Nonuniqueness.Profile.HessianWeakDerivatives
public import NavierStokes.Nonuniqueness.Profile.Drift
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import PDE.Fluid.Incompressible.LerayProjection
public import PDE.Analysis.Calculus.Radial.DecayMajorants
public import PDE.FDeriv.Operators
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Square-integrable linearized residuals of decaying fields

Let `v` be a continuous field with finite energy, derivative majorant `C (1+‖x‖)⁻³`, `C²` off
the origin and with square-integrable Hessian, and let `A` be a continuous base with bounded
values and derivative. The dilation term `x · ∇v` then has the majorant `C (1+‖x‖)⁻²`, so the
drift `v + x · ∇v` is square integrable; the Laplacian of `v` is square integrable; and both
transport terms `(A · ∇) v` and `(v · ∇) A` are square integrable. Hence the linearized velocity
residual `L_A v - λ v` of the stationary self-similar operator lies in `L²` for every real `λ`.
Its `L²` class has a Leray projection that is solenoidal, contracts the norm and keeps every
pairing with a solenoidal field. The pressure is not part of this residual.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter IncompressibleFlow SobolevSpace PDE
open scoped ENNReal BigOperators Laplacian RealInnerProductSpace

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- Regularity and decay of a field whose linearized residual is square integrable. -/
structure DecayingFieldBounds (v : ℝ^3 → ℝ^3) : Prop where
  /-- The decaying velocity field is continuous throughout ℝ³. -/
  continuous : Continuous v
  /-- The velocity field is square-integrable with respect to Lebesgue measure on ℝ³. -/
  memLp_two : MemLp v 2 volume
  /-- A nonnegative constant C bounds the derivative norm by C/(1+‖x‖)^3 at every point. -/
  fderiv_bound : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 3
  /-- The velocity field is twice continuously differentiable away from the origin. -/
  contDiffAt : ∀ {x : ℝ^3}, x ≠ 0 → ContDiffAt ℝ 2 v x
  /-- The Hessian field fderiv ℝ (fderiv ℝ v) is square-integrable on ℝ³. -/
  memLp_two_hessian : MemLp (fderiv ℝ (fderiv ℝ v)) 2 volume

/-- Boundedness of a base field and its derivative. -/
structure BaseFieldBounds (A : ℝ^3 → ℝ^3) : Prop where
  /-- The base velocity field is continuous throughout ℝ³. -/
  continuous : Continuous A
  /-- The base velocity has a uniform finite bound in the Euclidean norm. -/
  bound : ∃ C, ∀ x : ℝ^3, ‖A x‖ ≤ C
  /-- The derivative of the base velocity has a uniform finite operator-norm bound. -/
  fderiv_bound : ∃ C, ∀ x : ℝ^3, ‖fderiv ℝ A x‖ ≤ C

/-- The dilation term `x ↦ Dv(x)[x]`, totalized at the origin, is measurable. -/
theorem measurable_fderiv_apply_self (v : ℝ^3 → ℝ^3) :
    Measurable (fun x ↦ fderiv ℝ v x x) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
    ((measurable_fderiv ℝ v).prodMk measurable_id)

/-- A derivative majorant `C (1+‖x‖)⁻³` gives the dilation majorant `C (1+‖x‖)⁻²`. -/
theorem exists_one_add_norm_sq_bound_fderiv_apply_self {v : ℝ^3 → ℝ^3}
    (h : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 3) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ v x x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun x ↦ ?_⟩
  calc
    ‖fderiv ℝ v x x‖ ≤ ‖fderiv ℝ v x‖ * ‖x‖ := (fderiv ℝ v x).le_opNorm x
    _ ≤ (C / (1 + ‖x‖) ^ 3) * ‖x‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ ≤ (C / (1 + ‖x‖) ^ 3) * (1 + ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C / (1 + ‖x‖) ^ 2 := by field_simp

/-- Under the derivative majorant the dilation term lies in every `Lᵖ` with `p > 3/2`. -/
theorem memLp_fderiv_apply_self {v : ℝ^3 → ℝ^3}
    (h : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 3) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fun x ↦ fderiv ℝ v x x) p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_one_add_norm_sq_bound_fderiv_apply_self h
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    (measurable_fderiv_apply_self v).aestronglyMeasurable hC (k := 2)
    (Eventually.of_forall hbound) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

/-- A square-integrable field with the derivative majorant has square-integrable drift. -/
theorem memLp_two_velocityDrift_of_fderiv_bound {v : ℝ^3 → ℝ^3} (hv : MemLp v 2 volume)
    (h : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 3) :
    MemLp (velocityDrift v) 2 volume :=
  hv.add (memLp_fderiv_apply_self h (p := 2) (by norm_num))

/-- A field that is `C²` off the origin with square-integrable Hessian has a square-integrable
coordinate Laplacian. -/
theorem memLp_two_laplacian_of_hessian {v : ℝ^3 → ℝ^3}
    (hv : ∀ {x : ℝ^3}, x ≠ 0 → ContDiffAt ℝ 2 v x)
    (hH : MemLp (fderiv ℝ (fderiv ℝ v)) 2 volume) :
    MemLp (PDE.laplacian v) 2 volume := by
  let T : (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ^3 :=
    ∑ j : Fin 3,
      (ContinuousLinearMap.apply ℝ (ℝ^3) (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (ℝ^3 →L[ℝ] ℝ^3)
          (EuclideanSpace.single j (1 : ℝ)))
  apply MemLp.ae_eq ?_ (hH.continuousLinearMap_comp T)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv hx).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change T (fderiv ℝ (fderiv ℝ v) x) =
    ∑ j : Fin 3, PDE.partialDeriv j (PDE.partialDeriv j v) x
  simp only [T, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (secondPartialDeriv_eq_fderiv j j hd).symm

/-- A bounded continuous transporting field and a square-integrable derivative give
square-integrable transport. -/
theorem memLp_two_advectiveDerivative_of_bound {A v : ℝ^3 → ℝ^3} (hA : Continuous A)
    (hAb : ∃ C, ∀ x : ℝ^3, ‖A x‖ ≤ C) (hD : MemLp (fderiv ℝ v) 2 volume) :
    MemLp (PDE.advectiveDerivative A v) 2 volume := by
  obtain ⟨C, hbound⟩ := hAb
  have hmeas : Measurable (PDE.advectiveDerivative A v) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
      ((measurable_fderiv ℝ v).prodMk hA.measurable)
  apply hD.of_le_mul (c := C) hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ ((fderiv ℝ v x).le_opNorm (A x)).trans
    ((mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- A square-integrable continuous transporting field and a bounded derivative give
square-integrable transport. -/
theorem memLp_two_advectiveDerivative_of_fderiv_bound {v A : ℝ^3 → ℝ^3} (hv : Continuous v)
    (hv₂ : MemLp v 2 volume) (hDA : ∃ C, ∀ x : ℝ^3, ‖fderiv ℝ A x‖ ≤ C) :
    MemLp (PDE.advectiveDerivative v A) 2 volume := by
  obtain ⟨C, hbound⟩ := hDA
  have hmeas : Measurable (PDE.advectiveDerivative v A) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
      ((measurable_fderiv ℝ A).prodMk hv.measurable)
  apply hv₂.of_le_mul (c := C) hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ ((fderiv ℝ A x).le_opNorm (v x)).trans
    (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))

namespace DecayingFieldBounds

variable {v A : ℝ^3 → ℝ^3} (hv : DecayingFieldBounds v) (hA : BaseFieldBounds A)
include hv

/-- The derivative of a decaying field has finite energy. -/
theorem memLp_two_fderiv : MemLp (fderiv ℝ v) 2 volume := by
  obtain ⟨C, hC, hbound⟩ := hv.fderiv_bound
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    (measurable_fderiv ℝ v).aestronglyMeasurable hC (k := 3) (Eventually.of_forall hbound)
    (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- The drift `v + x · ∇v` of a decaying field has finite energy. -/
theorem memLp_two_velocityDrift : MemLp (velocityDrift v) 2 volume :=
  memLp_two_velocityDrift_of_fderiv_bound hv.memLp_two hv.fderiv_bound

/-- The coordinate Laplacian of a decaying field has finite energy. -/
theorem memLp_two_laplacian : MemLp (PDE.laplacian v) 2 volume :=
  memLp_two_laplacian_of_hessian hv.contDiffAt hv.memLp_two_hessian

include hA

/-- Transport of a decaying field by a bounded base has finite energy. -/
theorem memLp_two_advectiveDerivative_base :
    MemLp (PDE.advectiveDerivative A v) 2 volume :=
  memLp_two_advectiveDerivative_of_bound hA.continuous hA.bound hv.memLp_two_fderiv

/-- Transport of a bounded-gradient base by a decaying field has finite energy. -/
theorem memLp_two_advectiveDerivative_field :
    MemLp (PDE.advectiveDerivative v A) 2 volume :=
  memLp_two_advectiveDerivative_of_fderiv_bound hv.continuous hv.memLp_two hA.fderiv_bound

/-- The linearized stationary velocity operator at the base has finite energy. -/
theorem memLp_two_stationaryVelocityLinearization :
    MemLp (stationaryVelocityLinearization A v) 2 volume :=
  (((hv.memLp_two_velocityDrift.const_smul (-(1 / 2) : ℝ)).add
    (hv.memLp_two_advectiveDerivative_base hA)).add
    (hv.memLp_two_advectiveDerivative_field hA)).sub hv.memLp_two_laplacian

end DecayingFieldBounds

/-- The velocity part `L_A v - λ v` of the linearized self-similar residual at the base `A`. -/
def linearizedVelocityResidual (A v : ℝ^3 → ℝ^3) (eigenvalue : ℝ) (x : ℝ^3) : ℝ^3 :=
  stationaryVelocityLinearization A v x - eigenvalue • v x

variable {v A : ℝ^3 → ℝ^3} (hA : BaseFieldBounds A) (hv : DecayingFieldBounds v)
  (eigenvalue : ℝ)

include hA hv in
/-- The linearized velocity residual of a decaying field at a bounded base is square
integrable for every real spectral parameter. -/
theorem memLp_two_linearizedVelocityResidual :
    MemLp (linearizedVelocityResidual A v eigenvalue) 2 volume :=
  (hv.memLp_two_stationaryVelocityLinearization hA).sub (hv.memLp_two.const_smul eigenvalue)

include hA hv in
/-- The residual is square integrable for the fluid pivot measure. -/
theorem memLp_linearizedVelocityResidual_domainMeasure :
    MemLp (linearizedVelocityResidual A v eigenvalue) 2 (domainMeasure 3 Set.univ) := by
  simpa only [domainMeasure, Measure.restrict_univ] using
    memLp_two_linearizedVelocityResidual hA hv eigenvalue

/-- The reconstructed profile is a bounded base with bounded derivative. -/
theorem CandidateCoefficients.baseFieldBounds {M L : ℕ} (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) : BaseFieldBounds B.cartesianVelocity where
  continuous := B.continuous_cartesianVelocity
  bound := by
    obtain ⟨C, _, h⟩ := B.exists_bound_cartesianVelocity
    exact ⟨C, h⟩
  fderiv_bound := by
    obtain ⟨C, _, h⟩ := B.exists_global_bound_fderiv_cartesianVelocity hscale
    exact ⟨C, h⟩

end NavierStokes.SpectralProfile
