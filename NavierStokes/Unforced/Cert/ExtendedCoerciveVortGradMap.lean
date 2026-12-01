/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveNodes

/-!
# The derivative of the vorticity as a linear function of the second derivative

For a model with a weak second derivative `HW` the vorticity has no derivative at points, so the
coercive theorem writes its gradient as a linear map `vortGradMap` applied to `HW`.
`Breakdown.CoerciveWeak.vortGradMapSecondDerivFieldHolds_proof` checks that for `W` twice
continuously differentiable in `(σ, y)`, `vortGradMap (∇²W(σ, y))` is the derivative at `y` of
`x ↦ curl W(σ, x)`. The formula `Breakdown.CoerciveWeak.Internal.VortGradMap.vortGradMap_apply`,
`vortGradMap A u = curlVec (A u)`, is used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`
and `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsOrbitSecondDeriv`.

## Motivation

For a model profile with a weak second derivative `HW` there is no derivative of the
vorticity at points. The coercive theorem therefore writes the gradient of the vorticity as
a linear map `vortGradMap` applied to `HW`. This module checks that for a profile with two
continuous derivatives this map gives the classical derivative of the vorticity, so that the
statements with `HW` contain the earlier ones. It serves the coercive estimate of an
extended certificate (question `unforced`).

## The idea

The curl of a matrix, `curlVec`, is a linear function of the matrix, hence a continuous
linear map on a space of finite dimension. The vorticity is the curl of the gradient. By the
chain rule its derivative at `y` in the direction `u` is the curl of the second derivative
applied to `u`. An expansion in the coordinate vectors shows that `vortGradMap A u` is the
curl of `A u` for every bilinear map `A`.

## Main results

* **all** `Breakdown.CoerciveWeak.vortGradMapSecondDerivFieldHolds_proof`: the proposition
  `VortGradMapSecondDerivFieldHolds`. For every `W` that is twice continuously differentiable
  in `(σ, y)` and all `σ`, `y`: `vortGradMap (∇²W(σ, y))` is the derivative at `y` of
  `x ↦ curl W(σ, x)`.
* **all** `Breakdown.CoerciveWeak.Internal.VortGradMap.vortGradMap_apply`: for every bilinear
  map `A` on `ℝ³` and every vector `u`, `vortGradMap A u = curlVec (A u)`.
* **definition** `Breakdown.CoerciveWeak.Internal.VortGradMap.curlCLM`: the curl of a matrix
  as a continuous linear map, from the linear map
  `Breakdown.CoerciveWeak.Internal.VortGradMap.curlLinear`.

And 2 further lemmas on coordinates.

## Relations

The proposition is defined in `NavierStokes.Unforced.Cert.ExtendedCoerciveNodes` and
`Breakdown.CoerciveWeak.vortGradMap` in `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The
theorem is the headline theorem `Breakdown.CoerciveWeak.vortGradMap_secondDerivField` of
`NavierStokes.Unforced.Solution`. The formula `vortGradMap_apply` is used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsOrbitSecondDeriv`.

## What stays open

Nothing: the statements hold for every profile with two continuous derivatives and for every
bilinear map.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.VortGradMap

def curlLinear : (Space →L[ℝ] Space) →ₗ[ℝ] Space where
  toFun := curlVec
  map_add' G H := by
    simp only [curlVec, add_apply, PiLp.add_apply, mul_add,
      Finset.sum_add_distrib, add_smul]
  map_smul' c G := by
    simp only [curlVec, smul_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.smul_sum, smul_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring

def curlCLM : (Space →L[ℝ] Space) →L[ℝ] Space := LinearMap.toContinuousLinearMap curlLinear

theorem apply_eq_sum (A : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) :
    A u = ∑ m : Fin 3, u m • A (unitVector m) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
  simp [unitVector, map_sum, map_smul]

/-- For every bilinear map `A` on `ℝ³` and every vector `u`, `vortGradMap A u = curlVec (A u)`. -/
theorem vortGradMap_apply (A : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) :
    vortGradMap A u = curlVec (A u) := by
  rw [apply_eq_sum A u]
  ext k
  simp only [vortGradMap, vortGrad, curlVec, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, smul_apply, unitVector_apply]
  simp [Fin.sum_univ_three, unitVector, EuclideanSpace.inner_single_left]
  ring

end Internal.VortGradMap

open Internal.VortGradMap in
theorem vortGradMapSecondDerivFieldHolds_proof : VortGradMapSecondDerivFieldHolds := by
  intro W hW σ y
  have hσ : ContDiff ℝ 2 (W σ) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hd : Differentiable ℝ (fderiv ℝ (W σ)) :=
    (hσ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hcomp : fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) y
      = curlCLM.comp (secondDerivField W σ y) :=
    (curlCLM.hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
  rw [hcomp]
  ext1 u
  rw [vortGradMap_apply]
  rfl

end CoerciveWeak

end Breakdown
