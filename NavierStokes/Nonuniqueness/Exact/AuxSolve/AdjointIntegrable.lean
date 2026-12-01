/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.LinearizationAdjoint
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The adjoint expression of the linearized operator of a decaying field is square integrable

## Motivation

Level 8 shows that the linearized stationary operator `L_A v` of a decaying field `v` at a
bounded base `A` is square integrable on `ℝ³`
(`DecayingFieldBounds.memLp_two_stationaryVelocityLinearization`). The solve of the trial of
(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) uses the adjoint expression `L_A^* v`
(`NavierStokes.stationaryVelocityAdjoint`), which has the transposed term `(∇A)ᵀ v` in the place
of the transport `(v·∇)A`. Is it square integrable under the same hypotheses?

## The idea

The adjoint of a continuous linear map has the norm of the map. So `(∇A)ᵀ v` is bounded
pointwise by the bound of `∇A` times `|v|`, as `(v·∇)A` is, and it is measurable because the
adjoint is continuous on the space of linear maps. The other four terms of the adjoint
expression in dimension three are multiples of `v`, of `x·∇v`, of `(A·∇)v` and of `Δv`, which
level 8 has in `L²` for a decaying field.

## Main results

* `memLp_two_adjoint_fderiv_apply_of_fderiv_bound` (scope: all continuous square integrable
  fields `v` on `ℝ³` and all fields `A` with a bounded derivative): `x ↦ (∇A(x))ᵀ v(x)` is
  square integrable.
* `DecayingFieldBounds.memLp_two_stationaryVelocityAdjoint` (scope: all decaying fields `v` and
  all bounded bases `A` with a bounded derivative, in the sense of level 8): `L_A^* v` is square
  integrable.

## Relations

The two statements are the twins of level 8's `memLp_two_advectiveDerivative_of_fderiv_bound`
and `DecayingFieldBounds.memLp_two_stationaryVelocityLinearization`
(`Profile/LinearizedResidual.lean`), next to which they belong; they use `DecayingFieldBounds`,
`BaseFieldBounds`, `memLp_fderiv_apply_self`, `memLp_two_advectiveDerivative_base` and
`memLp_two_laplacian` of that module, `stationaryVelocityAdjoint` (staged PDEAtlas) and
Mathlib's `ContinuousLinearMap.adjoint` with `LinearIsometryEquiv.norm_map`. The first statement
is the general form of a step of the proof of `November.memLp_two_h0`
(`Exact/Candidates/FiniteRank.lean`), for the stored eigenfunction and the profile.
`Exact/AuxSolve/SolveTables.lean` uses the second for the adjoint residual of a stored odd
field at a profile.

## What stays open

The first statement uses nothing of level 8 but its named instance of the operator norm on
`ℝ^3 →L[ℝ] ℝ^3`, and is stated in dimension three, as its twin. The step of the proof of
`November.memLp_two_h0` is not replaced by a call of the first statement: that module is not
edited here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory

-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`, as in `Exact/Candidates/EigenpairRegularity.lean`.
attribute [local instance] Eigenpair.eigenpairRegularityOpNormedAddCommGroup
  Eigenpair.eigenpairRegularityOpNormedSpace

/-- A continuous square integrable field `v` and a base field `A` with a bounded derivative give
a square integrable transposed term `x ↦ (∇A(x))ᵀ v(x)`. It is the twin of
`memLp_two_advectiveDerivative_of_fderiv_bound` for the adjoint of the derivative, which has the
norm of the derivative. -/
theorem memLp_two_adjoint_fderiv_apply_of_fderiv_bound {v A : ℝ^3 → ℝ^3} (hv : Continuous v)
    (hv₂ : MemLp v 2 volume) (hDA : ∃ C, ∀ x : ℝ^3, ‖fderiv ℝ A x‖ ≤ C) :
    MemLp (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ A x) (v x)) 2 volume := by
  obtain ⟨C, hC⟩ := hDA
  have hmeas : Measurable fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ A x) (v x) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^3)
        (F := ℝ^3)).continuous.measurable.comp (measurable_fderiv ℝ A)).prodMk
          hv.measurable)
  refine hv₂.of_le_mul (c := C) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  calc ‖ContinuousLinearMap.adjoint (fderiv ℝ A x) (v x)‖
      ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ A x)‖ * ‖v x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ A x‖ * ‖v x‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ C * ‖v x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- **The adjoint expression of the linearized operator has finite energy**, for every decaying
field `v` and every bounded base `A` with a bounded derivative: `L_A^* v` is square integrable
on `ℝ³`. The five terms of `stationaryVelocityAdjoint` in dimension three are square integrable
one by one. It is the twin of `memLp_two_stationaryVelocityLinearization`. -/
theorem DecayingFieldBounds.memLp_two_stationaryVelocityAdjoint {v A : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (hA : BaseFieldBounds A) :
    MemLp (stationaryVelocityAdjoint A v) 2 volume := by
  have h1 : MemLp (fun x ↦ fderiv ℝ v x x) 2 volume :=
    memLp_fderiv_apply_self hv.fderiv_bound (p := 2) (by norm_num)
  have h4 := memLp_two_adjoint_fderiv_apply_of_fderiv_bound hv.continuous hv.memLp_two
    hA.fderiv_bound
  exact ((((hv.memLp_two.const_smul ((((3 : ℕ) : ℝ) - 1) / 2)).add
    (h1.const_smul (1 / 2 : ℝ))).sub (hv.memLp_two_advectiveDerivative_base hA)).add h4).sub
    hv.memLp_two_laplacian

end NavierStokes.SpectralProfile
