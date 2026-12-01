/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.AxisSwirl
import NavierStokes.Robustness.ResidualLine
import NavierStokes.Robustness.Theorem
import PDE.Solution.Singularity.FiniteTime.Riccati.Explicit
import Questions.NavierStokes

/-!
# The strain of the flow at the singular point, and perturbations that do not vanish there

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): if the force or the
starting velocity is changed a little, does the fluid still blow up? This module treats a change
of the flow at the singular point itself. Add to the flow of the construction a regular velocity
that does not vanish at the singular point `(1, 0)`, with a regular pressure: which force does
the momentum equation of the changed fields require? The answer also bears on question `force`
(Hou's second question): the required force is unbounded near the singular point, while the
force of the construction is smooth there.

## The idea

For times close to the singular time and on a small ball around the origin, the flow of the
construction is the base flow of Section 5 of the paper, rescaled to the viscosity. So its
derivative in space at the origin is that of the base flow, which is computed on the axis: for
`t` close to `1`,

* `D_x u (t, 0) e_z = 4 / (1 - t) · e_z`, and
* `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every vector `w`.

The number `4` is the slope of the axial datum `U∗ = 4 η + j` of (B.1); it does not depend on the
viscosity or on the free data of the profile. The second statement follows from the first: the
derivative commutes with the rotations about the axis, so it is a rotation and dilation of the
horizontal plane and a dilation of the axis, and it has trace zero, so the horizontal dilation is
`-2 / (1 - t)`.

The consequence is a rigidity statement at order zero. Add to the flow `(u, p)` a velocity `δ`
of class `C²` and a pressure `ϖ` of class `C¹` at the singular point `(1, 0)` of space-time. The
momentum residual of `(u + δ, p + ϖ)` at `(t, 0)` contains the term `D_x u (t, 0) δ (t, 0)`, of
norm at least `2 ‖δ (t, 0)‖ / (1 - t)`, and every other term at the origin is of size
`(1 - t)^(-(1/2 + h))` at most. So if `δ (1, 0) ≠ 0` the norm of that residual tends to infinity
along the points `(t, 0)`, and if it is bounded there then `δ (1, 0) = 0`. No divergence-free
hypothesis is made on `δ`: the residual is the force that the momentum equation of the perturbed
fields requires, and it does not make them a solution of the incompressible equations. The
gradient of the pressure perturbation must be bounded for this: see "What stays open".

## Main results

* **definition** `NavierStokesR3.selectedBase`: the base velocity of the selected construction at
  viscosity one.
* **definition** `NavierStokesR3.CoreIsBase`: `CoreIsBase ν u` says that for `t` close to `1` the
  velocity `u` equals `scaledVelocity ν selectedBase` on a ball `‖x‖ < c √(1 - t)`.
* **definition** `NavierStokesR3.AxisStrain`: `AxisStrain u` says that there are `0 < h ≤ 1/1000`,
  `j > 0` and `T < 1` such that for `T < t < 1` the velocity at the origin is
  `j (1 - t)^(-(1/2 + h)) e_z`, the slice `u (t, ·)` is differentiable at `0`, and the two
  statements above hold.
* **general lemma** `NavierStokes.OriginStrain.apply_eq_pack`,
  `NavierStokes.OriginStrain.entries_of_comm`, `NavierStokes.OriginStrain.norm_apply_ge`: a
  continuous linear map `A` of `ℝ³` that commutes with the rotations about the vertical axis is
  `w ↦ (a w₀ - b w₁, b w₀ + a w₁, c w₂)`; so `(A e₁)₁ = (A e₀)₀` and `(A e₀)₂ = (A e₁)₂ = 0`; if its
  trace is zero then `|c| / 2 · ‖w‖ ≤ ‖A w‖`.
* **general lemma** `NavierStokes.OriginStrain.comm_frame_of_hasFDerivAt`: the derivative at `0` of
  a map that commutes with these rotations near `0` commutes with them.
* **family** `NavierStokes.OriginStrain.baseVelocity_axis`,
  `NavierStokes.OriginStrain.velocity_axis`: on the axis the base velocity of Section 5 is
  `q ^ (-(1/2 + h)) (4 η + j) e_z`, with `q` and `η` the similarity scale and angle of the point
  `(t, (0, 0, z))`, for every `t < 1` and every `z`; for every cone certificate and modulation.
* **family** `NavierStokes.OriginStrain.hasDerivAt_velocity_axis`,
  `NavierStokes.OriginStrain.spatialDerivative_base_axis`,
  `NavierStokes.OriginStrain.base_strain`: the two statements above for every base velocity, at
  every time `t < 1`.
* **family** `NavierStokes.OriginStrain.spatialDerivative_base_comm`,
  `NavierStokes.OriginStrain.spatialDerivative_origin`: for `t < 1` the derivative
  `A = D_x u_B (t, 0)` of every base velocity at the origin commutes with the rotations about the
  axis, and `(A e₀)₀ = (A e₁)₁ = -2 / (1 - t)`, `(A e₀)₂ = (A e₁)₂ = 0`. With the axial column
  and the rotation `(A e₀)₁ = -(A e₁)₀` of `AxisSwirl.spatialDerivative_axis` these are all nine
  entries.
* **family** `NavierStokesR3.AxisStrain.of_base`, `NavierStokesR3.AxisStrain.at_viscosity`,
  `NavierStokesR3.AxisStrain.of_eq_on_core`: every base velocity has `AxisStrain`; the rescaling
  (10.22) to a viscosity `ν > 0` keeps it; it depends on the field on a ball `‖x‖ < c √(1 - t)`
  only.
* **family** `NavierStokesR3.CoreIsBase.axisStrain`, `NavierStokesR3.CoreIsBase.eventuallyEq`:
  every field with `CoreIsBase ν` has `AxisStrain` (for `ν > 0`) and equals the rescaled base
  velocity near every point `(t, 0)` with `t` close to `1`.
* **construction** `NavierStokesR3.breakdown_coreIsBase`: for every viscosity `ν > 0` there are a
  velocity, a pressure, a force and a compact set with the properties of Theorem 1.1, no global
  smooth solution of bounded energy, `RefinedProperties` and `CoreIsBase ν`.
* **construction** `NavierStokesR3.breakdown_axisStrain`: the same existence statement with
  `AxisStrain` in place of `CoreIsBase ν`: for the constructed flow and `t` close to `1`,
  `D_x u (t, 0) e_z = 4 / (1 - t) · e_z` and `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every
  `w`.
* **general lemma** `NavierStokes.OriginStrain.fderiv_fderiv_spaceSlice`,
  `NavierStokes.OriginStrain.spatialLaplacian_eq_sum`,
  `NavierStokes.OriginStrain.norm_temporalDerivative_le`,
  `NavierStokes.OriginStrain.norm_spatialDerivative_le`,
  `NavierStokes.OriginStrain.norm_pressureGradient_le`,
  `NavierStokes.OriginStrain.eventually_bounds`: the Laplacian of a field that is twice
  differentiable on space-time at a point is a sum of values of its second derivative; the time
  derivative, the derivative in space and the pressure gradient are bounded by the full
  derivative; so the terms of the equations of a velocity of class `C²` and a pressure of class
  `C¹` at a point of space-time are bounded near that point.
* **general lemma** `NavierStokesR3.norm_spatialDerivative_apply_le`: for every viscosity, for
  fields that are `RegularAt` the point and pressures whose space slices are differentiable there,
  the norm of `D_x u (t, x) δ (t, x)` is at most the sum of the norms of the residuals of
  `(u + δ, p + ϖ)` and of `(u, p)` and of the other terms of the residual of a sum.
* **family** `NavierStokesR3.AxisStrain.perturbation_le`,
  `NavierStokesR3.AxisStrain.tendsto_residual_atTop`: for every field with `AxisStrain` and a
  perturbation with all fields regular and its terms at most `C` at the points `(t, 0)`, `t`
  close to `1`: `2 / (1 - t) · ‖δ (t, 0)‖` is at most the two residuals plus `C (2 + |ν| + C)`
  plus `C j (1 - t)^(-(1/2 + h))`; if the residual of `(u, p)` is bounded at the points `(t, 0)`
  and `‖δ (t, 0)‖ ≥ m > 0`, the residual of the perturbed fields tends to infinity.
* **family** `NavierStokesR3.ProblemStatement.CandidateProperties.tendsto_residual_atTop`: for
  every flow with the properties of Theorem 1.1 and `AxisStrain`, with `δ` of class `C²` and `ϖ`
  of class `C¹` at `(1, 0)` and `δ (1, 0) ≠ 0`, the residual of the perturbed fields tends to
  infinity along the points `(t, 0)`.
* **construction** `NavierStokesR3.breakdown_order_zero`: for every viscosity `ν > 0` there is
  a flow with the properties of Theorem 1.1, `RefinedProperties` and `CoreIsBase ν` for which
  this holds: for every `δ` of class `C²` and `ϖ` of class `C¹` at `(1, 0)` with `δ (1, 0) ≠ 0`,
  the residual of `(u + δ, p + ϖ)` tends to infinity in norm along the points `(t, 0)`. The
  pressure correction is not arbitrary, and `δ` is not assumed divergence free.

## Relations

* `NavierStokesR3.breakdown_coreIsBase` is proved from `NavierStokesR3.selected_candidate_one_core`
  (`NavierStokes.Robustness.Theorem`), as `NavierStokesR3.breakdown_refined` is. The statement
  of `breakdown_refined` is that of `breakdown_coreIsBase` without `CoreIsBase ν`. `CoreIsBase ν`
  is the reason for two properties of `breakdown_refined`: the velocity
  `j (1 - t)^(-(1/2 + h)) e_z` at the origin and the symmetry under the rotations about the
  vertical axis on a ball around the origin.
* `NavierStokesR3.breakdown_axisStrain` is a corollary of `NavierStokesR3.breakdown_coreIsBase`, by
  `NavierStokesR3.CoreIsBase.axisStrain`. `NavierStokesR3.breakdown_order_zero` is a corollary
  of `breakdown_coreIsBase` and
  `NavierStokesR3.ProblemStatement.CandidateProperties.tendsto_residual_atTop`, which is a
  corollary of `NavierStokesR3.AxisStrain.tendsto_residual_atTop`, which follows from
  `NavierStokesR3.AxisStrain.perturbation_le`.
* `NavierStokesR3.norm_spatialDerivative_apply_le` uses the residual of a sum,
  `NavierStokesR3.ResidualLine.residual_add`. The regularity and the bounded residual of a flow
  of Theorem 1.1 are `NavierStokesR3.ResidualLine.candidate_regular` and
  `NavierStokesR3.ResidualLine.candidate_boundedNear`.
* For the base flow, `NavierStokes.AnnularSlowBase.origin` is the case `z = 0` of
  `NavierStokes.OriginStrain.velocity_axis`, and the symmetry is
  `NavierStokes.AxisymmetricCore.annularVelocity_frame`. The rotation of the core, the entry
  `(A e₀)₁`, is the angular velocity of the vortex, computed in `NavierStokes.AxisSwirl`
  (`NavierStokes.AxisSwirl.spatialDerivative_axis`, `NavierStokes.AxisSwirl.angularVelocity_zero`).
* `NavierStokes.Robustness.CoreCurl` uses `CoreIsBase` and `breakdown_coreIsBase`
  (`NavierStokesR3.CoreIsBase.originCurl`, `NavierStokesR3.breakdown_scalar_curl`). The modules
  of `NavierStokes/SelfSimilar/` use `CoreIsBase`, `AxisStrain` and the formulas on the axis
  (`NavierStokes.SelfSimilar.gradient_of_coreIsBase`,
  `NavierStokes.SelfSimilar.exponents_of_axisStrain`,
  `NavierStokes.SelfSimilar.breakdown_not_selfSimilar`,
  `NavierStokes.SelfSimilar.tendsto_zoom_axis`).

## What stays open

* Order zero only. Nothing is proved about a perturbation that vanishes at the singular point:
  whether its derivatives there must vanish as well (flatness) is not addressed.
* The pressure perturbation is of class `C¹` at the singular point, so its gradient is bounded
  near it. This restriction is essential at the points `(t, 0)`, where the residual is
  evaluated: a pressure that is linear in `x`, `ϖ (t, x) = -⟨D_x u (t, 0) δ (t, 0), x⟩`, cancels
  the term `D_x u (t, 0) δ (t, 0)` there, and its gradient has norm at least
  `2 ‖δ (t, 0)‖ / (1 - t)`. So the statement is not "for every pressure", and a pressure
  correction that is singular at the singular point is not covered. What such a correction
  leaves of the force away from the points `(t, 0)` is not studied here.
* `CoreIsBase` and `AxisStrain` are proved for the fields that the proof supplies. They are not
  statements about every flow with the properties of Theorem 1.1.
* The perturbed fields satisfy the momentum equation with another force, the residual of the
  statement; `δ` is not assumed divergence free. Nothing is said about solutions with the same
  force.
* The residual is evaluated at the points `(t, 0)` only.
* The rotation of the core is not computed in this file: the entry `b = (D_x u (t, 0) e₀)₁` of
  the derivative at the origin, half the vertical vorticity there, is the angular velocity of
  `AxisSwirl.spatialDerivative_axis` and `AxisSwirl.angularVelocity_zero`. The lower bound
  `2 / (1 - t)` uses the strain only and is not claimed to be sharp.
* The constants `h`, `j`, `T` come from existence statements and are not computed; "close to `1`"
  means `T < t < 1` for the `T` of `AxisymmetricCore.exists_core`.

## Implementation notes

The fields of `NavierStokesR3.breakdown_refined` are hidden behind its existential quantifier.
`breakdown_coreIsBase` and `breakdown_refined` therefore both start from
`selected_candidate_one_core`, which keeps the equality with the base velocity on the core, and
later modules can start from `CoreIsBase`. The residual of a sum is
`NavierStokesR3.ResidualLine.residual_add`, and `selectedBase` is
`ResidualLine.selectedBaseVelocity` at the budget of the selected construction, so the statements of
that file about the base flow apply to it. No private lemma of the default library is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Equations (4.1), (4.3) to (4.5): the similarity variables and the Cartesian form of the leading
  field; (B.1): the axis datum `U∗ = 4 η + j`; Lemma 5.1: the corrections of positive order
  vanish on the axis; Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.OriginStrain

open ProblemStatement
open CylindricalResidual (frame frame_apply)
open AxisymmetricResidual (pack pack_zero pack_one pack_two)

/-! ## Linear maps that commute with the rotations about the vertical axis -/

/-- The half turn about the vertical axis: `(a, b, c) ↦ (-a, -b, c)`. -/
theorem frame_pi (w : ℝ^3) : frame Real.pi w = pack (-w 0) (-w 1) (w 2) := by
  rw [frame_apply]
  simp

/-- The quarter turn about the vertical axis: `(a, b, c) ↦ (-b, a, c)`. -/
theorem frame_pi_div_two (w : ℝ^3) : frame (Real.pi / 2) w = pack (-w 1) (w 0) (w 2) := by
  rw [frame_apply]
  simp

/-- **Linear maps that commute with the rotations about the vertical axis.** If the continuous
linear map `A` of `ℝ³` commutes with every rotation `frame θ`, then in Cartesian components
`A w = (a w₀ - b w₁, b w₀ + a w₁, c w₂)` with `a = (A e₀)₀`, `b = (A e₀)₁` and `c = (A e₂)₂`:
a rotation and dilation of the horizontal plane and a dilation of the axis. Only the half turn
and the quarter turn are used.

Why it matters: it reduces the derivative of an axisymmetric field at a point of the axis to
three numbers `a`, `b`, `c`.
Proof idea: the half turn fixes `e₂` and reverses `e₀`, which removes the mixed entries. The
quarter turn sends `e₀` to `e₁`, which gives the second column from the first. -/
theorem apply_eq_pack {A : ℝ^3 →L[ℝ] ℝ^3}
    (hA : ∀ (θ : ℝ) (w : ℝ^3), A (frame θ w) = frame θ (A w)) (w : ℝ^3) :
    A w = pack (A (coordinateVector 0) 0 * w 0 - A (coordinateVector 0) 1 * w 1)
      (A (coordinateVector 0) 1 * w 0 + A (coordinateVector 0) 0 * w 1)
      (A (coordinateVector 2) 2 * w 2) := by
  have e0 : (coordinateVector 0 : ℝ^3) = pack 1 0 0 := by simp [pack]
  have e2 : (coordinateVector 2 : ℝ^3) = pack 0 0 1 := by simp [pack]
  -- The half turn fixes `e₂` and reverses `e₀`; the quarter turn sends `e₀` to `e₁`.
  have hπ2 : frame Real.pi (coordinateVector 2) = coordinateVector 2 := by
    rw [frame_pi, e2]
    simp
  have hπ0 : frame Real.pi (coordinateVector 0) = -coordinateVector 0 := by
    rw [frame_pi, e0]
    simp only [pack_zero, pack_one, pack_two]
    simp [pack]
  have hq0 : frame (Real.pi / 2) (coordinateVector 0) = coordinateVector 1 := by
    rw [frame_pi_div_two, e0]
    simp only [pack_zero, pack_one, pack_two]
    simp [pack]
  -- The half turn at `e₂`: the column `A e₂` has no horizontal component.
  have h2 := hA Real.pi (coordinateVector 2)
  rw [hπ2, frame_pi] at h2
  have h20 : A (coordinateVector 2) 0 = 0 := by
    have h := congrArg (fun y : ℝ^3 ↦ y 0) h2
    simp only [pack_zero] at h
    linarith
  have h21 : A (coordinateVector 2) 1 = 0 := by
    have h := congrArg (fun y : ℝ^3 ↦ y 1) h2
    simp only [pack_one] at h
    linarith
  -- The half turn at `e₀`: the column `A e₀` has no vertical component.
  have h0 := hA Real.pi (coordinateVector 0)
  rw [hπ0, map_neg, frame_pi] at h0
  have h02 : A (coordinateVector 0) 2 = 0 := by
    have h := congrArg (fun y : ℝ^3 ↦ y 2) h0
    simp only [pack_two, PiLp.neg_apply] at h
    linarith
  -- The quarter turn: the column `A e₁` is the column `A e₀` turned by a quarter.
  have h1 : A (coordinateVector 1) = pack (-(A (coordinateVector 0) 1))
      (A (coordinateVector 0) 0) (A (coordinateVector 0) 2) := by
    rw [← hq0, hA, frame_pi_div_two]
  have hpack : pack (w 0) (w 1) (w 2) = w := by
    ext i
    fin_cases i
    · change pack (w 0) (w 1) (w 2) 0 = w 0
      exact pack_zero _ _ _
    · change pack (w 0) (w 1) (w 2) 1 = w 1
      exact pack_one _ _ _
    · change pack (w 0) (w 1) (w 2) 2 = w 2
      exact pack_two _ _ _
  -- Expand `A w` in the three columns and compare the components.
  have hw : A w = w 0 • A (coordinateVector 0) + w 1 • A (coordinateVector 1) +
      w 2 • A (coordinateVector 2) := by
    calc A w = A (pack (w 0) (w 1) (w 2)) := by rw [hpack]
      _ = _ := by simp only [pack, map_add, map_smul]
  rw [hw, h1]
  ext i
  fin_cases i
  · change (w 0 • A (coordinateVector 0) + w 1 • pack (-(A (coordinateVector 0) 1))
        (A (coordinateVector 0) 0) (A (coordinateVector 0) 2) +
        w 2 • A (coordinateVector 2)) 0 = pack _ _ _ 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_zero, h20]
    ring
  · change (w 0 • A (coordinateVector 0) + w 1 • pack (-(A (coordinateVector 0) 1))
        (A (coordinateVector 0) 0) (A (coordinateVector 0) 2) +
        w 2 • A (coordinateVector 2)) 1 = pack _ _ _ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_one, h21]
    ring
  · change (w 0 • A (coordinateVector 0) + w 1 • pack (-(A (coordinateVector 0) 1))
        (A (coordinateVector 0) 0) (A (coordinateVector 0) 2) +
        w 2 • A (coordinateVector 2)) 2 = pack _ _ _ 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_two, h02]
    ring

/-- **Entries of a linear map that commutes with the rotations about the vertical axis.** If the
continuous linear map `A` of `ℝ³` commutes with every rotation `frame θ`, then
`(A e₁)₁ = (A e₀)₀` and the horizontal columns have no vertical component:
`(A e₀)₂ = (A e₁)₂ = 0`.

Why it matters: with the trace and the axial entry it gives the horizontal entries of the
derivative of the base velocity at the origin (`spatialDerivative_origin`).
Proof idea: read the components of `apply_eq_pack` at `e₀` and at `e₁`. -/
theorem entries_of_comm {A : ℝ^3 →L[ℝ] ℝ^3}
    (hA : ∀ (θ : ℝ) (w : ℝ^3), A (frame θ w) = frame θ (A w)) :
    A (coordinateVector 1) 1 = A (coordinateVector 0) 0 ∧
      A (coordinateVector 0) 2 = 0 ∧ A (coordinateVector 1) 2 = 0 := by
  have h0 := apply_eq_pack hA (coordinateVector 0)
  have h1 := apply_eq_pack hA (coordinateVector 1)
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun y : ℝ^3 ↦ y 1) h1
    simp only [pack_one] at h
    rw [h]
    simp [coordinateVector]
  · have h := congrArg (fun y : ℝ^3 ↦ y 2) h0
    simp only [pack_two] at h
    rw [h]
    simp [coordinateVector]
  · have h := congrArg (fun y : ℝ^3 ↦ y 2) h1
    simp only [pack_two] at h
    rw [h]
    simp [coordinateVector]

/-- **A trace-free linear map that commutes with the rotations about the axis is bounded below
by half its axial dilation.** If `A` commutes with every rotation `frame θ` and has trace zero,
then `|c| / 2 · ‖w‖ ≤ ‖A w‖` for every `w`, where `c = (A e₂)₂`: the horizontal part of `A` is
`-c/2` times the identity plus a multiple of the quarter turn.

Why it matters: it turns the axial strain `c = 4 / (1 - t)` of the base flow into the lower
bound `2 / (1 - t)` in every direction (`base_strain`).
Proof idea: in the form of `apply_eq_pack` with `a = -c / 2`,
`‖A w‖² = (c² / 4 + b²) (w₀² + w₁²) + c² w₂²`, which is at least `c² / 4 · ‖w‖²`. -/
theorem norm_apply_ge {A : ℝ^3 →L[ℝ] ℝ^3}
    (hA : ∀ (θ : ℝ) (w : ℝ^3), A (frame θ w) = frame θ (A w))
    (htr : ∑ i : Fin 3, A (coordinateVector i) i = 0) (w : ℝ^3) :
    |A (coordinateVector 2) 2| / 2 * ‖w‖ ≤ ‖A w‖ := by
  have h11 : A (coordinateVector 1) 1 = A (coordinateVector 0) 0 := (entries_of_comm hA).1
  have hac : A (coordinateVector 0) 0 = -(A (coordinateVector 2) 2) / 2 := by
    rw [Fin.sum_univ_three, h11] at htr
    linarith
  have hAw := apply_eq_pack hA w
  rw [hac] at hAw
  generalize A (coordinateVector 0) 1 = b at hAw
  generalize A (coordinateVector 2) 2 = c at hAw ⊢
  have hn : ‖A w‖ ^ 2 =
      (-c / 2 * w 0 - b * w 1) ^ 2 + (b * w 0 + -c / 2 * w 1) ^ 2 + (c * w 2) ^ 2 := by
    rw [hAw, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [pack_zero, pack_one, pack_two]
  have hwn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, div_pow, sq_abs, hn, hwn]
  nlinarith [sq_nonneg (b * w 0), sq_nonneg (b * w 1), sq_nonneg (c * w 2)]

/-- **The derivative of a rotation-equivariant map at the origin commutes with the rotations.**
If `v : ℝ³ → ℝ³` has derivative `A` at `0` and `v (frame θ x) = frame θ (v x)` for all `θ` and
all `x` in a ball around `0`, then `A (frame θ w) = frame θ (A w)` for all `θ` and `w`.

Why it matters: it passes the rotation symmetry of the base velocity to its derivative at the
origin.
Proof idea: differentiate both sides of `v (frame θ x) = frame θ (v x)` at `0` with the chain
rule. The rotations are linear and fix the origin, and a derivative is unique. -/
theorem comm_frame_of_hasFDerivAt {v : ℝ^3 → ℝ^3} {A : ℝ^3 →L[ℝ] ℝ^3} (hv : HasFDerivAt v A 0)
    {r : ℝ} (hr : 0 < r)
    (hsym : ∀ x : ℝ^3, ‖x‖ < r → ∀ θ : ℝ, v (frame θ x) = frame θ (v x)) (θ : ℝ) (w : ℝ^3) :
    A (frame θ w) = frame θ (A w) := by
  have hv' : HasFDerivAt v A (frame θ 0) := by rwa [map_zero]
  have h1 : HasFDerivAt (fun x : ℝ^3 ↦ v (frame θ x)) (A.comp (frame θ)) 0 :=
    hv'.comp 0 (frame θ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ^3 ↦ frame θ (v x)) ((frame θ).comp A) 0 :=
    (frame θ).hasFDerivAt.comp 0 hv
  have heq : (fun x : ℝ^3 ↦ v (frame θ x)) =ᶠ[𝓝 0] fun x ↦ frame θ (v x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hr] with x hx
    exact hsym x (mem_ball_zero_iff.1 hx) θ
  have h := h1.unique (h2.congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun h w

/-! ## The base velocity on the axis -/

section Axis

open SlowBorelBase

/-- **The summed base velocity on the axis.** For a strictly increasing schedule, `0 < h < 1/2`
and smooth coefficients whose positive-order axial coefficients vanish at the axis point
`(0, η)`, `η` the similarity angle of the point `(t, (0, 0, z))`, `t < 1`: the velocity at that
point is `q ^ (-A) · axial 0 (0, η)` along the axis, with `q` the similarity scale of the point
and `A = 1/2 + h`. `BaseResidual.baseVelocity_at_origin` is the case `z = 0`.

Why it matters: the derivative of the velocity along the axis needs the velocity on the axis,
not only at the origin.
Proof idea: on the axis the velocity of an axisymmetric pair of a stream factor and a swirl
potential is vertical (`AxisymmetricFields.velocity_on_axis`), and the slow sum reduces to its
leading term because the coefficients of positive order vanish there. -/
theorem baseVelocity_axis {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ) {t : ℝ}
    (ht : t < 1) (z : ℝ)
    (hz : ∀ j, 0 < j → d.axial j (0, NaturalCore.physicalEta h (t, (0, z))) = 0) :
    baseVelocity a h C d (t, z • coordinateVector 2) =
      (NaturalCore.physicalQ h (t, (0, z)) ^ (-CoordinateAlgebra.A h) *
        d.axial 0 (0, NaturalCore.physicalEta h (t, (0, z)))) • coordinateVector 2 := by
  have hx0 : (z • (coordinateVector 2 : ℝ^3)) 0 = 0 := by simp [coordinateVector]
  have hx1 : (z • (coordinateVector 2 : ℝ^3)) 1 = 0 := by simp [coordinateVector]
  have hx2 : (z • (coordinateVector 2 : ℝ^3)) 2 = z := by simp [coordinateVector]
  have hp : (AxisymmetricFields.profilePoint t (z • (coordinateVector 2 : ℝ^3))).1 < 1 := ht
  have hH := (physicalProfile_smoothAt ha hh hh1
    (bundleComponent_smooth hd C 0) (-CoordinateAlgebra.A h) hp).differentiableAt (by simp)
  have hK := (physicalProfile_smoothAt ha hh hh1
    (bundleComponent_smooth hd C 1) (1 / 2 - CoordinateAlgebra.A h) hp).differentiableAt (by simp)
  change AxisymmetricFields.velocity (streamFactor a h C d) (swirlPotential a h C d)
    (t, z • coordinateVector 2) = _
  unfold streamFactor swirlPotential
  rw [AxisymmetricFields.velocity_on_axis _ _ t _ hH hK hx0 hx1, hx2]
  have hchart : physicalChart h (t, (0, z)) =
      (NaturalCore.physicalQ h (t, (0, z)), (0, NaturalCore.physicalEta h (t, (0, z)))) := by
    change (NaturalCore.physicalQ h (t, (0, z)),
      (0 / NaturalCore.physicalQ h (t, (0, z)), NaturalCore.physicalEta h (t, (0, z)))) = _
    rw [zero_div]
  unfold physicalProfile
  rw [hchart, BaseResidual.slowSum_eq_leading_of_positive_zero a h _]
  · change (NaturalCore.physicalQ h (t, (0, z)) ^ (-CoordinateAlgebra.A h) *
      ProfileHistories.average (d.axial 0) (0, NaturalCore.physicalEta h (t, (0, z)))) • _ = _
    rw [ProfileHistories.average_at_axis]
  · intro j hj
    change ProfileHistories.average (d.axial j) (0, NaturalCore.physicalEta h (t, (0, z))) = 0
    rw [ProfileHistories.average_at_axis]
    exact hz j hj

end Axis

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The base flow on the axis.** At every time `t < 1` and every height `z`, the base velocity
of Section 5 at the axis point `(0, 0, z)` is `q ^ (-(1/2 + h)) (4 η + j) e_z`, where `q` and `η`
are the similarity scale and the similarity angle of the point: `q - z² q ^ (2h) = 1 - t` and
`η = z q ^ (-(1/2 - h))`. The axial datum is `U∗ = 4 η + j` of (B.1), and the corrections of
positive order vanish on the axis (Lemma 5.1). `AnnularSlowBase.origin` is the case `z = 0`.

Why it matters: the derivative of this formula in `z` at `z = 0` is the axial strain
`4 / (1 - t)` of the flow at the origin.
Proof idea: `baseVelocity_axis` with the leading axial coefficient `4 η + j`
(`EntranceAlignedBase.modulated_leading_axis`) and the vanishing of the coefficients of
positive order on the axis (`EntranceAlignedBase.modulated_positive_axis`). -/
theorem velocity_axis (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (z : ℝ) :
    AnnularSlowBase.velocity H v upper B (t, z • coordinateVector 2) =
      (NaturalCore.physicalQ F.data.h (t, (0, z)) ^ (-CoordinateAlgebra.A F.data.h) *
        (4 * NaturalCore.physicalEta F.data.h (t, (0, z)) + W.axis.j)) • coordinateVector 2 := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have heta : |NaturalCore.physicalEta F.data.h (t, (0, z))| < 1 :=
    SimilarityCoordinates.coordinateEta_abs_lt_one (by linarith) (by linarith)
      (p := (1 - t, z)) (sub_pos.2 ht)
  have hmem : NaturalCore.physicalEta F.data.h (t, (0, z)) ∈ Icc (-1 : ℝ) 1 :=
    ⟨(abs_lt.1 heta).1.le, (abs_lt.1 heta).2.le⟩
  have hlead : (AnnularSlowBase.coefficients H v).axial 0
      (0, NaturalCore.physicalEta F.data.h (t, (0, z))) =
      4 * NaturalCore.physicalEta F.data.h (t, (0, z)) + W.axis.j :=
    EntranceAlignedBase.modulated_leading_axis H v hmem
  rw [← hlead]
  exact baseVelocity_axis (AnnularSlowBase.scales_strictMono H v upper B) hh hh1
    (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization ht z
    (fun _ hn ↦ (EntranceAlignedBase.modulated_positive_axis H v hn heta.le).2.1)

/-- **The axial strain of the base flow at the origin.** At every time `t < 1` the function
`z ↦ u_B (t, (0, 0, z))` has derivative `4 / (1 - t) · e_z` at `z = 0`: on the plane `z = 0` the
similarity scale is `1 - t`, its derivative in `z` vanishes, and the similarity angle has
derivative `(1 - t) ^ (-(1/2 - h))`.

Why it matters: this is the number `4 / (1 - t)` of the module, the axial strain of the base
flow at the origin; it does not depend on `h` or `j`.
Proof idea: differentiate the formula of `velocity_axis` at `z = 0`. The factors combine as
`(1 - t)^(-(1/2 + h)) · 4 (1 - t)^(-(1/2 - h)) = 4 / (1 - t)`. -/
theorem hasDerivAt_velocity_axis (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun z : ℝ ↦ AnnularSlowBase.velocity H v upper B (t, z • coordinateVector 2))
      ((4 / (1 - t)) • (coordinateVector 2 : ℝ^3)) 0 := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have ha : 0 < 2 * F.data.h := by linarith
  have ha1 : 2 * F.data.h < 1 := by linarith
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- On the plane `z = 0` the similarity angle is `0` and the similarity scale is `1 - t`.
  have hη0 : SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, 0) = 0 := by
    simp [SimilarityCoordinates.coordinateEta]
  have hq0 : SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, 0) = 1 - t :=
    (SimilarityCoordinates.eq_coordinateQ ha ha1 (p := (1 - t, 0)) hτ hτ
      (by simp [SimilarityCoordinates.forwardScalar])).symm
  -- The derivatives in `z` at `z = 0`: zero for the scale, `(1 - t)^(-(1/2 - h))` for the angle.
  have hq := SimilarityCoordinates.coordinateQ_hasDerivAt_z_L (z := 0) ha ha1 hτ
  have hη := SimilarityCoordinates.coordinateEta_hasDerivAt_z_L (z := 0) ha ha1 hτ
  rw [hη0, hq0] at hq hη
  have hq' : HasDerivAt (fun x ↦ SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x))
      0 0 := by
    convert hq using 1
    ring
  -- Differentiate the product `q^(-(1/2 + h)) (4 η + j)` of `velocity_axis`.
  have hpow := hq'.rpow_const (p := -CoordinateAlgebra.A F.data.h) (Or.inl (by
    rw [hq0]
    exact hτ.ne'))
  have hlin := (hη.const_mul 4).add_const W.axis.j
  have hprod := (hpow.mul hlin).smul_const (coordinateVector 2 : ℝ^3)
  have hfun : (fun z : ℝ ↦ AnnularSlowBase.velocity H v upper B (t, z • coordinateVector 2)) =
      fun z ↦ (SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, z) ^
        (-CoordinateAlgebra.A F.data.h) *
        (4 * SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, z) + W.axis.j)) •
          (coordinateVector 2 : ℝ^3) :=
    funext fun z ↦ velocity_axis H v upper B ht z
  -- The two powers of `1 - t` multiply to `1 - t`, which gives the value `4 / (1 - t)`.
  have hA : CoordinateAlgebra.A F.data.h + (1 - 2 * F.data.h) / 2 = 1 := by
    unfold CoordinateAlgebra.A
    ring
  have hmul : (1 - t) ^ CoordinateAlgebra.A F.data.h * (1 - t) ^ ((1 - 2 * F.data.h) / 2) =
      1 - t := by
    rw [← Real.rpow_add hτ, hA, Real.rpow_one]
  have h4 : 4 / (1 - t) = 4 * (((1 - t) ^ CoordinateAlgebra.A F.data.h)⁻¹ *
      ((1 - t) ^ ((1 - 2 * F.data.h) / 2))⁻¹) := by
    rw [← mul_inv, hmul]
    ring
  rw [hfun]
  refine hprod.congr_deriv ?_
  simp only [hq0, hη0]
  congr 1
  rw [Real.rpow_neg hτ.le, h4]
  ring

/-- The base velocity is differentiable in space at every point with `t < 1`: it is smooth there
(`AxisSwirl.base_contDiffAt`). -/
theorem base_differentiableAt (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    DifferentiableAt ℝ (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) x :=
  (AxisSwirl.base_contDiffAt H v upper B ht x).differentiableAt (by simp)

/-- **The derivative of the base velocity at the origin along the axis.** For `t < 1`,
`D_x u_B (t, 0) e_z = 4 / (1 - t) · e_z`.

Why it matters: it states the axial strain as a value of the derivative in space, the form in
which the residual of a sum uses it.
Proof idea: the base velocity is differentiable in space at the origin, so its derivative along
`e_z` is the derivative of its restriction to the axis (`hasDerivAt_velocity_axis`). -/
theorem spatialDerivative_base_axis (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 2) =
      (4 / (1 - t)) • (coordinateVector 2 : ℝ^3) := by
  have hd := (base_differentiableAt H v upper B ht 0).hasFDerivAt
  have hline : HasDerivAt (fun z : ℝ ↦ z • (coordinateVector 2 : ℝ^3)) (coordinateVector 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (coordinateVector 2 : ℝ^3)
  have hd' : HasFDerivAt (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y))
      (fderiv ℝ (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) 0)
      ((0 : ℝ) • (coordinateVector 2 : ℝ^3)) := by
    rwa [zero_smul]
  have hcomp : HasDerivAt
      (fun z : ℝ ↦ AnnularSlowBase.velocity H v upper B (t, z • coordinateVector 2))
      (fderiv ℝ (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) 0
        (coordinateVector 2)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ z • (coordinateVector 2 : ℝ^3))
      (l := fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) (0 : ℝ) hd' hline
  exact hcomp.unique (hasDerivAt_velocity_axis H v upper B ht)

/-- **The derivative of the base velocity at the origin commutes with the rotations about the
axis.** For `t < 1`, every angle `θ` and every vector `w`,
`D_x u_B (t, 0) (frame θ w) = frame θ (D_x u_B (t, 0) w)`: the base velocity commutes with these
rotations (`AxisymmetricCore.annularVelocity_frame`).

Why it matters: it is the hypothesis of `apply_eq_pack`, `entries_of_comm` and `norm_apply_ge`
for the base flow.
Proof idea: `comm_frame_of_hasFDerivAt` for the space slice of the base velocity. -/
theorem spatialDerivative_base_comm (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (θ : ℝ)
    (w : ℝ^3) :
    spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (frame θ w) =
      frame θ (spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 w) :=
  comm_frame_of_hasFDerivAt (base_differentiableAt H v upper B ht 0).hasFDerivAt one_pos
    (fun x _ θ ↦ AxisymmetricCore.annularVelocity_frame H v upper B ht θ x) θ w

/-- The axial entry of the derivative of the base velocity at the origin, for `t < 1`. -/
private theorem base_axial_entry (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 2) 2 =
      4 / (1 - t) := by
  rw [spatialDerivative_base_axis H v upper B ht]
  simp [coordinateVector]

/-- **The horizontal part of the derivative of the base velocity at the origin.** For `t < 1`,
with `A = D_x u_B (t, 0)`: `(A e₀)₀ = (A e₁)₁ = -2 / (1 - t)` and `(A e₀)₂ = (A e₁)₂ = 0`. The
derivative commutes with the rotations about the axis, has trace zero, and its axial entry is
`4 / (1 - t)`. The remaining entries are `A e₂ = 4 / (1 - t) · e₂`
(`spatialDerivative_base_axis`) and the rotation `(A e₀)₁ = -(A e₁)₀`, the angular velocity of
`AxisSwirl.spatialDerivative_axis`.

Why it matters: with the axial column and the rotation these are all nine entries of the
gradient of the base velocity at the origin.
Proof idea: `entries_of_comm` gives `(A e₁)₁ = (A e₀)₀` and the two zeros. The trace is zero
because the base velocity is divergence free, so `2 (A e₀)₀ + 4 / (1 - t) = 0`. -/
theorem spatialDerivative_origin (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 0) 0 =
        -2 / (1 - t) ∧
      spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 1) 1 =
        -2 / (1 - t) ∧
      spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 0) 2 = 0 ∧
      spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 1) 2 = 0 := by
  have htr : ∑ i : Fin 3,
      spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector i) i = 0 :=
    AnnularSlowBase.divergence_zero H v upper B ht 0
  have hc := base_axial_entry H v upper B ht
  obtain ⟨h11, h02, h12⟩ := entries_of_comm (spatialDerivative_base_comm H v upper B ht)
  have h00 : spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector 0) 0 =
      -2 / (1 - t) := by
    rw [Fin.sum_univ_three, h11, hc] at htr
    have h4 : -2 / (1 - t) = -(4 / (1 - t)) / 2 := by ring
    rw [h4]
    linarith
  exact ⟨h00, h11.trans h00, h02, h12⟩

/-- **The strain of the base flow at the origin.** For `t < 1` and every vector `w`,
`2 / (1 - t) · ‖w‖ ≤ ‖D_x u_B (t, 0) w‖`: the derivative commutes with the rotations about the
axis, has trace zero, and its axial entry is `4 / (1 - t)`.

Why it matters: this lower bound is what makes a perturbation `δ` with `δ (1, 0) ≠ 0` cost a
force of size `1 / (1 - t)`.
Proof idea: `norm_apply_ge` with `c = 4 / (1 - t)`. The trace is zero because the base velocity
is divergence free (`AnnularSlowBase.divergence_zero`). -/
theorem base_strain (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (w : ℝ^3) :
    2 / (1 - t) * ‖w‖ ≤ ‖spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 w‖ := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have htr : ∑ i : Fin 3,
      spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 (coordinateVector i) i = 0 :=
    AnnularSlowBase.divergence_zero H v upper B ht 0
  have h := norm_apply_ge (spatialDerivative_base_comm H v upper B ht) htr w
  rw [base_axial_entry H v upper B ht, abs_of_pos (div_pos (by norm_num) hτ)] at h
  calc 2 / (1 - t) * ‖w‖ = 4 / (1 - t) / 2 * ‖w‖ := by ring
    _ ≤ _ := h

end Base

/-! ## Slices of a function on space-time

The operators of the equations differentiate the slices `s ↦ g (s, x)` and `y ↦ g (t, y)`. For a
function that is differentiable on space-time the first derivatives of the slices are values of
the full derivative (`LinearWaveResidual.along_time_slice`,
`ResidualStability.space_fderiv_eq_full`). The same holds for the second derivative in space at a
point where the function is twice differentiable, which gives bounds for all of them near a point
where the function is of class `C²`. -/

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ × ℝ^3 → V} {t : ℝ}
  {x : ℝ^3}

/-- The second derivative in space of a function that is twice differentiable on space-time: the
derivative along `w` of `y ↦ D_y g (t, y) e` at `x` is `D² g (t, x) (0, w) (0, e)`.

Why it matters: it writes the Laplacian in space through the second derivative on space-time,
which is continuous for a field of class `C²` (`spatialLaplacian_eq_sum`).
Proof idea: near the point the derivative of the space slice is the full derivative applied to
`(0, e)`; differentiate this along the slice `y ↦ (t, y)` with the chain rule. -/
theorem fderiv_fderiv_spaceSlice (hg : ∀ᶠ z in 𝓝 ((t, x) : ℝ × ℝ^3), DifferentiableAt ℝ g z)
    (hg2 : DifferentiableAt ℝ (fderiv ℝ g) (t, x)) (e w : ℝ^3) :
    fderiv ℝ (fun y : ℝ^3 ↦ fderiv ℝ (fun y' : ℝ^3 ↦ g (t, y')) y e) x w =
      fderiv ℝ (fderiv ℝ g) (t, x) (0, w) (0, e) := by
  have hslice : Tendsto (fun y : ℝ^3 ↦ ((t, y) : ℝ × ℝ^3)) (𝓝 x) (𝓝 (t, x)) :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt
  have heq : (fun y : ℝ^3 ↦ fderiv ℝ (fun y' : ℝ^3 ↦ g (t, y')) y e) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (t, y) (0, e) := by
    filter_upwards [hslice.eventually hg] with y hy
    exact DFunLike.congr_fun (ResidualStability.space_fderiv_eq_full hy) e
  have h2 : HasFDerivAt (fun y : ℝ^3 ↦ fderiv ℝ g (t, y))
      ((fderiv ℝ (fderiv ℝ g) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^3))) x :=
    hg2.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have h3 := h2.clm_apply (hasFDerivAt_const ((0, e) : ℝ × ℝ^3) x)
  rw [heq.fderiv_eq, h3.fderiv]
  simp

end Slices

/-! ## Bounds for the terms of the equations of a regular perturbation -/

section Bounds

variable {δ : VelocityField} {ϖ : PressureField} {t : ℝ} {x : ℝ^3}

/-- The time direction of space-time has norm one. -/
private theorem norm_time : ‖((1 : ℝ), (0 : ℝ^3))‖ = 1 := by
  rw [Prod.norm_def]
  simp

/-- A space direction of space-time has the norm of its space component. -/
private theorem norm_space (w : ℝ^3) : ‖((0 : ℝ), w)‖ = ‖w‖ := by
  rw [Prod.norm_def]
  simp

/-- The time derivative of a field that is differentiable on space-time is bounded by its
derivative.

Why it matters: one of the bounds behind `eventually_bounds`.
Proof idea: the time derivative is the full derivative applied to the unit vector `(1, 0)`. -/
theorem norm_temporalDerivative_le (hδ : DifferentiableAt ℝ δ (t, x)) :
    ‖temporalDerivative δ t x‖ ≤ ‖fderiv ℝ δ (t, x)‖ := by
  have h : temporalDerivative δ t x = fderiv ℝ δ (t, x) (1, 0) :=
    (LinearWaveResidual.along_time_slice hδ).symm
  rw [h]
  calc ‖fderiv ℝ δ (t, x) (1, 0)‖ ≤ ‖fderiv ℝ δ (t, x)‖ * ‖((1 : ℝ), (0 : ℝ^3))‖ :=
        (fderiv ℝ δ (t, x)).le_opNorm _
    _ = ‖fderiv ℝ δ (t, x)‖ := by rw [norm_time, mul_one]

/-- The derivative in space of a field that is differentiable on space-time is bounded by its
derivative.

Why it matters: one of the bounds behind `eventually_bounds`.
Proof idea: the derivative in space along `w` is the full derivative applied to `(0, w)`, a
vector of the norm of `w`. -/
theorem norm_spatialDerivative_le (hδ : DifferentiableAt ℝ δ (t, x)) :
    ‖spatialDerivative δ t x‖ ≤ ‖fderiv ℝ δ (t, x)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have h : spatialDerivative δ t x w = fderiv ℝ δ (t, x) (0, w) :=
    DFunLike.congr_fun (ResidualStability.space_fderiv_eq_full hδ) w
  rw [h]
  calc ‖fderiv ℝ δ (t, x) (0, w)‖ ≤ ‖fderiv ℝ δ (t, x)‖ * ‖((0 : ℝ), w)‖ :=
        (fderiv ℝ δ (t, x)).le_opNorm _
    _ = ‖fderiv ℝ δ (t, x)‖ * ‖w‖ := by rw [norm_space]

/-- The Laplacian of a field that is twice differentiable on space-time is the sum of its second
derivatives along the three directions of space.

Why it matters: it bounds the Laplacian of a perturbation of class `C²` near a point
(`eventually_bounds`).
Proof idea: `fderiv_fderiv_spaceSlice` in each of the three coordinate directions. -/
theorem spatialLaplacian_eq_sum
    (hδ : ∀ᶠ z in 𝓝 ((t, x) : ℝ × ℝ^3), DifferentiableAt ℝ δ z)
    (hδ2 : DifferentiableAt ℝ (fderiv ℝ δ) (t, x)) :
    spatialLaplacian δ t x = ∑ i : Fin 3,
      fderiv ℝ (fderiv ℝ δ) (t, x) (0, coordinateVector i) (0, coordinateVector i) := by
  unfold spatialLaplacian
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_fderiv_spaceSlice hδ hδ2 _ _

/-- The gradient in space of a pressure that is differentiable on space-time is bounded by three
times its derivative.

Why it matters: a pressure of class `C¹` at a point has a bounded gradient near it; this is the
restriction on the pressure in `breakdown_order_zero`.
Proof idea: each of the three components of the gradient is the full derivative applied to a
unit vector `(0, eᵢ)`. -/
theorem norm_pressureGradient_le (hϖ : DifferentiableAt ℝ ϖ (t, x)) :
    ‖pressureGradient ϖ t x‖ ≤ 3 * ‖fderiv ℝ ϖ (t, x)‖ := by
  have hterm (i : Fin 3) : ‖(fderiv ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) x (coordinateVector i)) •
      (coordinateVector i : ℝ^3)‖ ≤ ‖fderiv ℝ ϖ (t, x)‖ := by
    have hn : ‖(coordinateVector i : ℝ^3)‖ = 1 := by simp [coordinateVector]
    have hs : fderiv ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) x (coordinateVector i) =
        fderiv ℝ ϖ (t, x) (0, coordinateVector i) :=
      DFunLike.congr_fun (ResidualStability.space_fderiv_eq_full hϖ) (coordinateVector i)
    rw [norm_smul, hn, mul_one, hs]
    calc ‖fderiv ℝ ϖ (t, x) (0, coordinateVector i)‖ ≤
          ‖fderiv ℝ ϖ (t, x)‖ * ‖((0 : ℝ), (coordinateVector i : ℝ^3))‖ :=
          (fderiv ℝ ϖ (t, x)).le_opNorm _
      _ = ‖fderiv ℝ ϖ (t, x)‖ := by rw [norm_space, hn, mul_one]
  unfold pressureGradient
  calc ‖∑ i : Fin 3, (fderiv ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) x (coordinateVector i)) •
          (coordinateVector i : ℝ^3)‖ ≤
        ∑ i : Fin 3, ‖(fderiv ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) x (coordinateVector i)) •
          (coordinateVector i : ℝ^3)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖fderiv ℝ ϖ (t, x)‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 3 * ‖fderiv ℝ ϖ (t, x)‖ := by simp

/-- **A perturbation of class `C²` with a pressure of class `C¹` has bounded terms.** If the
velocity `δ` is of class `C²` and the pressure `ϖ` of class `C¹` at a point `z₀` of space-time,
there is a constant `C` such that at every point `z = (t, x)` of a neighbourhood of `z₀` the
field `δ` is still of class `C²` and `ϖ` of class `C¹`, and the norms of `∂ₜδ`, `Δδ`, `D_x δ`,
`δ` and `∇ϖ` at `z` are at most `C`.

Why it matters: it supplies the constant `C` of `AxisStrain.perturbation_le` for a perturbation
of class `C²` with a pressure of class `C¹`.
Proof idea: the first and second derivatives of `δ` and the first derivative of `ϖ` are
continuous at `z₀`, so near `z₀` their norms are below their values at `z₀` plus one. The terms
of the equations are bounded by these norms. -/
theorem eventually_bounds {z₀ : ℝ × ℝ^3} (hδ : ContDiffAt ℝ 2 δ z₀) (hϖ : ContDiffAt ℝ 1 ϖ z₀) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 δ z ∧ ContDiffAt ℝ 1 ϖ z ∧
      ‖temporalDerivative δ z.1 z.2‖ ≤ C ∧ ‖spatialLaplacian δ z.1 z.2‖ ≤ C ∧
      ‖spatialDerivative δ z.1 z.2‖ ≤ C ∧ ‖δ z‖ ≤ C ∧ ‖pressureGradient ϖ z.1 z.2‖ ≤ C := by
  -- The derivatives of `δ` of order one and two and the derivative of `ϖ` are continuous at `z₀`.
  have hD : ContinuousAt (fderiv ℝ δ) z₀ :=
    (hδ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ δ)) z₀ :=
    ((hδ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hP : ContinuousAt (fderiv ℝ ϖ) z₀ :=
    (hϖ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hL (i : Fin 3) : ContinuousAt (fun z : ℝ × ℝ^3 ↦
      fderiv ℝ (fderiv ℝ δ) z (0, coordinateVector i) (0, coordinateVector i)) z₀ :=
    (hD2.clm_apply continuousAt_const).clm_apply continuousAt_const
  -- Near `z₀` each of their norms is below its value at `z₀` plus one.
  have e1 := Filter.Tendsto.eventually_lt_const (lt_add_one ‖fderiv ℝ δ z₀‖) hD.norm
  have e2 : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin 3,
      ‖fderiv ℝ (fderiv ℝ δ) z (0, coordinateVector i) (0, coordinateVector i)‖ <
        ‖fderiv ℝ (fderiv ℝ δ) z₀ (0, coordinateVector i) (0, coordinateVector i)‖ + 1 :=
    Filter.eventually_all.2 fun i ↦
      Filter.Tendsto.eventually_lt_const (lt_add_one _) (hL i).norm
  have e3 := Filter.Tendsto.eventually_lt_const (lt_add_one ‖fderiv ℝ ϖ z₀‖) hP.norm
  have e4 := Filter.Tendsto.eventually_lt_const (lt_add_one ‖δ z₀‖) hδ.continuousAt.norm
  refine ⟨‖fderiv ℝ δ z₀‖ + 1 + ∑ i : Fin 3,
      (‖fderiv ℝ (fderiv ℝ δ) z₀ (0, coordinateVector i) (0, coordinateVector i)‖ + 1) +
    3 * (‖fderiv ℝ ϖ z₀‖ + 1) + (‖δ z₀‖ + 1), ?_⟩
  filter_upwards [hδ.eventually (by simp), hϖ.eventually (by simp), e1, e2, e3, e4]
    with z hz hzϖ h1 h2 h3 h4
  have hd : DifferentiableAt ℝ δ z := hz.differentiableAt (by norm_num)
  have hdn : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ δ z' :=
    (hz.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ δ) z :=
    (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdϖ : DifferentiableAt ℝ ϖ z := hzϖ.differentiableAt (by norm_num)
  have n1 := norm_nonneg (fderiv ℝ δ z₀)
  have n3 := norm_nonneg (fderiv ℝ ϖ z₀)
  have n4 := norm_nonneg (δ z₀)
  have n2 : 0 ≤ ∑ i : Fin 3,
      (‖fderiv ℝ (fderiv ℝ δ) z₀ (0, coordinateVector i) (0, coordinateVector i)‖ + 1) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  -- The terms of the equations at `z` are bounded by the derivatives at `z`.
  have b1 : ‖temporalDerivative δ z.1 z.2‖ ≤ ‖fderiv ℝ δ z‖ :=
    norm_temporalDerivative_le (t := z.1) (x := z.2) hd
  have b2 : ‖spatialLaplacian δ z.1 z.2‖ ≤ ∑ i : Fin 3,
      (‖fderiv ℝ (fderiv ℝ δ) z₀ (0, coordinateVector i) (0, coordinateVector i)‖ + 1) := by
    have hs : spatialLaplacian δ z.1 z.2 = ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ δ) z (0, coordinateVector i) (0, coordinateVector i) :=
      spatialLaplacian_eq_sum (t := z.1) (x := z.2) hdn hd2
    rw [hs]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (h2 i).le)
  have b3 : ‖spatialDerivative δ z.1 z.2‖ ≤ ‖fderiv ℝ δ z‖ :=
    norm_spatialDerivative_le (t := z.1) (x := z.2) hd
  have b5 : ‖pressureGradient ϖ z.1 z.2‖ ≤ 3 * ‖fderiv ℝ ϖ z‖ :=
    norm_pressureGradient_le (t := z.1) (x := z.2) hdϖ
  exact ⟨hz, hzϖ, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Bounds

end NavierStokes.OriginStrain

namespace NavierStokesR3

open ProblemStatement ViscosityScaling
open NavierStokes
open NavierStokes.CylindricalResidual (frame)

/-- The strain of a velocity field at the origin, for times close to `1`: the value at the
origin, differentiability in space there, the derivative along the vertical axis and a lower
bound for the derivative in every direction. The flows of `NavierStokesR3.breakdown_coreIsBase` have
it (`CoreIsBase.axisStrain`). -/
structure AxisStrain (u : VelocityField) : Prop where
  /-- There are `0 < h ≤ 1/1000`, `j > 0` and `T < 1` such that for `T < t < 1`:
  `u (t, 0) = j (1 - t)^(-(1/2 + h)) e_z`; `u (t, ·)` is differentiable at `0`;
  `D_x u (t, 0) e_z = 4 / (1 - t) · e_z`; and `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every
  vector `w`. -/
  strain : ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
    u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) • NavierStokes.ProblemStatement.coordinateVector 2 ∧
    DifferentiableAt ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 ∧
    NavierStokes.ProblemStatement.spatialDerivative u t 0
        (NavierStokes.ProblemStatement.coordinateVector 2) =
      (4 / (1 - t)) • NavierStokes.ProblemStatement.coordinateVector 2 ∧
    ∀ w : ℝ^3, 2 / (1 - t) * ‖w‖ ≤ ‖NavierStokes.ProblemStatement.spatialDerivative u t 0 w‖

/-- **`AxisStrain` depends on the field near the origin only.** If `u'` has `AxisStrain` and
`u (t, x) = u' (t, x)` for `T < t < 1` and `‖x‖ < c √(1 - t)`, with `c > 0` and `T < 1`, then `u`
has `AxisStrain` (the proof keeps the exponent and the amplitude): two functions that agree on a
ball around the origin have the same derivative there.

Why it matters: it passes `AxisStrain` from the rescaled base velocity to every flow with
`CoreIsBase`. -/
theorem AxisStrain.of_eq_on_core {u u' : VelocityField} (s : AxisStrain u') {c T : ℝ}
    (hc : 0 < c) (hT : T < 1)
    (hcore : ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < c * Real.sqrt (1 - t) →
      u (t, x) = u' (t, x)) : AxisStrain u := by
  obtain ⟨h, j, hh, hh', hj, T', hT', hst⟩ := s.strain
  refine ⟨⟨h, j, hh, hh', hj, max T T', max_lt hT hT', fun t hTt ht ↦ ?_⟩⟩
  obtain ⟨ho, hd, haxis, hlow⟩ := hst t ((le_max_right T T').trans_lt hTt) ht
  have hTt' : T < t := (le_max_left T T').trans_lt hTt
  have hr : 0 < c * Real.sqrt (1 - t) := mul_pos hc (Real.sqrt_pos.2 (sub_pos.2 ht))
  have heq : (fun y : ℝ^3 ↦ u (t, y)) =ᶠ[𝓝 0] fun y ↦ u' (t, y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hr] with y hy
    exact hcore t hTt' ht y (mem_ball_zero_iff.1 hy)
  have hsd : NavierStokes.ProblemStatement.spatialDerivative u t 0 =
      NavierStokes.ProblemStatement.spatialDerivative u' t 0 := heq.fderiv_eq
  refine ⟨?_, hd.congr_of_eventuallyEq heq, ?_, fun w ↦ ?_⟩
  · rw [hcore t hTt' ht 0 (by rwa [norm_zero]), ho]
  · rw [hsd]
    exact haxis
  · rw [hsd]
    exact hlow w

/-- **The base flow has `AxisStrain`.** For every cone certificate and modulation, the base
velocity of Section 5 has `AxisStrain`. The proof takes the exponent `h` of the profile, its axis
amplitude `j` and `T = 0`: the four statements hold at every time `0 < t < 1`.

Why it matters: it is the instance of the predicate `AxisStrain`, and the source of the strain
of every flow with `CoreIsBase`.
Proof idea: the four clauses are `AnnularSlowBase.origin`, `OriginStrain.base_differentiableAt`,
`OriginStrain.spatialDerivative_base_axis` and `OriginStrain.base_strain`. -/
theorem AxisStrain.of_base {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ) :
    AxisStrain (AnnularSlowBase.velocity H v upper B) := by
  refine ⟨⟨F.data.h, W.axis.j, F.data.h_pos, W.axis.small.h_le, W.axis.small.j_pos, 0,
    zero_lt_one, fun t _ ht ↦ ⟨?_, OriginStrain.base_differentiableAt H v upper B ht 0,
      OriginStrain.spatialDerivative_base_axis H v upper B ht,
      fun w ↦ OriginStrain.base_strain H v upper B ht w⟩⟩⟩
  rw [AnnularSlowBase.origin H v upper B ht, mul_comm]
  rfl

/-- The spatial rescaling (10.22) keeps `AxisStrain`, for every viscosity `ν > 0`: the velocity
at the origin is multiplied by `√ν` and its derivative in space at the origin is unchanged.

Why it matters: the numbers `4 / (1 - t)` and `2 / (1 - t)` are the same at every viscosity;
only the amplitude `j` changes.
Proof idea: the chain rule for `y ↦ √ν · u (t, y / √ν)` at `0`: the factors `√ν` and `1 / √ν`
cancel. -/
theorem AxisStrain.at_viscosity {u : VelocityField} (s : AxisStrain u) {ν : ℝ} (hν : 0 < ν) :
    AxisStrain (scaledVelocity ν u) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  obtain ⟨h, j, hh, hh', hj, T, hT, hst⟩ := s.strain
  refine ⟨⟨h, Real.sqrt ν * j, hh, hh', mul_pos hs hj, T, hT, fun t hTt ht ↦ ?_⟩⟩
  obtain ⟨ho, hd, haxis, hlow⟩ := hst t hTt ht
  have hA : HasFDerivAt (fun y : ℝ^3 ↦ u (t, y))
      (NavierStokes.ProblemStatement.spatialDerivative u t 0) ((Real.sqrt ν)⁻¹ • (0 : ℝ^3)) := by
    rw [smul_zero]
    exact hd.hasFDerivAt
  have hL : HasFDerivAt (fun y : ℝ^3 ↦ (Real.sqrt ν)⁻¹ • y)
      ((Real.sqrt ν)⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3)) 0 :=
    ((Real.sqrt ν)⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : ℝ^3 ↦ scaledVelocity ν u (t, y))
      (Real.sqrt ν • (NavierStokes.ProblemStatement.spatialDerivative u t 0).comp
        ((Real.sqrt ν)⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3))) 0 :=
    (hA.comp 0 hL).const_smul (Real.sqrt ν)
  have hcomp : HasFDerivAt (fun y : ℝ^3 ↦ scaledVelocity ν u (t, y))
      (NavierStokes.ProblemStatement.spatialDerivative u t 0) 0 := by
    refine h1.congr_fderiv ?_
    ext w
    simp [smul_smul, mul_inv_cancel₀ hs.ne']
  have hsd : NavierStokes.ProblemStatement.spatialDerivative (scaledVelocity ν u) t 0 =
      NavierStokes.ProblemStatement.spatialDerivative u t 0 := hcomp.fderiv
  refine ⟨?_, hcomp.differentiableAt, ?_, fun w ↦ ?_⟩
  · simp only [scaledVelocity, ViscosityScaling.rescale, smul_zero, ho, smul_smul, mul_assoc]
  · rw [hsd]
    exact haxis
  · rw [hsd]
    exact hlow w

/-! ## The core of the constructed flow -/

/-- The base velocity of Section 5 for the profile, the box and the budget of the selected
construction of Theorem 1.1, at viscosity one: `ResidualLine.selectedBaseVelocity` at the budget
`SelectedCandidateConstruction.selectedBudget`. -/
def selectedBase : VelocityField :=
  ResidualLine.selectedBaseVelocity SelectedCandidateConstruction.selectedBudget

/-- The velocity `u` at viscosity `ν` is the rescaled base velocity of the selected construction
on a ball around the origin that shrinks like `√(1 - t)`. The flows of
`NavierStokesR3.breakdown_coreIsBase` have this property. For `ν > 0` the field `origin` of
`RefinedProperties` is a consequence of it (`CoreIsBase.axisStrain`), and every statement about
the derivatives of the rescaled base velocity at the points `(t, 0)` passes to `u`
(`CoreIsBase.eventuallyEq`). -/
structure CoreIsBase (ν : ℝ) (u : VelocityField) : Prop where
  /-- There are `c > 0` and `T < 1` such that `u (t, x) = √ν · u_B (t, x / √ν)` for `T < t < 1`
  and `‖x‖ < c √(1 - t)`, with `u_B = selectedBase`. -/
  core : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
    ‖x‖ < c * Real.sqrt (1 - t) → u (t, x) = scaledVelocity ν selectedBase (t, x)

/-- A field that equals the base velocity of the selected construction on a ball
`‖x‖ < c √(1 - t)`, `T < t < 1`, becomes a field with `CoreIsBase ν` under the rescaling (10.22)
to the viscosity `ν > 0`; the radius of the ball is multiplied by `√ν`. -/
theorem CoreIsBase.of_eq_selectedBase {u : VelocityField} {c T : ℝ} (hc : 0 < c) (hT : T < 1)
    (hcore : ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < c * Real.sqrt (1 - t) →
      u (t, x) = selectedBase (t, x)) {ν : ℝ} (hν : 0 < ν) :
    CoreIsBase ν (scaledVelocity ν u) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  refine ⟨⟨c * Real.sqrt ν, mul_pos hc hs, T, hT, fun t hTt ht x hx ↦ ?_⟩⟩
  have hx' : ‖(Real.sqrt ν)⁻¹ • x‖ < c * Real.sqrt (1 - t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
    calc
      ‖x‖ < c * Real.sqrt ν * Real.sqrt (1 - t) := hx
      _ = Real.sqrt ν * (c * Real.sqrt (1 - t)) := by ring
  simp only [scaledVelocity, ViscosityScaling.rescale]
  rw [hcore t hTt ht _ hx']

/-- **The strain at the singular point.** A field with `CoreIsBase ν`, `ν > 0`, has
`AxisStrain`: for `t` close to `1` its derivative in space at the origin maps `e_z` to
`4 / (1 - t) · e_z` and satisfies `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every `w`.

Why it matters: it turns the equality with the base flow on the core into the strain at the
origin, for every flow with `CoreIsBase` and so for the flow of the construction.
Proof idea: `AxisStrain.of_base` for the selected base velocity, then `AxisStrain.at_viscosity`
and `AxisStrain.of_eq_on_core`. -/
theorem CoreIsBase.axisStrain {ν : ℝ} (hν : 0 < ν) {u : VelocityField} (h : CoreIsBase ν u) :
    AxisStrain u := by
  obtain ⟨c, hc, T, hT, hcore⟩ := h.core
  have hb : AxisStrain selectedBase := AxisStrain.of_base _ _ _ _
  exact (hb.at_viscosity hν).of_eq_on_core hc hT hcore

/-- **The flow is the rescaled base flow near the points `(t, 0)`.** A field with `CoreIsBase ν`
equals `scaledVelocity ν selectedBase` on a neighbourhood in space-time of every point `(t, 0)`
with `T < t < 1`. So all derivatives of the two fields in space and time agree at these points.

Why it matters: every statement about derivatives of the rescaled base velocity at the points
`(t, 0)` passes to the flow; `NavierStokesR3.CoreIsBase.originCurl` uses it for the curl.
Proof idea: the set `T < t < 1`, `‖x‖ < c √(1 - t)` is open in space-time and contains the
points `(t, 0)`. -/
theorem CoreIsBase.eventuallyEq {ν : ℝ} {u : VelocityField} (h : CoreIsBase ν u) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      u =ᶠ[𝓝 ((t, 0) : ℝ × ℝ^3)] scaledVelocity ν selectedBase := by
  obtain ⟨c, hc, T, hT, hcore⟩ := h.core
  refine ⟨T, hT, fun t hTt ht ↦ ?_⟩
  have hopen : IsOpen {z : ℝ × ℝ^3 | T < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < c * Real.sqrt (1 - z.1)} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm
          (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)))))
  have hmem : ((t, 0) : ℝ × ℝ^3) ∈
      {z : ℝ × ℝ^3 | T < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < c * Real.sqrt (1 - z.1)} :=
    ⟨hTt, ht, by simpa using mul_pos hc (Real.sqrt_pos.2 (sub_pos.2 ht))⟩
  exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz ↦ hcore z.1 hz.1 hz.2.1 z.2 hz.2.2

/-- **Theorem 1.1 with the core of the flow.** For every viscosity `ν > 0` there are a velocity,
a pressure, a force and a compact set with the properties of Theorem 1.1, no global smooth
solution of bounded energy for this force and zero datum, `RefinedProperties` and
`CoreIsBase ν`: for `t` close to `1` the velocity is the rescaled base velocity of the selected
construction on a ball `‖x‖ < c √(1 - t)`. `NavierStokesR3.breakdown_refined` is the projection
of this statement.

Why it matters: the fields of `breakdown_refined` are hidden behind an existential quantifier.
This statement keeps the equality with the base velocity on the core, from which later modules
compute the derivatives of the flow at the origin. It is an existence statement whose witness
is the flow of the construction.
Proof idea: the compact fields of `selected_candidate_one_core` at viscosity one, rescaled to
the viscosity `ν` by (10.22); `CoreIsBase.of_eq_selectedBase` rescales the core. -/
theorem breakdown_coreIsBase (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧ CoreIsBase ν u := by
  obtain ⟨u, p, f, K, hc, hr, c, hc0, T, hT, hcore⟩ := selected_candidate_one_core
  exact ⟨_, _, _, _, candidate_at_viscosity hc hν,
    fun ⟨v⟩ ↦ hc.no_global_solution_one ⟨normalizedGlobalSolution hν v⟩,
    hr.at_viscosity hc.force_smooth hν, CoreIsBase.of_eq_selectedBase hc0 hT hcore hν⟩

/-- **Theorem 1.1 with the strain at the singular point.** For every viscosity `ν > 0` there are
a velocity, a pressure, a force and a compact set with the properties of Theorem 1.1, no global
smooth solution of bounded energy for this force and zero datum, `RefinedProperties` and
`AxisStrain`: for `t` close to `1` the derivative of the velocity in space at the origin maps
`e_z` to `4 / (1 - t) · e_z` and satisfies `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every
`w`. This is an existence statement whose witness is the flow of the construction; it is not a
statement about every flow with the properties of Theorem 1.1.

Why it matters: the strain at the origin is what a perturbation that does not vanish at the
singular point has to pay for; `breakdown_order_zero` rests on the same strain, through
`CoreIsBase.axisStrain`.
Proof idea: the flow of `breakdown_coreIsBase` has `CoreIsBase ν`, hence `AxisStrain` by
`CoreIsBase.axisStrain`. -/
@[answers perturbation : construction]
theorem breakdown_axisStrain (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧ AxisStrain u := by
  obtain ⟨u, p, f, K, hc, hn, hr, hb⟩ := breakdown_coreIsBase ν hν
  exact ⟨u, p, f, K, hc, hn, hr, hb.axisStrain hν⟩

/-! ## A perturbation that does not vanish at the singular point -/

section Rigidity

open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialLaplacian pressureGradient)
open ResidualLine (RegularAt)

variable {ν : ℝ} {u δ f : VelocityField} {p ϖ : PressureField} {K : Set ℝ^3}

/-- The triangle inequality for a signed sum of seven terms. -/
private theorem norm_seven_le {V : Type*} [SeminormedAddCommGroup V] (A B C D E F G : V) :
    ‖A - B - C + D - E - F - G‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ + ‖F‖ + ‖G‖ := by
  have h1 := norm_sub_le (A - B - C + D - E - F) G
  have h2 := norm_sub_le (A - B - C + D - E) F
  have h3 := norm_sub_le (A - B - C + D) E
  have h4 := norm_add_le (A - B - C) D
  have h5 := norm_sub_le (A - B) C
  have h6 := norm_sub_le A B
  linarith

/-- **The derivative of a flow applied to a perturbation, from the two residuals.** At a point
`(t, x)` where the velocities `u`, `δ` are `ResidualLine.RegularAt` and the space slices of the
pressures `p`, `ϖ` are differentiable, the norm of `D_x u (t, x) δ (t, x)` is at most the sum of
the norms of the residual of `(u + δ, p + ϖ)`, the residual of `(u, p)` and the other terms of
the residual of a sum: `∂ₜδ`, `ν Δδ`, `(u · ∇) δ`, `∇ϖ` and `(δ · ∇) δ`. For every viscosity,
all fields and every point.

Why it matters: it isolates the one term of the residual of a sum in which the derivative of
`u` acts on `δ`; at the origin this term is large when `u` has `AxisStrain`.
Proof idea: solve the identity `ResidualLine.residual_add` for `D_x u (t, x) δ (t, x)` and apply
the triangle inequality. -/
theorem norm_spatialDerivative_apply_le {t : ℝ} {x : ℝ^3} (hu : RegularAt u t x)
    (hδ : RegularAt δ t x) (hp : DifferentiableAt ℝ (fun y : ℝ^3 ↦ p (t, y)) x)
    (hϖ : DifferentiableAt ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) x) :
    ‖spatialDerivative u t x (δ (t, x))‖ ≤
      ‖navierStokesResidual ν (u + δ) (p + ϖ) t x‖ + ‖navierStokesResidual ν u p t x‖ +
        ‖temporalDerivative δ t x‖ + |ν| * ‖spatialLaplacian δ t x‖ +
        ‖spatialDerivative δ t x‖ * ‖u (t, x)‖ + ‖pressureGradient ϖ t x‖ +
        ‖spatialDerivative δ t x‖ * ‖δ (t, x)‖ := by
  have h := ResidualLine.residual_add ν hu hδ hp hϖ
  have hsolve : spatialDerivative u t x (δ (t, x)) =
      navierStokesResidual ν (u + δ) (p + ϖ) t x - navierStokesResidual ν u p t x -
        temporalDerivative δ t x + ν • spatialLaplacian δ t x -
        spatialDerivative δ t x (u (t, x)) - pressureGradient ϖ t x - advection δ t x := by
    rw [h]
    unfold ResidualLine.linearized
    abel
  have ha : ‖advection δ t x‖ ≤ ‖spatialDerivative δ t x‖ * ‖δ (t, x)‖ :=
    (spatialDerivative δ t x).le_opNorm _
  have hb : ‖spatialDerivative δ t x (u (t, x))‖ ≤ ‖spatialDerivative δ t x‖ * ‖u (t, x)‖ :=
    (spatialDerivative δ t x).le_opNorm _
  have hν : ‖ν • spatialLaplacian δ t x‖ = |ν| * ‖spatialLaplacian δ t x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h7 := norm_seven_le (navierStokesResidual ν (u + δ) (p + ϖ) t x)
    (navierStokesResidual ν u p t x) (temporalDerivative δ t x) (ν • spatialLaplacian δ t x)
    (spatialDerivative δ t x (u (t, x))) (pressureGradient ϖ t x) (advection δ t x)
  rw [hsolve]
  linarith

/-- **A perturbation at the origin is controlled by the two forces.** Let `u` have `AxisStrain`,
with exponent `h` and amplitude `j`. Let `δ` be a velocity and `ϖ` a pressure such that, for `t`
close to `1`, the fields are regular enough at `(t, 0)` for the residual of a sum and the norms of
`∂ₜδ`, `Δδ`, `D_x δ`, `δ` and `∇ϖ` at `(t, 0)` are at most `C`. Then for `t` close to `1`
`2 / (1 - t) · ‖δ (t, 0)‖ ≤ ‖R (u + δ, p + ϖ)‖ + ‖R (u, p)‖ + C (2 + |ν| + C)
+ C j (1 - t)^(-(1/2 + h))`, with the residuals `R` at viscosity `ν` taken at `(t, 0)`.

Why it matters: it is the quantitative form of the rigidity at order zero: the size of `δ` at
the origin is at most `(1 - t) / 2` times the two forces, up to terms of lower order.
Proof idea: `norm_spatialDerivative_apply_le` at the origin, with the lower bound `2 / (1 - t)`
of `AxisStrain` on the left and `‖u (t, 0)‖ = j (1 - t)^(-(1/2 + h))` on the right. -/
theorem AxisStrain.perturbation_le (s : AxisStrain u) {C : ℝ}
    (hreg : ∀ᶠ t in 𝓝[<] (1 : ℝ), RegularAt u t 0 ∧ RegularAt δ t 0 ∧
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ p (t, y)) 0 ∧
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) 0)
    (hbd : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖temporalDerivative δ t 0‖ ≤ C ∧
      ‖spatialLaplacian δ t 0‖ ≤ C ∧ ‖spatialDerivative δ t 0‖ ≤ C ∧ ‖δ (t, 0)‖ ≤ C ∧
      ‖pressureGradient ϖ t 0‖ ≤ C) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ),
      2 / (1 - t) * ‖δ (t, 0)‖ ≤ ‖navierStokesResidual ν (u + δ) (p + ϖ) t 0‖ +
        ‖navierStokesResidual ν u p t 0‖ + C * (2 + |ν| + C) +
        C * (j * (1 - t) ^ (-(1 / 2 + h))) := by
  obtain ⟨h, j, hh, hh', hj, T, hT, hst⟩ := s.strain
  refine ⟨h, j, hh, hh', hj, ?_⟩
  filter_upwards [hreg, hbd, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
    with t hr hb ht hTt
  obtain ⟨hu, hδ, hp, hϖ⟩ := hr
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have ht : t < 1 := mem_Iio.1 ht
  obtain ⟨ho, -, -, hlow⟩ := hst t (mem_Ioi.1 hTt) ht
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hpos : 0 < j * (1 - t) ^ (-(1 / 2 + h)) := mul_pos hj (Real.rpow_pos_of_pos hτ _)
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector 2‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  have hnu : ‖u (t, 0)‖ = j * (1 - t) ^ (-(1 / 2 + h)) := by
    rw [ho, norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hC : 0 ≤ C := (norm_nonneg _).trans b4
  have key := norm_spatialDerivative_apply_le (ν := ν) hu hδ hp hϖ
  have e1 : |ν| * ‖spatialLaplacian δ t 0‖ ≤ |ν| * C :=
    mul_le_mul_of_nonneg_left b2 (abs_nonneg ν)
  have e2 : ‖spatialDerivative δ t 0‖ * ‖u (t, 0)‖ ≤ C * (j * (1 - t) ^ (-(1 / 2 + h))) := by
    rw [hnu]
    exact mul_le_mul_of_nonneg_right b3 hpos.le
  have e3 : ‖spatialDerivative δ t 0‖ * ‖δ (t, 0)‖ ≤ C * C :=
    mul_le_mul b3 b4 (norm_nonneg _) hC
  have hexp : C * (2 + |ν| + C) = C + |ν| * C + C + C * C := by ring
  have hl := hlow (δ (t, 0))
  linarith

/-- The time `1 - t` tends to zero as `t ↑ 1`. -/
private theorem tendsto_one_sub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) :=
  (PDE.Solution.Singularity.FiniteTime.Riccati.tendsto_const_sub_nhdsLT_nhdsGT 1).mono_right
    nhdsWithin_le_nhds

/-- A positive power of `1 - t` tends to zero as `t ↑ 1`. -/
private theorem tendsto_one_sub_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ a) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ (1 - t) ^ a) (𝓝[<] 1) (𝓝 ((0 : ℝ) ^ a)) :=
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp tendsto_one_sub
  rwa [Real.zero_rpow ha.ne'] at h

/-- The points `(t, 0)` tend to the singular point as `t ↑ 1`. -/
private theorem tendsto_origin :
    Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ^3)) (𝓝[<] 1) (𝓝 ((1 : ℝ), (0 : ℝ^3))) :=
  ((continuous_id.prodMk continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds

/-- **A perturbation that stays away from zero at the origin forces an unbounded force.** In
the setting of `AxisStrain.perturbation_le`, if for `t` close to `1` the residual of `(u, p)` at
`(t, 0)` is at most `F` and `‖δ (t, 0)‖ ≥ m > 0`, then the residual of `(u + δ, p + ϖ)` at
`(t, 0)` tends to infinity in norm as `t ↑ 1`: the term `D_x u (t, 0) δ (t, 0)` grows like
`2 m / (1 - t)` and nothing else in the residual of the sum is of that size.

Why it matters: this is the argument of `breakdown_order_zero` for every field with
`AxisStrain`, with the bounds as hypotheses.
Proof idea: in `AxisStrain.perturbation_le` the left side is at least `2 m / (1 - t)`. For `t`
close to `1` the term `C j (1 - t)^(-(1/2 + h))` is at most `m / (1 - t)`, because `h < 1/2`,
and the bounded terms and any given bound `G` are below the other `m / (1 - t)`. -/
theorem AxisStrain.tendsto_residual_atTop (s : AxisStrain u) {C F m : ℝ} (hm : 0 < m)
    (hreg : ∀ᶠ t in 𝓝[<] (1 : ℝ), RegularAt u t 0 ∧ RegularAt δ t 0 ∧
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ p (t, y)) 0 ∧
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) 0)
    (hbd : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖temporalDerivative δ t 0‖ ≤ C ∧
      ‖spatialLaplacian δ t 0‖ ≤ C ∧ ‖spatialDerivative δ t 0‖ ≤ C ∧ ‖δ (t, 0)‖ ≤ C ∧
      ‖pressureGradient ϖ t 0‖ ≤ C)
    (hF : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖navierStokesResidual ν u p t 0‖ ≤ F)
    (hδm : ∀ᶠ t in 𝓝[<] (1 : ℝ), m ≤ ‖δ (t, 0)‖) :
    Tendsto (fun t : ℝ ↦ ‖navierStokesResidual ν (u + δ) (p + ϖ) t 0‖) (𝓝[<] 1) atTop := by
  obtain ⟨h, j, hh, hh', hj, hle⟩ := s.perturbation_le (ν := ν) (p := p) (ϖ := ϖ) hreg hbd
  have hexpo : 0 < 1 / 2 - h := by linarith
  have hA : 0 ≤ |C| * j := mul_nonneg (abs_nonneg C) hj.le
  have hε : 0 < m / (|C| * j + 1) := div_pos hm (by linarith)
  -- Fix a bound `G` and take `t` so close to `1` that `(1 - t)^(1/2 - h)` and `1 - t` are small.
  refine tendsto_atTop.2 fun G ↦ ?_
  have hK : 0 < |G| + |F + C * (2 + |ν| + C)| + 1 := by positivity
  filter_upwards [hle, hF, hδm, self_mem_nhdsWithin,
    (tendsto_one_sub_rpow hexpo).eventually_le_const hε,
    tendsto_one_sub.eventually_le_const (div_pos hm hK)] with t hle hF hδm ht hP hτle
  have hτ : 0 < 1 - t := sub_pos.2 (mem_Iio.1 ht)
  have hx : 0 < (1 - t)⁻¹ := inv_pos.2 hτ
  have hP0 : 0 ≤ (1 - t) ^ (1 / 2 - h) := (Real.rpow_pos_of_pos hτ _).le
  have hsplit : (1 - t) ^ (-(1 / 2 + h)) = (1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτ]
    congr 1
    ring
  -- The left side of `perturbation_le` is at least `2 m / (1 - t)`.
  have f1 : 2 * m * (1 - t)⁻¹ ≤ 2 / (1 - t) * ‖δ (t, 0)‖ := by
    rw [div_eq_mul_inv]
    calc 2 * m * (1 - t)⁻¹ = 2 * (1 - t)⁻¹ * m := by ring
      _ ≤ 2 * (1 - t)⁻¹ * ‖δ (t, 0)‖ :=
        mul_le_mul_of_nonneg_left hδm (mul_nonneg (by norm_num) hx.le)
  have hεm : |C| * j * (m / (|C| * j + 1)) ≤ m := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [hm, hA]
  -- The term with the velocity at the origin is at most `m / (1 - t)`.
  have f2 : C * (j * (1 - t) ^ (-(1 / 2 + h))) ≤ m * (1 - t)⁻¹ := by
    rw [hsplit]
    have h1 : C * (j * ((1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹)) ≤
        |C| * (j * ((1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C)
        (mul_nonneg hj.le (mul_nonneg hP0 hx.le))
    have h2 : |C| * j * (1 - t) ^ (1 / 2 - h) ≤ |C| * j * (m / (|C| * j + 1)) :=
      mul_le_mul_of_nonneg_left hP hA
    have h3 : |C| * j * (1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹ ≤ m * (1 - t)⁻¹ :=
      mul_le_mul_of_nonneg_right (h2.trans hεm) hx.le
    calc C * (j * ((1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹)) ≤
          |C| * (j * ((1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹)) := h1
      _ = |C| * j * (1 - t) ^ (1 / 2 - h) * (1 - t)⁻¹ := by ring
      _ ≤ m * (1 - t)⁻¹ := h3
  -- The bounded terms and the bound `G` together are at most `m / (1 - t)`.
  have f3 : |G| + |F + C * (2 + |ν| + C)| + 1 ≤ m * (1 - t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hτ]
    calc (|G| + |F + C * (2 + |ν| + C)| + 1) * (1 - t) =
          (1 - t) * (|G| + |F + C * (2 + |ν| + C)| + 1) := by ring
      _ ≤ m := (le_div_iff₀ hK).1 hτle
  have hG := le_abs_self G
  have hKabs := le_abs_self (F + C * (2 + |ν| + C))
  linarith

/-- For a flow with the properties of Theorem 1.1 and a perturbation of class `C²` with a
pressure of class `C¹` at the singular point: the hypotheses of `AxisStrain.perturbation_le` and
a bound for the residual of the flow at the points `(t, 0)`, for `t` close to `1`. The flow is
regular and its residual bounded there by `ResidualLine.candidate_regular` and
`ResidualLine.candidate_boundedNear`. -/
private theorem ProblemStatement.CandidateProperties.eventually_setup
    (hc : CandidateProperties ν u p f K)
    (hδ : ContDiffAt ℝ 2 δ ((1 : ℝ), (0 : ℝ^3))) (hϖ : ContDiffAt ℝ 1 ϖ ((1 : ℝ), (0 : ℝ^3))) :
    ∃ C F : ℝ,
      (∀ᶠ t in 𝓝[<] (1 : ℝ), RegularAt u t 0 ∧ RegularAt δ t 0 ∧
        DifferentiableAt ℝ (fun y : ℝ^3 ↦ p (t, y)) 0 ∧
        DifferentiableAt ℝ (fun y : ℝ^3 ↦ ϖ (t, y)) 0) ∧
      (∀ᶠ t in 𝓝[<] (1 : ℝ), ‖temporalDerivative δ t 0‖ ≤ C ∧
        ‖spatialLaplacian δ t 0‖ ≤ C ∧ ‖spatialDerivative δ t 0‖ ≤ C ∧ ‖δ (t, 0)‖ ≤ C ∧
        ‖pressureGradient ϖ t 0‖ ≤ C) ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖navierStokesResidual ν u p t 0‖ ≤ F := by
  obtain ⟨C, hC⟩ := OriginStrain.eventually_bounds hδ hϖ
  obtain ⟨F, U, hU, hres⟩ := ResidualLine.candidate_boundedNear hc
  have hCt := tendsto_origin.eventually hC
  have hUt := tendsto_origin.eventually (Filter.eventually_mem_set.2 hU)
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), ((t, 0) : SpaceTime) ∈ ResidualLine.strip := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with t ht h0
    exact ResidualLine.mem_strip.2 ⟨mem_Ioi.1 h0, mem_Iio.1 ht⟩
  refine ⟨C, F, ?_, ?_, ?_⟩
  · filter_upwards [hCt, hin] with t hC ht
    obtain ⟨hu, hp⟩ := ResidualLine.candidate_regular hc ht
    exact ⟨hu, ResidualLine.RegularAt.of_contDiffAt hC.1, hp,
      (hC.2.1.differentiableAt one_ne_zero).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t 0).differentiableAt⟩
  · filter_upwards [hCt] with t hC
    exact hC.2.2
  · filter_upwards [hUt, hin] with t hUt ht
    exact hres (t, 0) hUt ht

/-- **A perturbation that does not vanish at the singular point, with a pressure perturbation of
class `C¹`, forces an unbounded force.** Let `(u, p, f)` be a flow with the properties of
Theorem 1.1 at viscosity `ν` and `AxisStrain`. Let `δ` be a velocity of class `C²` and `ϖ` a
pressure of class `C¹` at the singular point `(1, 0)` of space-time, with `δ (1, 0) ≠ 0`. Then
the residual of `(u + δ, p + ϖ)` at viscosity `ν`, the force required by their momentum
equation, tends to infinity in norm along the points `(t, 0)` as `t ↑ 1`. The gradient of `ϖ` is
bounded near `(1, 0)`; for a pressure whose gradient is not bounded the statement can fail at
these points: see the pressure that is linear in `x` under "What stays open" in the module
docstring, which is not formalized.

Why it matters: it holds for every flow with the properties of Theorem 1.1 that has `AxisStrain`,
at every viscosity; `breakdown_order_zero` supplies such a flow.
Proof idea: at the points `(t, 0)` the flow is regular with a bounded residual
(`ResidualLine.candidate_regular`, `ResidualLine.candidate_boundedNear`), the perturbation has
bounded terms (`OriginStrain.eventually_bounds`), and `‖δ (t, 0)‖ ≥ ‖δ (1, 0)‖ / 2` for `t`
close to `1` by continuity. Then `AxisStrain.tendsto_residual_atTop` applies. -/
theorem ProblemStatement.CandidateProperties.tendsto_residual_atTop
    (hc : CandidateProperties ν u p f K)
    (s : AxisStrain u) (hδ : ContDiffAt ℝ 2 δ ((1 : ℝ), (0 : ℝ^3)))
    (hϖ : ContDiffAt ℝ 1 ϖ ((1 : ℝ), (0 : ℝ^3))) (h0 : δ (1, 0) ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖navierStokesResidual ν (u + δ) (p + ϖ) t 0‖) (𝓝[<] 1) atTop := by
  obtain ⟨C, F, hreg, hbd, hF⟩ := hc.eventually_setup hδ hϖ
  have hm : 0 < ‖δ (1, 0)‖ / 2 := half_pos (norm_pos_iff.2 h0)
  have h1 : Tendsto (fun t : ℝ ↦ ‖δ (t, 0)‖) (𝓝[<] 1) (𝓝 ‖δ ((1 : ℝ), (0 : ℝ^3))‖) :=
    (hδ.continuousAt.norm.tendsto).comp tendsto_origin
  exact s.tendsto_residual_atTop hm hreg hbd hF
    (h1.eventually_const_le (half_lt_self (norm_pos_iff.2 h0)))

/-- **Theorem 1.1 with rigidity at order zero.** For every viscosity `ν > 0` there are a
velocity, a pressure, a force and a compact set with the properties of Theorem 1.1, no global
smooth solution of bounded energy for this force and zero datum, `RefinedProperties`,
`CoreIsBase ν`, and the following property: for every velocity `δ` of class `C²` and every
pressure `ϖ` of class `C¹` at the singular point `(1, 0)` with `δ (1, 0) ≠ 0`, the residual of
`(u + δ, p + ϖ)` at viscosity `ν`, which is the force required by their momentum equation,
tends to infinity in norm along the points `(t, 0)` as `t ↑ 1`. No divergence-free hypothesis is
made on `δ`. This is an existence statement whose witness is the flow of the construction, and
the pressure correction is of class `C¹`: it is not a statement about every flow with the
properties of Theorem 1.1 or about every pressure.

Why it matters: a regular change of the constructed flow that does not vanish at the singular
point needs a force that is unbounded there, while the force of the flow itself is smooth. So
among such changes only those with `δ (1, 0) = 0` can keep the force bounded.
Proof idea: the flow of `breakdown_coreIsBase` has `AxisStrain` (`CoreIsBase.axisStrain`); apply
`ProblemStatement.CandidateProperties.tendsto_residual_atTop`. -/
@[answers perturbation force : construction]
theorem breakdown_order_zero (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧ CoreIsBase ν u ∧
      ∀ (δ : VelocityField) (ϖ : PressureField), ContDiffAt ℝ 2 δ ((1 : ℝ), (0 : ℝ^3)) →
        ContDiffAt ℝ 1 ϖ ((1 : ℝ), (0 : ℝ^3)) → δ (1, 0) ≠ 0 →
        Tendsto (fun t : ℝ ↦ ‖navierStokesResidual ν (u + δ) (p + ϖ) t 0‖) (𝓝[<] 1) atTop := by
  obtain ⟨u, p, f, K, hc, hn, hr, hb⟩ := breakdown_coreIsBase ν hν
  exact ⟨u, p, f, K, hc, hn, hr, hb, fun δ ϖ hδ hϖ h0 ↦
    hc.tendsto_residual_atTop (hb.axisStrain hν) hδ hϖ h0⟩

end Rigidity

end NavierStokesR3
