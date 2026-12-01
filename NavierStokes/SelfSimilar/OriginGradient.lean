/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.Theorem
import NavierStokes.Robustness.CoreCurl
import NavierStokes.SelfSimilar.Modulated
import Questions.NavierStokes

/-!
# The velocity gradient at the singular point: strain and rotation at two rates

## Motivation

Is the blowup self-similar near the singular point, and in which sense? This is a part of
question `zoom` (Hou's fifth question) and of the thought experiment `zoom` of the site (zoom
into the singular point). This file proves the negative half for forms with one scalar
amplitude: the flow of the construction satisfies no identity
`u (t, x) = λ(t) • U (σ(t) x)` on a cylinder around the singular point, for any amplitude `λ`,
any profile `U` and any invertible rescalings `σ(t)` that keep the line of `e_x`. This contains
every power-law form in time, Leray's form included. A separate argument excludes discrete
self-similarity. It does not exclude a form with one amplitude for each of the radial, azimuthal
and axial components and two lengths; the gradient formula below has that structure.

## The idea

Near the origin the flow is the base flow of Section 5 of the paper, whose derivative in space
at the origin is known entry by entry. With `τ = 1 - t` it is

`D_x u (t, 0) = τ⁻¹ diag (-2, -2, 4) + Ω(t) R`, `Ω(t) = ω₀ τ^(-(1 + h))`, `ω₀ > 0`,

where `R` is the rotation of the horizontal plane by a right angle. The symmetric part, the
strain, grows like `τ⁻¹`, the rate that the scaling of the Navier–Stokes equations gives. The
rotation rate of the vortex grows faster, by the factor `τ^(-h)`. A form
`u (t, x) = λ(t) U (σ(t) x)` makes the gradients at two times proportional along every
direction that the rescalings keep. The first column of the gradient is
`(-2 τ⁻¹, ω₀ τ^(-(1 + h)), 0)`: its two entries are not proportional in time. So no such form
has invertible rescalings that keep the line of `e_x`. The same two entries exclude a discrete
self-similarity. In the scales of Section 2.1 of the paper the three entries read: radial speed
`τ^(-1/2)` over the radial length `τ^(1/2)`; azimuthal speed `τ^(-(1/2 + h))` over `τ^(1/2)`;
axial speed `τ^(-(1/2 + h))` over the axial length `τ^(1/2 - h)`.

## Main results

Three families of flows appear. The first is every base flow of Section 5. The second is every
flow with `NavierStokesR3.CoreIsBase ν`, `ν > 0`: a flow that equals the rescaled base flow of
the selected construction on balls `‖x‖ < c √(1 - t)` at late times. The third is the named
velocity `NavierStokesR3.scheduleVelocity ν a`, for every strictly increasing schedule `a` with
`a₀ > 0` and every `ν > 0`; it is a part of the second. A cylinder is a set `T < t < 1`,
`‖x‖ < ρ` with `T < 1` and `ρ > 0`.

* **family** `NavierStokes.SelfSimilar.base_gradient`: for every base flow, the nine entries of
  its gradient at the origin, at every time `t < 1`.
* **family** `NavierStokes.SelfSimilar.gradient_of_coreIsBase`: for every flow with
  `CoreIsBase ν`, `ν > 0`, there is `T < 1` such that for `T < t < 1` the gradient of the
  velocity at the origin is the matrix above. The constants do not depend on the viscosity.
* **family** `NavierStokes.SelfSimilar.not_modulatedOn_of_coreIsBase`: for every flow with
  `CoreIsBase ν`, `ν > 0`: no form `u (t, x) = lam t • U (σ t x)` with a scalar amplitude on
  any cylinder, for any `lam`, any profile `U` and any continuous linear rescalings `σ t` that
  have two-sided inverses and keep the line of `e_x`.
* **family** `NavierStokes.SelfSimilar.not_selfSimilarOn_of_coreIsBase`: for every such flow,
  no form with a power law, `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)`, on any cylinder.
  This includes Leray's exponents `α = β = 1/2`.
* **family** `NavierStokes.SelfSimilar.not_discreteOn_of_coreIsBase`: for every such flow, no
  discrete self-similarity `u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)` on any cylinder,
  for any factor `lam > 0`, `lam ≠ 1` and any exponents.
* **one example** `NavierStokes.SelfSimilar.coreIsBase_scaledBase`: the rescaled base flow of
  the selected construction has `CoreIsBase ν`, so all of the above holds for the base flow
  alone: the obstruction is in the base flow. This says nothing about the waves themselves.
* **family** `NavierStokes.SelfSimilar.coreIsBase_scheduleVelocity`: the named velocity has
  `CoreIsBase ν`.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_gradient`: the gradient formula for the
  named velocity, for `t` close to `1`.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_not_modulatedOn`: the named velocity
  has no modulated form on any cylinder whose invertible rescalings keep the line of `e_x`.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_not_selfSimilarOn`: the named velocity
  has no form with a power law on any cylinder, for any exponents and any profile.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_not_discreteOn`: the named velocity is
  not discretely self-similar on any cylinder, for any factor `lam > 0`, `lam ≠ 1`.

## Relations

* Uses `NavierStokesR3.CoreIsBase` and `NavierStokes.OriginStrain.spatialDerivative_origin`,
  `NavierStokes.OriginStrain.spatialDerivative_base_axis` (the strain),
  `NavierStokes.AxisSwirl.spatialDerivative_axis`,
  `NavierStokes.AxisSwirl.angularVelocity_zero` (the rotation),
  `NavierStokesR3.selectedRotation` (the constant `ω₀`),
  `NavierStokesR3.AxisCurl.spatialDerivative_rescale` (the viscosity), and the general
  obstructions `ModulatedOn.eq_of_two_rates`, `DiscreteOn.eq_of_two_rates` of
  `NavierStokes/SelfSimilar/Modulated.lean`.
* Completes `NavierStokesR3.AxisStrain` (the axial column of the gradient and a lower bound)
  and `NavierStokesR3.AxisCurl.OriginCurl` (the vertical curl `2 ω₀ τ^(-(1 + h))`) to the full
  gradient: `base_gradient` and `gradient_of_coreIsBase` have all nine entries.
* Inside the file: `gradient_of_coreIsBase` is `base_gradient` for the base flow of the
  selected construction, carried to the viscosity `ν`; `not_modulatedOn_of_coreIsBase` and
  `not_discreteOn_of_coreIsBase` apply the two obstructions to the first column of that
  gradient.
* `not_selfSimilarOn_of_coreIsBase` is a corollary of `not_modulatedOn_of_coreIsBase`, by
  `SelfSimilarOn.modulatedOn` and `exists_inverse_rpow_smul_id`. For the construction at
  viscosity one, `fields_not_selfSimilarOn` of `NavierStokes/SelfSimilar/NotSelfSimilar.lean`
  proves the same by another route, which reads two length exponents;
  `fields_not_selfSimilarOn_scaled` of `NavierStokes/SelfSimilar/Relations.lean` carries that
  route to every viscosity `ν > 0`.
* Complements `NavierStokesR3.RefinedProperties.typeII` (the speed at the origin exceeds the
  rate `τ^(-1/2)`): here the gradient is given exactly, and its rotation exceeds `τ⁻¹`.
* The four statements for the construction are the general ones applied to
  `coreIsBase_scheduleVelocity`. `NavierStokes/SelfSimilar/Theorem.lean` selects schedules whose
  named fields have the properties of Theorem 1.1 and restates two of them for these fields.

## What stays open

The amplitude is one number and the rescalings must keep the line of `e_x` and be invertible.
A form with one amplitude for each cylindrical component (the scales of Section 2.1 of the
paper) is not excluded, and whether the flow has such a form exactly, off the axis, is not
decided. A form in which `σ t` turns the horizontal plane, or in which the velocity is
rescaled by a linear map, is not excluded either: for this flow, with freely chosen invertible
`σ t` the gradients at the origin can be matched, so the gradient at the origin alone cannot
exclude it. Asymptotic self-similarity is not excluded;
`NavierStokes/SelfSimilar/ZoomLimit.lean` proves a positive statement of that kind. The time
from which the formula holds is existential. No numerical value of `ω₀` is computed here.
Nothing is proved for a flow with the properties of Theorem 1.1 that does not have
`CoreIsBase`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 2.1: the scales of the core; (4.3) to (4.5): the azimuthal velocity near the axis;
  (B.1), (B.3): the data on the axis.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

open ProblemStatement AxisymmetricFields CorrectionInitialization AxisymmetricResidual
open NavierStokesR3 (scheduleVelocity CoreIsBase selectedBase selectedRotation
  selectedRotation_pos)
open NavierStokesR3.ViscosityScaling (scaledVelocity)
open SelectedCandidateConstruction (selectedBudget selectedThreshold selectedThreshold_geometry)

/-! ## The gradient of the base flow at the origin -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The gradient of a base flow at the origin, all nine entries.** For every base flow
`u_B = AnnularSlowBase.velocity H v upper B` of Section 5, every time `t < 1` and every vector
`w`,

`D_x u_B (t, 0) w = (-2 τ⁻¹ w₀ - Ω w₁, Ω w₀ - 2 τ⁻¹ w₁, 4 τ⁻¹ w₂)`,

with `τ = 1 - t` and `Ω = ω₀ τ^(-(1 + h))`, `ω₀ = C⁻¹ φ(0)` (`C` the normalization of the
profile, `φ(0) = AxisSwirl.phiAxis H v 0 > 0` its swirl coefficient at the origin) and `h` the
exponent of the profile.

Why it matters: the strain `τ⁻¹ diag (-2, -2, 4)` is the symmetric part and the rotation rate
`Ω` the antisymmetric part; they grow at two different rates.

Idea of the proof: the entries are those of `OriginStrain.spatialDerivative_origin`,
`OriginStrain.spatialDerivative_base_axis` and `AxisSwirl.spatialDerivative_axis`, collected
into one formula by linearity. -/
theorem base_gradient (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (w : ℝ^3) :
    spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 w =
      pack
        (-2 * (1 - t) ^ (-(1 : ℝ)) * w 0 -
          W.axis.normalization⁻¹ * AxisSwirl.phiAxis H v 0 * (1 - t) ^ (-(1 + F.data.h)) * w 1)
        (W.axis.normalization⁻¹ * AxisSwirl.phiAxis H v 0 * (1 - t) ^ (-(1 + F.data.h)) * w 0 -
          2 * (1 - t) ^ (-(1 : ℝ)) * w 1)
        (4 * (1 - t) ^ (-(1 : ℝ)) * w 2) := by
  -- the entries that the library gives
  obtain ⟨h00, h11, h20, h21⟩ := OriginStrain.spatialDerivative_origin H v upper B ht
  have hz := OriginStrain.spatialDerivative_base_axis H v upper B ht
  obtain ⟨h10, h01⟩ := AxisSwirl.spatialDerivative_axis H v upper B ht (x := 0) (by simp)
    (by simp)
  have hΩ : AxisSwirl.angularVelocity H v upper B t ((0 : ℝ^3) 2) =
      W.axis.normalization⁻¹ * AxisSwirl.phiAxis H v 0 * (1 - t) ^ (-(1 + F.data.h)) := by
    rw [show (0 : ℝ^3) 2 = 0 by simp, AxisSwirl.angularVelocity_zero _ _ _ _ ht]
    unfold CoordinateAlgebra.A
    rw [show -(1 / 2 + F.data.h) - 1 / 2 = -(1 + F.data.h) by ring]
    ring
  rw [hΩ] at h10 h01
  have hinv : (1 - t) ^ (-(1 : ℝ)) = (1 - t)⁻¹ := Real.rpow_neg_one _
  generalize spatialDerivative (AnnularSlowBase.velocity H v upper B) t 0 = A
    at h00 h11 h20 h21 hz h10 h01 ⊢
  -- `w` in the basis, and linearity
  have hlin : A w = w 0 • A (coordinateVector 0) + w 1 • A (coordinateVector 1) +
      w 2 • A (coordinateVector 2) := by
    have hw : pack (w 0) (w 1) (w 2) = w := by
      ext i
      fin_cases i
      · exact pack_zero _ _ _
      · exact pack_one _ _ _
      · exact pack_two _ _ _
    conv_lhs => rw [← hw]
    simp only [pack, map_add, map_smul]
  have e0 : (coordinateVector 2 : ℝ^3) 0 = 0 := by simp [coordinateVector]
  have e1 : (coordinateVector 2 : ℝ^3) 1 = 0 := by simp [coordinateVector]
  have e2 : (coordinateVector 2 : ℝ^3) 2 = 1 := by simp [coordinateVector]
  rw [hlin, hz]
  ext i
  fin_cases i
  · change (w 0 • A (coordinateVector 0) + w 1 • A (coordinateVector 1) +
      w 2 • (4 / (1 - t)) • (coordinateVector 2 : ℝ^3)) 0 = pack _ _ _ 0
    rw [pack_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h01, e0, hinv]
    ring
  · change (w 0 • A (coordinateVector 0) + w 1 • A (coordinateVector 1) +
      w 2 • (4 / (1 - t)) • (coordinateVector 2 : ℝ^3)) 1 = pack _ _ _ 1
    rw [pack_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10, h11, e1, hinv]
    ring
  · change (w 0 • A (coordinateVector 0) + w 1 • A (coordinateVector 1) +
      w 2 • (4 / (1 - t)) • (coordinateVector 2 : ℝ^3)) 2 = pack _ _ _ 2
    rw [pack_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h20, h21, e2, hinv]
    ring

end Base

/-! ## Every flow whose core is the base flow -/

/-- **The velocity gradient at the singular point.** Let `u` have `NavierStokesR3.CoreIsBase ν`
with `ν > 0`: for `t` close to `1` it equals the rescaled base flow of the selected construction
on a ball `‖x‖ < c √(1 - t)`. Then there is `T < 1` such that for `T < t < 1` the slice
`u (t, ·)` is differentiable at the origin and, for every vector `w`,

`D_x u (t, 0) w = (-2 τ⁻¹ w₀ - Ω w₁, Ω w₀ - 2 τ⁻¹ w₁, 4 τ⁻¹ w₂)`,

with `τ = 1 - t` and `Ω = ω₀ τ^(-(1 + h))`, `ω₀ = selectedRotation > 0`,
`h = SelectedPrimary.h`.

Why it matters: these are all nine entries of the first derivative of the flow at its
singular point. Its symmetric part `τ⁻¹ diag (-2, -2, 4)` grows at the rate of the scaling of
the Navier–Stokes equations; the rotation rate `Ω` grows faster by `τ^(-h)`. The constants do
not depend on the viscosity.

Idea of the proof: near the origin `u` is `√ν u_B (t, x / √ν)`, and this rescaling does not
change the derivative at the origin (`AxisCurl.spatialDerivative_rescale`); the gradient of
`u_B` is `base_gradient`, with `ω₀ = selectedRotation` by definition. `T` is existential. -/
@[answers zoom : family]
theorem gradient_of_coreIsBase {ν : ℝ} (hν : 0 < ν) {u : VelocityField} (hc : CoreIsBase ν u) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 ∧
      ∀ w : ℝ^3, fderiv ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 w =
        pack
          (-2 * (1 - t) ^ (-(1 : ℝ)) * w 0 -
            selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h)) * w 1)
          (selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h)) * w 0 -
            2 * (1 - t) ^ (-(1 : ℝ)) * w 1)
          (4 * (1 - t) ^ (-(1 : ℝ)) * w 2) := by
  obtain ⟨c, hc0, T, hT, hcore⟩ := hc.core
  refine ⟨T, hT, fun t hTt ht ↦ ?_⟩
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hr : 0 < c * Real.sqrt (1 - t) := mul_pos hc0 (Real.sqrt_pos.2 (sub_pos.2 ht))
  -- near the origin the slice of `u` is the slice of the rescaled base flow
  have heq : (fun y : ℝ^3 ↦ u (t, y)) =ᶠ[𝓝 0] fun y ↦ scaledVelocity ν selectedBase (t, y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hr] with y hy
    exact hcore t hTt ht y (mem_ball_zero_iff.1 hy)
  have hbase : DifferentiableAt ℝ (fun y : ℝ^3 ↦ selectedBase (t, y))
      ((Real.sqrt ν)⁻¹ • (0 : ℝ^3)) := by
    rw [smul_zero]
    exact OriginStrain.base_differentiableAt SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper selectedBudget ht 0
  have hsc : DifferentiableAt ℝ (fun y : ℝ^3 ↦ scaledVelocity ν selectedBase (t, y)) 0 :=
    (hbase.comp (0 : ℝ^3) (differentiableAt_id.const_smul (Real.sqrt ν)⁻¹)).const_smul
      (Real.sqrt ν)
  refine ⟨hsc.congr_of_eventuallyEq heq, fun w ↦ ?_⟩
  -- the rescaling to the viscosity does not change the derivative at the origin
  have h2 : fderiv ℝ (fun y : ℝ^3 ↦ scaledVelocity ν selectedBase (t, y)) 0 =
      spatialDerivative selectedBase t 0 := by
    have h3 := NavierStokesR3.AxisCurl.spatialDerivative_rescale (Real.sqrt ν) (Real.sqrt ν)⁻¹
      selectedBase t 0
    rw [mul_inv_cancel₀ hs.ne', one_smul, smul_zero] at h3
    exact h3
  rw [heq.fderiv_eq, h2]
  exact base_gradient SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper selectedBudget ht w

/-- **No modulated form whose invertible rescalings keep the line of `e_x`.** Let `u` have
`NavierStokesR3.CoreIsBase ν` with `ν > 0`. For every amplitude `lam : ℝ → ℝ`, every profile `U`
(no regularity) and every family `σ` of continuous linear rescalings such that for `T < t < 1`
the map `σ t` has a continuous linear two-sided inverse and the eigenvector `e_x`, the identity

`u (t, x) = lam t • U (σ t x)`

fails at some point of the cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`).

Why it matters: within this class the amplitude and the rescalings are arbitrary functions of time,
without any regularity. This covers every power law, every `σ t = μ(t) • id` with `μ(t) ≠ 0` and
every invertible `σ t` that is diagonal in the coordinates, for example with different factors in
the horizontal and the axial direction. Not covered: rescalings that do not keep the line of
`e_x`, and forms with one amplitude for each cylindrical component.

Idea of the proof: along `e_x` the gradient at the origin is `(-2 τ⁻¹, ω₀ τ^(-(1 + h)), 0)`
(`gradient_of_coreIsBase`); a modulated form makes these vectors parallel at any two times
(`ModulatedOn.eq_of_two_rates`), which would give `1 = 1 + h`. -/
@[answers zoom : family]
theorem not_modulatedOn_of_coreIsBase {ν : ℝ} (hν : 0 < ν) {u : VelocityField}
    (hc : CoreIsBase ν u) (lam : ℝ → ℝ) (σ : ℝ → ℝ^3 →L[ℝ] ℝ^3) (U : ℝ^3 → ℝ^3) {T ρ : ℝ}
    (hT : T < 1) (hρ : 0 < ρ)
    (hσ : ∀ t : ℝ, T < t → t < 1 → ∃ (R : ℝ^3 →L[ℝ] ℝ^3) (μ : ℝ),
      (∀ y, σ t (R y) = y) ∧ (∀ x, R (σ t x) = x) ∧
        σ t (coordinateVector 0) = μ • coordinateVector 0) :
    ¬ ModulatedOn u lam σ U (cylinder T ρ) := by
  intro hu
  have hh := SelectedPrimary.outgoing.data.h_pos
  obtain ⟨T₀, hT₀, hg⟩ := gradient_of_coreIsBase hν hc
  have h0 : ∀ t : ℝ, max T T₀ < t → T₀ < t := fun t ht ↦ (le_max_right _ _).trans_lt ht
  have e0 : (coordinateVector 0 : ℝ^3) 0 = 1 := by simp [coordinateVector]
  have e1 : (coordinateVector 0 : ℝ^3) 1 = 0 := by simp [coordinateVector]
  -- the two entries of the first column of the gradient
  have hcol0 : ∀ t : ℝ, max T T₀ < t → t < 1 →
      (EuclideanSpace.proj (0 : Fin 3))
        (fderiv ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 (coordinateVector 0)) =
        -2 * (1 - t) ^ (-(1 : ℝ)) := fun t htT ht ↦ by
    rw [(hg t (h0 t htT) ht).2]
    change pack _ _ _ 0 = _
    rw [pack_zero, e0, e1]
    ring
  have hcol1 : ∀ t : ℝ, max T T₀ < t → t < 1 →
      (EuclideanSpace.proj (1 : Fin 3))
        (fderiv ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 (coordinateVector 0)) =
        selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h)) := fun t htT ht ↦ by
    rw [(hg t (h0 t htT) ht).2]
    change pack _ _ _ 1 = _
    rw [pack_one, e0, e1]
    ring
  have hu' : ModulatedOn u lam σ U (cylinder (max T T₀) ρ) :=
    hu.mono (cylinder_subset (le_max_left T T₀) le_rfl)
  have h := hu'.eq_of_two_rates (max_lt hT hT₀) hρ (e := coordinateVector 0)
    (fun t htT ht ↦ hσ t ((le_max_left _ _).trans_lt htT) ht)
    (fun t htT ht ↦ (hg t (h0 t htT) ht).1)
    (EuclideanSpace.proj (0 : Fin 3)) (EuclideanSpace.proj (1 : Fin 3))
    (a₁ := 1) (a₂ := 1 + SelectedPrimary.h) (c₁ := -2) (c₂ := selectedRotation) (by norm_num)
    selectedRotation_pos.ne' hcol0 hcol1
  linarith

/-- **No self-similar form with a power law.** Let `u` have `NavierStokesR3.CoreIsBase ν` with
`ν > 0`. For all real exponents `α`, `β`, every profile `U : ℝ³ → ℝ³` (no regularity is
assumed) and every cylinder `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`, the identity

`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)`

fails at some point of the cylinder. This covers Leray's form `α = β = 1/2`, the scaling of
the Navier–Stokes equations, and every other pair of exponents.

Idea of the proof: it is the case `lam t = (1 - t)^(-α)`, `σ t = (1 - t)^(-β) • id` of
`not_modulatedOn_of_coreIsBase` (`SelfSimilarOn.modulatedOn`, `exists_inverse_rpow_smul_id`). -/
theorem not_selfSimilarOn_of_coreIsBase {ν : ℝ} (hν : 0 < ν) {u : VelocityField}
    (hc : CoreIsBase ν u) (α β : ℝ) (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn u α β U (cylinder T ρ) := fun hu ↦
  not_modulatedOn_of_coreIsBase hν hc _ _ U hT hρ
    (fun _ _ ht ↦ exists_inverse_rpow_smul_id β _ ht) hu.modulatedOn

/-- **No discrete self-similarity.** Let `u` have `NavierStokesR3.CoreIsBase ν` with `ν > 0`.
For every factor `lam > 0`, `lam ≠ 1`, all real exponents `α`, `β` and every cylinder
`T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`, the identity

`u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)`

fails at some point of the cylinder.

Why it matters: discrete self-similarity with one factor is weaker than a self-similar form
(`SelfSimilarOn.discreteOn`); it is the form of the discretely self-similar solutions of the
literature.

Idea of the proof: the identity makes the gradients at the origin at the times `t` and
`1 - lam (1 - t)` proportional, and the two entries of `gradient_of_coreIsBase` along `e_x`
grow at the rates `1` and `1 + h` (`DiscreteOn.eq_of_two_rates`). -/
theorem not_discreteOn_of_coreIsBase {ν : ℝ} (hν : 0 < ν) {u : VelocityField}
    (hc : CoreIsBase ν u) {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≠ 1) (α β : ℝ) {T ρ : ℝ}
    (hT : T < 1) (hρ : 0 < ρ) : ¬ DiscreteOn u lam α β (cylinder T ρ) := by
  intro hu
  have hh := SelectedPrimary.outgoing.data.h_pos
  obtain ⟨T₀, hT₀, hg⟩ := gradient_of_coreIsBase hν hc
  have e0 : (coordinateVector 0 : ℝ^3) 0 = 1 := by simp [coordinateVector]
  have e1 : (coordinateVector 0 : ℝ^3) 1 = 0 := by simp [coordinateVector]
  have hu' : DiscreteOn u lam α β (cylinder (max T T₀) ρ) :=
    hu.mono (cylinder_subset (le_max_left T T₀) le_rfl)
  have h := hu'.eq_of_two_rates (max_lt hT hT₀) hρ hl hl1 (e := coordinateVector 0)
    (fun t htT ht ↦ (hg t ((le_max_right _ _).trans_lt htT) ht).1)
    (EuclideanSpace.proj (0 : Fin 3)) (EuclideanSpace.proj (1 : Fin 3))
    (a₁ := 1) (a₂ := 1 + SelectedPrimary.h) (c₁ := -2) (c₂ := selectedRotation) (by norm_num)
    selectedRotation_pos.ne'
    (fun t htT ht ↦ by
      rw [(hg t ((le_max_right _ _).trans_lt htT) ht).2]
      change pack _ _ _ 0 = _
      rw [pack_zero, e0, e1]
      ring)
    (fun t htT ht ↦ by
      rw [(hg t ((le_max_right _ _).trans_lt htT) ht).2]
      change pack _ _ _ 1 = _
      rw [pack_one, e0, e1]
      ring)
  linarith

/-! ## The base flow itself -/

/-- **The rescaled base flow is an instance.** For every `ν`, the base velocity of the selected
construction rescaled to the viscosity `ν`, `scaledVelocity ν selectedBase`, has
`NavierStokesR3.CoreIsBase ν`: it equals itself on every ball. So for `ν > 0` the statements of this
file hold for the base flow alone: its gradient at the origin is that of `gradient_of_coreIsBase`,
and on any cylinder around the singular point it has no power-law form, no discrete self-similar
form, and no modulated form whose invertible rescalings keep the line of `e_x`. The obstruction is
in the base flow: the named velocity equals it on balls `‖x‖ < c √(1 - t)` at late times
(`coreIsBase_scheduleVelocity`), so the waves play no role in it. -/
theorem coreIsBase_scaledBase (ν : ℝ) : CoreIsBase ν (scaledVelocity ν selectedBase) :=
  ⟨⟨1, one_pos, 0, zero_lt_one, fun _ _ _ _ _ ↦ rfl⟩⟩

/-! ## The flow of the construction -/

/-- **The named velocity is the rescaled base flow near the origin.** The velocity
`NavierStokesR3.scheduleVelocity ν a` of the stages of the proof of Theorem 1.1, summed with a
strictly increasing schedule `a` with `a₀ > 0` and rescaled to a viscosity `ν > 0`, has
`NavierStokesR3.CoreIsBase ν`. So every statement of the library about flows with `CoreIsBase`
(`CoreIsBase.axisStrain`, `CoreIsBase.originCurl`, the statements of this file) holds for it.
The proof is `AxisymmetricCore.exists_core` and `CoreIsBase.of_eq_selectedBase`. No property
of a force is used; the schedules of `NavierStokesR3.breakdown_quantitative` are such
schedules. -/
theorem coreIsBase_scheduleVelocity {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0)
    {ν : ℝ} (hν : 0 < ν) : CoreIsBase ν (scheduleVelocity ν a) := by
  obtain ⟨c, hc, T, hT, hcore⟩ := AxisymmetricCore.exists_core
    (SelectedCandidateAssembly.exteriorStages selectedBudget selectedThreshold
      selectedThreshold_geometry) hmono ha0
  exact CoreIsBase.of_eq_selectedBase hc hT hcore hν

/-- **The velocity gradient of the construction at the singular point.** Named field:
`u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing schedule `a` with `a₀ > 0`
and `ν > 0`. There is `T < 1` such that for `T < t < 1` the slice `u (t, ·)` is differentiable
at the origin and `D_x u (t, 0) w = (-2 τ⁻¹ w₀ - Ω w₁, Ω w₀ - 2 τ⁻¹ w₁, 4 τ⁻¹ w₂)` for every
`w`, with `τ = 1 - t`, `Ω = ω₀ τ^(-(1 + h))`, `ω₀ = selectedRotation > 0`. This is
`gradient_of_coreIsBase` for the named velocity.

Why it matters: at its singular point the flow has two rates, the strain at the rate
`(1 - t)⁻¹` of the scaling of the equations and the rotation faster by `(1 - t)^(-h)`; the
constants do not depend on `ν`. Idea of the proof: `coreIsBase_scheduleVelocity` and
`gradient_of_coreIsBase`. -/
@[answers zoom : family]
theorem scheduleVelocity_gradient {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      DifferentiableAt ℝ (fun y : ℝ^3 ↦ scheduleVelocity ν a (t, y)) 0 ∧
      ∀ w : ℝ^3, fderiv ℝ (fun y : ℝ^3 ↦ scheduleVelocity ν a (t, y)) 0 w =
        pack
          (-2 * (1 - t) ^ (-(1 : ℝ)) * w 0 -
            selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h)) * w 1)
          (selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h)) * w 0 -
            2 * (1 - t) ^ (-(1 : ℝ)) * w 1)
          (4 * (1 - t) ^ (-(1 : ℝ)) * w 2) :=
  gradient_of_coreIsBase hν (coreIsBase_scheduleVelocity hmono ha0 hν)

/-- **The flow of the construction has no modulated form whose invertible rescalings keep the line
of `e_x`.** Named field: `u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing
schedule `a` with `a₀ > 0` and `ν > 0`. For every amplitude `lam : ℝ → ℝ`, every profile `U`
and every family `σ` of continuous linear rescalings such that for `T < t < 1` the map `σ t`
has a continuous linear two-sided inverse and `e_x` is an eigenvector of it, the identity
`u (t, x) = lam t • U (σ t x)` fails at some point of the cylinder `T < t < 1`, `‖x‖ < ρ`
(`T < 1`, `ρ > 0`). This is `not_modulatedOn_of_coreIsBase` for the named velocity.

Why it matters: no scalar amplitude and no rescalings that keep the line of `e_x` turn the
flow into a fixed profile, on any neighbourhood of the singular point. Idea of the proof:
`coreIsBase_scheduleVelocity` and `not_modulatedOn_of_coreIsBase`, that is the two rates of
the gradient. Not covered: rescalings that do not keep the line of `e_x`, and a form with one
amplitude for each cylindrical component. -/
@[answers zoom : family]
theorem scheduleVelocity_not_modulatedOn {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0)
    {ν : ℝ} (hν : 0 < ν) (lam : ℝ → ℝ) (σ : ℝ → ℝ^3 →L[ℝ] ℝ^3) (U : ℝ^3 → ℝ^3) {T ρ : ℝ}
    (hT : T < 1) (hρ : 0 < ρ)
    (hσ : ∀ t : ℝ, T < t → t < 1 → ∃ (R : ℝ^3 →L[ℝ] ℝ^3) (μ : ℝ),
      (∀ y, σ t (R y) = y) ∧ (∀ x, R (σ t x) = x) ∧
        σ t (coordinateVector 0) = μ • coordinateVector 0) :
    ¬ ModulatedOn (scheduleVelocity ν a) lam σ U (cylinder T ρ) :=
  not_modulatedOn_of_coreIsBase hν (coreIsBase_scheduleVelocity hmono ha0 hν) lam σ U hT hρ hσ

/-- **The flow of the construction is self-similar on no cylinder around the singular point.**
Named field: `u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing schedule `a`
with `a₀ > 0` and `ν > 0`. For all real exponents `α`, `β`, every profile `U : ℝ³ → ℝ³` (no
regularity is assumed) and every cylinder `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`, the
identity `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` fails at some point of the cylinder.
This covers Leray's form `α = β = 1/2`. It is `not_selfSimilarOn_of_coreIsBase` for the named
velocity.

Why it matters: it is the precise form of "not self-similar": no exponents and no profile, on
no neighbourhood of the singular point. Idea of the proof: `coreIsBase_scheduleVelocity` and
`not_selfSimilarOn_of_coreIsBase`. -/
@[answers zoom : family]
theorem scheduleVelocity_not_selfSimilarOn {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0)
    {ν : ℝ} (hν : 0 < ν) (α β : ℝ) (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn (scheduleVelocity ν a) α β U (cylinder T ρ) :=
  not_selfSimilarOn_of_coreIsBase hν (coreIsBase_scheduleVelocity hmono ha0 hν) α β U hT hρ

/-- **The flow of the construction is not discretely self-similar around the singular
point.** Named field: `u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing
schedule `a` with `a₀ > 0` and `ν > 0`. For every factor `lam > 0`, `lam ≠ 1`, all real
exponents `α`, `β` and every cylinder `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`, the
identity `u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)` fails at some point of the
cylinder. This is `not_discreteOn_of_coreIsBase` for the named velocity.

Why it matters: the flow does not repeat itself under one space-time dilation either. Idea of
the proof: `coreIsBase_scheduleVelocity` and `not_discreteOn_of_coreIsBase`. -/
@[answers zoom : family]
theorem scheduleVelocity_not_discreteOn {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0)
    {ν : ℝ} (hν : 0 < ν) {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≠ 1) (α β : ℝ) {T ρ : ℝ}
    (hT : T < 1) (hρ : 0 < ρ) : ¬ DiscreteOn (scheduleVelocity ν a) lam α β (cylinder T ρ) :=
  not_discreteOn_of_coreIsBase hν (coreIsBase_scheduleVelocity hmono ha0 hν) hl hl1 α β hT hρ

end NavierStokes.SelfSimilar
