/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansionHessian
public import EulerBlowup.Boundary.Stability.ResidualFarCriteria
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolder
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The strain-free velocity of an `X₁` source

## Motivation

How large are the strain-free planar velocity of the stream of an `X₁` source and its gradient:
near the origin, far from it and at the axis, in the forms that the weighted norms of the energy
need? The coupling comparison uses these bounds for the velocity of the source `Ω(ω₁) - ω₁`
(step 4 of the Euler outline, a part of the comparison of Part I, Section 6.4.9; questions
`bb-steps` and `bb-euler`).

## The idea

Let `f` be an `X₁` source with `‖f‖_{X₁} ≤ M` (`IsSource f M`), `ψ = qP(f)` its half-plane
stream (`quadrantPotential`) and `m = mixedCoefficient f = ψ_xy(0)` its mixed coefficient. The
strain-free velocity `ũ = ∇^⊥ψ - c(ψ) (x₀, -x₁)` (`strainFreeVelocity`, `c(ψ) = -m`) is the
planar velocity of `ψ` without its linear part at the origin. On the open upper half-plane it is
`∇^⊥(ψ - m x₀x₁)` (`IsSource.strainFreeVelocity_u_eventuallyEq`,
`IsSource.strainFreeVelocity_v_eventuallyEq`, with `strainFreeStream f = ψ - m x₀x₁`). So the
bounds of `ũ` and of `∇ũ` are bounds of the first and second derivatives of `E = ψ - m x₀x₁`.
They follow from Part I, Lemmas 6.11 and 6.12 and the decay (6.59):

* near the origin (`exists_isNearBound_strainFreeVelocity`): `ũ₀`, `ũ₁` have near bounds of order
  `5/2` and their first derivatives of order `3/2`, with the constant `K M`. Lemma 6.11 gives
  `|∇²E| ≲ M |x|²`, and `∇E` tends to zero at the origin, so integration from the origin gives
  `|∇E| ≲ M |x|³`. The two-point bound of `∇²E` is the one of the corrected Hessian of
  Lemma 6.12, plus a smooth quartic term;
* everywhere (`exists_strainFreeVelocity_bounds`): `|ũ₀| ≤ K M |x₀|`, `|ũ₁| ≤ K M x₁` and
  `|∂ₖũⱼ| ≤ K M`, by (6.59) and `|m| ≲ M`. The linear term `m (x₀, -x₁)` of `ũ` does not
  decay, so these bounds have no decaying factor;
* in two-point form (`exists_strainFreeVelocity_holder`): the first derivatives are `1/2`-Hölder
  near the origin (`|x|, |z| ≤ 2`) and `ψ₁`-weighted `1/2`-Hölder away from it (`|x|, |z| ≥ 1`,
  the form (6.62a));
* at the axis (`exists_abs_partialDeriv_strainFreeVelocity_v_le`): `∂ₓũ₁ = ψ_xx` is odd in `x₀`
  and vanishes on the axis `x₀ = 0`. The two-point bounds between `x` and its foot `(0, x₁)`
  give `|∂ₓũ₁(x)| ≤ K M x₀^{1/2} ⟨x⟩^{1/6}` on the quadrant.

## Main results

In every bound the constant `K` exists, does not depend on `f` and `M`, and is not computed.

* `strainFreeStream f`: the stream `qP(f) - m x₀x₁` with `m = mixedCoefficient f`
  (construction).
* `IsSource.strainFreeVelocity_u_eventuallyEq` and `IsSource.strainFreeVelocity_v_eventuallyEq`:
  `ũ₀ = -∂ᵧE` and `ũ₁ = ∂ₓE` near every point of the open upper half-plane, with
  `E = strainFreeStream f` (all `X₁` sources).
* `exists_isNearBound_strainFreeVelocity`: the near bounds of order `5/2` of `ũ₀`, `ũ₁` and of
  order `3/2` of their first derivatives, with the constant `K M` (all `X₁` sources `f` and all
  bounds `M` of their norm).
* `exists_strainFreeVelocity_bounds`: on the open upper half-plane `|ũ₀| ≤ K M |x₀|`,
  `|ũ₁| ≤ K M x₁`, `|∂ₖũⱼ| ≤ K M`, and `∂ₖũⱼ` written with the second derivatives of `qP(f)`
  (the same scope).
* `exists_strainFreeVelocity_holder`: the two-point bounds of `∂ₖũⱼ` with the constant `K M`,
  unweighted for `|x|, |z| ≤ 2` and with the weight `ψ₁` for `|x|, |z| ≥ 1` (the same scope).
* `exists_abs_partialDeriv_strainFreeVelocity_v_le`: `|∂ₓũ₁(x)| ≤ K M x₀^{1/2} ⟨x⟩^{1/6}` on the
  quadrant (the same scope).
* `IsSource.streamStrain_quadrantPotential`: `c(qP(f)) = -m` (all `X₁` sources).
* `IsTangentiallyOdd.partialDeriv_one_axis`: `∂ᵧg = 0` on the axis for a function `g` that is
  odd in `x₀` and differentiable on the open upper half-plane (all such functions).

## Relations

The class `IsSource` and the norm `sourceNorm` are definitions of `Velocity/SourceBounds.lean`.
`strainFreeVelocity` and `streamStrain` are definitions of
`BoussinesqBlowup/Boundary/Interfaces/Velocity.lean`. The potential `quadrantPotential` and the
coefficients `mixedCoefficient` and `quarticCoefficient` are of PDEAtlas. The proofs use
Lemma 6.11 and (6.59) in the forms `exists_hessian_expansion`, `abs_coefficients_le` and
`exists_decay_of_source` (`Velocity/HessianExpansion.lean`), Lemma 6.12 in the form
`exists_isNearBound_correctedHessian` (`ProfileVelocityExpansionHessian.lean`), the scale of
near bounds `IsNearBound` (`NearBounds.lean`), the integration from the origin
`abs_le_mul_pow_of_tendsto` (`ProfileVelocityExpansionFactors.lean`) and the two-point bounds
`exists_abs_hessian_sub_le_of_norm_le_two` (`Velocity/RescaledVelocityHolder.lean`) and
`exists_abs_hessian_sub_mixed_sub_le_of_one_le` (`Velocity/HessianHolder.lean`, (6.62a)).
`exists_strainFreeVelocity_holder` and `exists_abs_partialDeriv_strainFreeVelocity_v_le` are
proved from `exists_strainFreeVelocity_bounds`.

`CouplingSource.lean` uses every bound of this module for the transport of the truncated profile
by `ũ`: the near bounds in `exists_isComponentBounded_sourceAdvection_near`, the three others in
`exists_isComponentBounded_sourceAdvection_far`, and `IsTangentiallyOdd.partialDeriv_one_axis`
in `IsSource.strainFreeVelocity_u_axis`. `CouplingIdentity.lean` uses
`IsSource.streamStrain_quadrantPotential` in the strain identity `rescaledStrain_eq_add`.
`CouplingTailStream.lean` proves bounds from the same lemmas for the half-plane streams of `ω₁`,
in the form `TailStreamBounds` that the tails of the couplings use; the two modules do not use
each other. No other module uses the results of this module.

## What stays open

The constants `K` are not computed. The bounds are stated at points with `x₁ > 0` (the near
bounds for `x₀ ≥ 0`, the axis bound on the open quadrant); nothing is claimed on the wall. The
class `IsSource f M` is the only hypothesis; `CouplingSource.lean` proves it for the source
`Ω(ω₁) - ω₁` of the coupling comparison (`exists_isSource_couplingSource`).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemmas 6.11 and 6.12, (6.59),
  (6.62a), Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_congr_nhds partialDeriv_sub secondPartialDeriv_sub)

open PDE (partialDeriv_neg)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow GreenFunction
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

variable {f : ℝ^2 → ℝ} {M : ℝ}

/-- The strain-free stream `qP(f) - m x₀ x₁`, `m = mixedCoefficient f`, of a source `f`. For an
`X₁` source its perpendicular gradient is the strain-free velocity of `qP(f)` on the open upper
half-plane, so the bounds of this module are bounds of its first and second derivatives. -/
def strainFreeStream (f : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  quadrantPotential f y - mixedCoefficient f * (y 0 * y 1)

namespace IsSource

/-- The strain of the half-plane stream of an `X₁` source is minus its mixed coefficient. This
is the rate of the linear part `c(ψ) (x₀, -x₁)` that `strainFreeVelocity` removes from the
velocity of `ψ = qP(f)`; the strain identity `rescaledStrain_eq_add` uses it as well. Proof: the
mixed derivative of `qP(f)` at the origin is the mixed coefficient
(`IsSource.mixedDerivAtOrigin_quadrantPotential`). -/
theorem streamStrain_quadrantPotential (h : IsSource f M) :
    streamStrain (quadrantPotential f) = -mixedCoefficient f := by
  rw [streamStrain, h.mixedDerivAtOrigin_quadrantPotential.1]

/-- The first derivatives of the strain-free stream on the open upper half-plane. -/
theorem partialDeriv_strainFreeStream (h : IsSource f M) {y : ℝ^2} (hy : y ∈ upperHalfPlane)
    (k : Fin 2) :
    (∂[k] (strainFreeStream f)) y =
      (∂[k] (quadrantPotential f)) y - mixedCoefficient f * (if k = 0 then y 1 else y 0) := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hq : DifferentiableAt ℝ (quadrantPotential f) y :=
    (h.isHalfPlaneStream.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun x : ℝ^2 ↦ mixedCoefficient f * (x 0 * x 1)) y :=
    (differentiableAt_const _).mul
      (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).mul
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
  rw [show strainFreeStream f = fun x ↦ quadrantPotential f x -
    mixedCoefficient f * (x 0 * x 1) from rfl, partialDeriv_sub hq hp]
  simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_mul_coord]

/-- The second derivatives of the strain-free stream on the open upper half-plane. -/
theorem partialDeriv_partialDeriv_strainFreeStream (h : IsSource f M) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k l : Fin 2) :
    (∂[l] (∂[k] (strainFreeStream f))) y =
      (∂[l] (∂[k] (quadrantPotential f))) y - mixedCoefficient f * (if k = l then 0 else 1) := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hq : ContDiffAt ℝ 2 (quadrantPotential f) y :=
    h.isHalfPlaneStream.contDiffOn.contDiffAt hH
  have hp : ContDiffAt ℝ 2 (fun x : ℝ^2 ↦ mixedCoefficient f * (x 0 * x 1)) y :=
    contDiffAt_const.mul (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffAt)
  rw [show strainFreeStream f = fun x ↦ quadrantPotential f x -
    mixedCoefficient f * (x 0 * x 1) from rfl, secondPartialDeriv_sub l k hq hp]
  simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_partialDeriv_mul_coord]

/-- The strain-free stream is `C²` on the open upper half-plane. -/
theorem contDiffAt_strainFreeStream (h : IsSource f M) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    ContDiffAt ℝ 2 (strainFreeStream f) y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  exact (h.isHalfPlaneStream.contDiffOn.contDiffAt hH).sub
    (contDiffAt_const.mul (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffAt))

/-- **The horizontal strain-free velocity** is `-∂ᵧ(qP(f) - m x₀x₁)` near every point of the open
upper half-plane. The bounds of `ũ₀` and of its derivatives start from this formula. Proof: near
such a point the derivative within the closed upper half-plane of the definition is the ordinary
derivative, and the strain of `qP(f)` is `-m`. -/
theorem strainFreeVelocity_u_eventuallyEq (h : IsSource f M) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    strainFreeVelocity (quadrantPotential f) .u =ᶠ[𝓝 x]
      fun y ↦ -(∂[(1 : Fin 2)] (strainFreeStream f)) y := by
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  simp only [strainFreeVelocity, PDE.partialDerivWithin_of_mem_nhds _ hH,
    h.streamStrain_quadrantPotential, h.partialDeriv_strainFreeStream hy]
  simp only [one_ne_zero, ite_false]
  ring

/-- **The vertical strain-free velocity** is `∂ₓ(qP(f) - m x₀x₁)` near every point of the open
upper half-plane. The bounds of `ũ₁` and of its derivatives start from this formula. Proof: as
for the horizontal component. -/
theorem strainFreeVelocity_v_eventuallyEq (h : IsSource f M) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    strainFreeVelocity (quadrantPotential f) .v =ᶠ[𝓝 x]
      fun y ↦ (∂[(0 : Fin 2)] (strainFreeStream f)) y := by
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  simp only [strainFreeVelocity, PDE.partialDerivWithin_of_mem_nhds _ hH,
    h.streamStrain_quadrantPotential, h.partialDeriv_strainFreeStream hy]
  simp only [ite_true]
  ring

end IsSource

/-! ### Near the origin -/

/-- **The strain-free velocity near the origin** (Part I, Lemmas 6.11 and 6.12): for an `X₁`
source `f` with `‖f‖_{X₁} ≤ M`, `ũ₀` and `ũ₁` have near bounds of order `5/2` and their first
derivatives of order `3/2`, with the constant `K M`. In words: `|ũ| ≤ K M |x|³` and
`|∇ũ| ≤ K M |x|²` for `|x| ≤ 3/2`, with the two-point bounds of `IsNearBound`; `K` does not
depend on `f` and `M`. `exists_isComponentBounded_sourceAdvection_near` multiplies these bounds
with those of the profile. Proof: with `E = qP(f) - m x₀x₁`, Lemma 6.11 gives
`|∇²E| ≤ C M |x|²`, and `∇E` tends to zero at the origin, so `|∇E| ≤ 2 C M |x|³` by integration
from the origin. The near bounds of `∇²E` are those of the corrected Hessian of Lemma 6.12 plus
those of the quartic term, whose coefficient is at most `77 M`. -/
theorem exists_isNearBound_strainFreeVelocity : ∃ K, 0 ≤ K ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄,
    IsSource f M →
      IsNearBound (5 / 2) (K * M) (strainFreeVelocity (quadrantPotential f) .u) ∧
      IsNearBound (5 / 2) (K * M) (strainFreeVelocity (quadrantPotential f) .v) ∧
      ∀ k : Fin 2,
        IsNearBound (3 / 2) (K * M) (∂[k] (strainFreeVelocity (quadrantPotential f) .u)) ∧
        IsNearBound (3 / 2) (K * M) (∂[k] (strainFreeVelocity (quadrantPotential f) .v)) := by
  obtain ⟨C₁, hC₁, hE⟩ := exists_hessian_expansion
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨KH, hKH, hH⟩ := exists_isNearBound_correctedHessian
  obtain ⟨Cχ, hχ⟩ := exists_hasOrderBounds_radialCutoff
  have hCχ : 0 ≤ Cχ := (hχ 0).nonneg
  -- the quartic term `χ₀ ∂ₖ∂ₗG` of the corrected Hessian has near bounds of order `3/2`
  have hq : ∀ k l : Fin 2, IsNearBound (3 / 2) (4 * (4 * (Cχ * 4)))
      (fun x ↦ radialCutoff 1 x * quarticHessian k l x) := by
    intro k l
    have h := IsNearBound.of_hasOrderBounds (n := 0 + 2) (by norm_num) (by norm_num)
      (by positivity) fun x _ _ hx3 ↦
        (hχ x).mul (hasOrderBounds_quarticHessian k l (by linarith)) (by linarith)
    rwa [show (((0 + 2 : ℕ)) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
  set K := 8 * (2 * C₁) + KH + 77 * (4 * (4 * (Cχ * 4))) with hK
  refine ⟨K, by positivity, fun f M h ↦ ?_⟩
  have hM := h.nonneg
  set E := strainFreeStream f with hEdef
  set m := mixedCoefficient f with hm
  -- the second derivatives
  have hd2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] E)) y| ≤ C₁ * M * ‖y‖ ^ 2 := by
    intro y hy1 _ k l
    rw [h.partialDeriv_partialDeriv_strainFreeStream hy1]
    exact ((hE h).2 y hy1 k l).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  -- the limits of the first derivatives at the origin
  have hcoord : ∀ x : ℝ^2, ∀ j : Fin 2, |x j| ≤ ‖x‖ := fun x j ↦ by
    simpa using PiLp.norm_apply_le x j
  have hρ1 : ∀ x : ℝ^2, (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hsq : ∀ g : ℝ^2 → ℝ, ∀ C : ℝ, (∀ x ∈ upperHalfPlane, |g x| ≤ C * ‖x‖) →
      Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro g C hg
    have hl : Tendsto (fun x : ℝ^2 ↦ C * ‖x‖) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ^2 ↦ C * ‖x‖) (𝓝 0) (𝓝 (C * ‖(0 : ℝ^2)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hg x hx) hl
  have hlim : ∀ k : Fin 2, Tendsto (∂[k] E) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro k
    refine hsq _ (Cd * M + |m|) fun x hx ↦ ?_
    rw [h.partialDeriv_strainFreeStream hx]
    obtain ⟨-, h1, h0, -⟩ := hdec h x hx
    have hp := hρ1 x
    have hx1 : 0 < x 1 := hx
    have hq0 : |(∂[k] (quadrantPotential f)) x| ≤ Cd * M * ‖x‖ := by
      fin_cases k
      · calc _ ≤ Cd * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h0
          _ ≤ Cd * M * x 1 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ Cd * M * ‖x‖ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcoord x 1))
                (by positivity)
      · calc _ ≤ Cd * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h1
          _ ≤ Cd * M * |x 0| * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ Cd * M * ‖x‖ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hcoord x 0) (by positivity)
    have hc0 : |m * (if k = 0 then x 1 else x 0)| ≤ |m| * ‖x‖ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs
      · exact hcoord x 1
      · exact hcoord x 0
    calc _ ≤ |(∂[k] (quadrantPotential f)) x| + |m * (if k = 0 then x 1 else x 0)| :=
          abs_sub _ _
      _ ≤ Cd * M * ‖x‖ + |m| * ‖x‖ := add_le_add hq0 hc0
      _ = (Cd * M + |m|) * ‖x‖ := by ring
  -- the first derivatives
  have hd1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k : Fin 2,
      |(∂[k] E) y| ≤ 2 * C₁ * M * ‖y‖ ^ 3 := by
    intro y hy1 hy2 k
    exact abs_le_mul_pow_of_tendsto (g := ∂[k] E) (B := 2 * C₁ * M) (m := 2)
      (by positivity) (fun z hz1 hz2 ↦ ⟨((h.contDiffAt_strainFreeStream hz1).partialDeriv k
        (k := 1) (by norm_num)).differentiableAt (by norm_num),
        (norm_fderiv_le_abs_add_abs _ z).trans
          (by linarith [hd2 z hz1 hz2 k 0, hd2 z hz1 hz2 k 1])⟩) (hlim k) hy1 hy2
  -- the near bounds of the first derivatives of `E`
  have hE1 : ∀ k : Fin 2, IsNearBound (5 / 2) (4 * (2 * C₁ * M)) (∂[k] E) := by
    intro k
    have h' := IsNearBound.of_hasOrderBounds (n := 3) (f := ∂[k] E) (by norm_num) le_rfl
      (by positivity) fun x _ hx1 hx3 ↦ ⟨by positivity,
        ⟨((h.contDiffAt_strainFreeStream hx1).partialDeriv k (k := 1)
          (by norm_num)).differentiableAt (by norm_num), hd1 x hx1 (by linarith) k,
        (norm_fderiv_le_abs_add_abs _ x).trans (by
          have h0 := hd2 x hx1 (by linarith) k 0
          have h1 := hd2 x hx1 (by linarith) k 1
          rw [show 3 - 1 = 2 from rfl]
          nlinarith [hd2 x hx1 (by linarith) k 0, norm_nonneg x, sq_nonneg ‖x‖])⟩⟩
    rwa [show ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 by norm_num] at h'
  -- the near bounds of the second derivatives of `E`
  obtain ⟨-, hdq⟩ := abs_coefficients_le hM h.continuousOn h.odd
    ((weightedNorm_growWeight_le_sourceNorm f).trans h.norm_le)
  have hE2 : ∀ k l : Fin 2, IsNearBound (3 / 2) (K * M) (∂[l] (∂[k] E)) := by
    intro k l
    have hc := (hH h k l).add ((hq k l).const_mul (quarticCoefficient f))
    refine (hc.mono ?_).congr fun x _ hx1 ↦ ?_
    · have h77 : |quarticCoefficient f| * (4 * (4 * (Cχ * 4))) ≤
          77 * (4 * (4 * (Cχ * 4))) * M := by nlinarith
      have : KH * M + |quarticCoefficient f| * (4 * (4 * (Cχ * 4))) ≤ K * M := by
        rw [hK]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (2 * C₁)) hM]
      exact this
    · rw [h.partialDeriv_partialDeriv_strainFreeStream hx1, correctedHessian]
      ring
  have hKE : 4 * (2 * C₁ * M) ≤ K * M := by
    rw [hK]; nlinarith [mul_nonneg hKH hM, mul_nonneg (by positivity :
      (0 : ℝ) ≤ 77 * (4 * (4 * (Cχ * 4)))) hM]
  -- `ũ₀ = -∂ᵧE` and `ũ₁ = ∂ₓE` near every point of the open upper half-plane
  have hu := fun x (hx : x ∈ upperHalfPlane) ↦ h.strainFreeVelocity_u_eventuallyEq hx
  have hv := fun x (hx : x ∈ upperHalfPlane) ↦ h.strainFreeVelocity_v_eventuallyEq hx
  refine ⟨((hE1 1).neg.mono hKE).congr fun x _ hx1 ↦ (hu x hx1).self_of_nhds.symm,
    ((hE1 0).mono hKE).congr fun x _ hx1 ↦ (hv x hx1).self_of_nhds.symm, fun k ↦ ⟨?_, ?_⟩⟩
  · refine (hE2 1 k).neg.congr fun x _ hx1 ↦ ?_
    rw [partialDeriv_congr_nhds k (hu x hx1)]
    exact (partialDeriv_neg (f := ∂[(1 : Fin 2)] E) (i := k) (x := x)).symm
  · refine (hE2 0 k).congr fun x _ hx1 ↦ ?_
    rw [partialDeriv_congr_nhds k (hv x hx1)]

/-! ### Away from the origin -/

/-- **The strain-free velocity everywhere** (Part I, (6.59)): for an `X₁` source with
`‖f‖_{X₁} ≤ M`, on the open upper half-plane `|ũ₀| ≤ K M |x₀|`, `|ũ₁| ≤ K M x₁` and
`|∂ₖũⱼ| ≤ K M`; the derivatives are those of `∇^⊥(qP(f) - m x₀x₁)`. The far part of the
transport (`exists_isComponentBounded_sourceAdvection_far`) uses the bounds, and the two-point
and axis bounds below use the formulas of the derivatives. Proof: (6.59) bounds
`|∂ᵧqP(f)| / |x₀|`, `|∂ₓqP(f)| / x₁` and `|∇²qP(f)|` by `C M`, and `|m| ≤ 66 M` by Lemma 6.11;
the constant is `K = C + 66`. -/
theorem exists_strainFreeVelocity_bounds : ∃ K, 0 ≤ K ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄,
    IsSource f M → ∀ y : ℝ^2, 0 < y 1 →
      |strainFreeVelocity (quadrantPotential f) .u y| ≤ K * M * |y 0| ∧
      |strainFreeVelocity (quadrantPotential f) .v y| ≤ K * M * y 1 ∧
      ∀ k : Fin 2,
        (∂[k] (strainFreeVelocity (quadrantPotential f) .u)) y =
          -((∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) y -
            mixedCoefficient f * (if (1 : Fin 2) = k then 0 else 1)) ∧
        (∂[k] (strainFreeVelocity (quadrantPotential f) .v)) y =
          (∂[k] (∂[(0 : Fin 2)] (quadrantPotential f))) y -
            mixedCoefficient f * (if (0 : Fin 2) = k then 0 else 1) ∧
        |(∂[k] (strainFreeVelocity (quadrantPotential f) .u)) y| ≤ K * M ∧
        |(∂[k] (strainFreeVelocity (quadrantPotential f) .v)) y| ≤ K * M := by
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  refine ⟨Cd + 66, by positivity, fun f M h y hy ↦ ?_⟩
  have hM := h.nonneg
  -- the mixed coefficient: `|m| ≤ 66 M`
  obtain ⟨hm, -⟩ := abs_coefficients_le hM h.continuousOn h.odd
    ((weightedNorm_growWeight_le_sourceNorm f).trans h.norm_le)
  set m := mixedCoefficient f with hmdef
  -- the decay (6.59) of the Hessian and of the first derivatives of `qP(f)` at `y`
  obtain ⟨h2, h1, h0, -⟩ := hdec h y hy
  have hp : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hy1 : 0 < y 1 := hy
  have hu := (h.strainFreeVelocity_u_eventuallyEq hy)
  have hv := (h.strainFreeVelocity_v_eventuallyEq hy)
  -- the derivatives of `ũ` are, up to the sign, entries of the Hessian of `qP(f) - m x₀x₁`
  have hdu : ∀ k : Fin 2, (∂[k] (strainFreeVelocity (quadrantPotential f) .u)) y =
      -((∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) y -
        m * (if (1 : Fin 2) = k then 0 else 1)) := by
    intro k
    rw [partialDeriv_congr_nhds k hu, ← h.partialDeriv_partialDeriv_strainFreeStream hy]
    exact partialDeriv_neg (f := ∂[(1 : Fin 2)] (strainFreeStream f)) (i := k) (x := y)
  have hdv : ∀ k : Fin 2, (∂[k] (strainFreeVelocity (quadrantPotential f) .v)) y =
      (∂[k] (∂[(0 : Fin 2)] (quadrantPotential f))) y -
        m * (if (0 : Fin 2) = k then 0 else 1) := by
    intro k
    rw [partialDeriv_congr_nhds k hv, ← h.partialDeriv_partialDeriv_strainFreeStream hy]
  -- these entries are bounded: the Hessian of `qP(f)` by (6.59), the constant by `|m| ≤ 66 M`
  have hH : ∀ k l : Fin 2, |(∂[l] (∂[k] (quadrantPotential f))) y -
      m * (if k = l then 0 else 1)| ≤ (Cd + 66) * M := by
    intro k l
    have hb : |(∂[l] (∂[k] (quadrantPotential f))) y| ≤ Cd * M :=
      (h2 k l).trans (mul_le_of_le_one_right (by positivity) hp)
    have hc : |m * (if k = l then 0 else 1)| ≤ 66 * M := by
      split_ifs
      · rw [mul_zero, abs_zero]; positivity
      · rw [mul_one]; exact hm
    calc _ ≤ _ := abs_sub _ _
      _ ≤ Cd * M + 66 * M := add_le_add hb hc
      _ = (Cd + 66) * M := by ring
  refine ⟨?_, ?_, fun k ↦ ⟨hdu k, hdv k, ?_, ?_⟩⟩
  -- `ũ₀ = -∂ᵧqP(f) + m x₀`, and both terms are `O(M |x₀|)`
  · rw [hu.self_of_nhds, abs_neg, h.partialDeriv_strainFreeStream hy]
    simp only [one_ne_zero, ite_false]
    calc _ ≤ |(∂[(1 : Fin 2)] (quadrantPotential f)) y| + |m * y 0| := abs_sub _ _
      _ ≤ Cd * M * |y 0| + 66 * M * |y 0| := by
          refine add_le_add (h1.trans (mul_le_of_le_one_right (by positivity) hp)) ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ = (Cd + 66) * M * |y 0| := by ring
  -- `ũ₁ = ∂ₓqP(f) - m x₁`, and both terms are `O(M x₁)`
  · have hv0 : strainFreeVelocity (quadrantPotential f) .v y =
        (∂[(0 : Fin 2)] (strainFreeStream f)) y := hv.self_of_nhds
    rw [hv0, h.partialDeriv_strainFreeStream hy]
    simp only [ite_true]
    calc _ ≤ |(∂[(0 : Fin 2)] (quadrantPotential f)) y| + |m * y 1| := abs_sub _ _
      _ ≤ Cd * M * y 1 + 66 * M * y 1 := by
          refine add_le_add (h0.trans (mul_le_of_le_one_right (by positivity) hp)) ?_
          rw [abs_mul, abs_of_pos hy1]; exact mul_le_mul_of_nonneg_right hm hy1.le
      _ = (Cd + 66) * M * y 1 := by ring
  · rw [hdu k, abs_neg]; exact hH 1 k
  · rw [hdv k]; exact hH 0 k

/-- **The derivatives of the strain-free velocity in two-point form**: `1/2`-Hölder with the
constant `K M` near the origin (`|x|, |z| ≤ 2`) and `ψ₁`-weighted `1/2`-Hölder away from it
(`|x|, |z| ≥ 1`, Part I (6.62a)). These are the two forms in which the far criterion
`isComponentBounded_far_roughTerm` takes a gradient of a velocity. Proof: up to the sign,
`∂ₖũⱼ` is an entry of the Hessian of `qP(f)` minus the constant `m (1 - δ)`. The constant cancels
in the unweighted difference, which `exists_abs_hessian_sub_le_of_norm_le_two` bounds; the
weighted difference is `exists_abs_hessian_sub_mixed_sub_le_of_one_le`. -/
theorem exists_strainFreeVelocity_holder : ∃ K, 0 ≤ K ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄,
    IsSource f M → ∀ (j : VelocityComponent), (j = .u ∨ j = .v) → ∀ (k : Fin 2) (x z : ℝ^2),
      0 < x 1 → 0 < z 1 →
      (‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
        |(∂[k] (strainFreeVelocity (quadrantPotential f) j)) x -
          (∂[k] (strainFreeVelocity (quadrantPotential f) j)) z| ≤ K * M * ‖x - z‖ ^ (1 / 2 : ℝ)) ∧
      (1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * (∂[k] (strainFreeVelocity (quadrantPotential f) j)) x -
          holderWeight 0 z * (∂[k] (strainFreeVelocity (quadrantPotential f) j)) z| ≤
            K * M * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨K₀, hK₀, hb⟩ := exists_strainFreeVelocity_bounds
  obtain ⟨Cn, hCn, hnear⟩ := exists_abs_hessian_sub_le_of_norm_le_two
  obtain ⟨Ca, hCa, hfar⟩ := exists_abs_hessian_sub_mixed_sub_le_of_one_le
  refine ⟨Cn + Ca, by positivity, fun f M h j hj k x z hx hz ↦ ?_⟩
  have hM := h.nonneg
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  rcases hj with rfl | rfl
  -- the horizontal component: `∂ₖũ₀` is minus an entry of the Hessian of `qP(f) - m x₀x₁`
  · rw [(hb h x hx).2.2 k |>.1, (hb h z hz).2.2 k |>.1]
    refine ⟨fun hx2 hz2 ↦ ?_, fun hx1 hz1 ↦ ?_⟩
    · have := hnear h 1 k x z hx hz hx2 hz2
      calc _ = |(∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) x -
            (∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) z| := by
            rw [← abs_neg]; ring_nf
        _ ≤ Cn * M * ‖x - z‖ ^ (1 / 2 : ℝ) := this
        _ ≤ (Cn + Ca) * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr; linarith
    · have := hfar h 1 k x z hx hz hx1 hz1
      calc _ = |holderWeight 0 x * ((∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) x -
              mixedCoefficient f * (if (1 : Fin 2) = k then 0 else 1)) -
            holderWeight 0 z * ((∂[k] (∂[(1 : Fin 2)] (quadrantPotential f))) z -
              mixedCoefficient f * (if (1 : Fin 2) = k then 0 else 1))| := by
            rw [← abs_neg]; ring_nf
        _ ≤ Ca * M * ‖x - z‖ ^ (1 / 2 : ℝ) := this
        _ ≤ (Cn + Ca) * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr; linarith
  -- the vertical component: `∂ₖũ₁` is an entry of the same Hessian
  · rw [(hb h x hx).2.2 k |>.2.1, (hb h z hz).2.2 k |>.2.1]
    refine ⟨fun hx2 hz2 ↦ ?_, fun hx1 hz1 ↦ ?_⟩
    · have := hnear h 0 k x z hx hz hx2 hz2
      calc _ = |(∂[k] (∂[(0 : Fin 2)] (quadrantPotential f))) x -
            (∂[k] (∂[(0 : Fin 2)] (quadrantPotential f))) z| := by ring_nf
        _ ≤ Cn * M * ‖x - z‖ ^ (1 / 2 : ℝ) := this
        _ ≤ (Cn + Ca) * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr; linarith
    · exact (hfar h 0 k x z hx hz hx1 hz1).trans (by gcongr; linarith)

/-- The derivative `∂ᵧg` of a function odd in `x₀` and differentiable on the open upper
half-plane vanishes on the axis. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_one_axis
    {g : ℝ^2 → ℝ} (hg : IsTangentiallyOdd g)
    (hd : ∀ y ∈ upperHalfPlane, DifferentiableAt ℝ g y) {p : ℝ^2} (hp : p ∈ upperHalfPlane)
    (hp0 : p 0 = 0) : (∂[1] g) p = 0 := by
  have hpar : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) g :=
    fun y hy ↦ by rw [hg y (le_of_lt hy)]; ring
  have hσ := fun y (hy : y ∈ upperHalfPlane) ↦ Boussinesq.coordinateReflection_mem_upperHalfPlane hy
  have hd0 : DifferentiableOn ℝ g upperHalfPlane := fun y hy ↦ (hd y hy).differentiableWithinAt
  exact (hpar.partialDeriv_of_ne isOpen_upperHalfPlane hσ hd0 (j := 1)
    (by decide)).eq_zero_of_apply_eq_zero hp hp0

/-- **The axis bound of `∂ₓũ₁`**: `∂ₓũ₁ = ψ_xx` is odd in `x₀`, so it vanishes at the foot
`(0, x₁)`; the near two-point bound (for `|x| ≤ 2`), the far one with `ψ₁ ≥ |x|^{-1/6}/5` (for
`x₁ ≥ 1`) and the pointwise one with `x₀ > 1` (otherwise) give
`|∂ₓũ₁(x)| ≤ K M x₀^{1/2} ⟨x⟩^{1/6}` on the quadrant. The weights of the norms `Xᵢ` are singular
at the axis; this bound gives the factor `x₀^{1/2}` to the term `∂ₓũ₁ ∂ᵧθ̄₀` of the transport
(`exists_isComponentBounded_sourceAdvection_far`). -/
theorem exists_abs_partialDeriv_strainFreeVelocity_v_le : ∃ K, 0 ≤ K ∧
    ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource f M → ∀ x ∈ Boussinesq.BoundaryBlowup.quadrant,
      |(∂[(0 : Fin 2)] (strainFreeVelocity (quadrantPotential f) .v)) x| ≤
        K * M * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by
  obtain ⟨Kb, hKb, hb⟩ := exists_strainFreeVelocity_bounds
  obtain ⟨Kh, hKh, hhol⟩ := exists_strainFreeVelocity_holder
  refine ⟨5 * Kh + Kb, by positivity, fun f M h x hx ↦ ?_⟩
  have hM := h.nonneg
  set D := ∂[(0 : Fin 2)] (strainFreeVelocity (quadrantPotential f) .v) with hDdef
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have ht1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have ht6 : 1 ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hs0 : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  -- the foot
  set p := x - x 0 • EuclideanSpace.single 0 (1 : ℝ) with hpdef
  obtain ⟨hp0, hp1, hxp⟩ := foot_apply x
  rw [← hpdef] at hp0 hp1 hxp
  rw [abs_of_pos hx0] at hxp
  have hpH : 0 < p 1 := by rw [hp1]; exact hx1
  have hpn : ‖p‖ = x 1 := by
    have h2 := EuclideanSpace.norm_sq_fin_two p
    rw [hp0, hp1] at h2
    have : ‖p‖ ^ 2 = x 1 ^ 2 := by rw [h2]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hx1.le (by norm_num)).1 this
  -- `∂ₓũ₁ = ∂ₓ²qP(f)` vanishes at the foot, because `qP(f)` is odd in `x₀`
  have hDp : D p = 0 := by
    have e := ((hb h p hpH).2.2 0).2.1
    rw [hDdef, e]
    simp only [ite_true, mul_zero, sub_zero]
    exact h.isHalfPlaneStream.odd.partialDeriv_zero_zero_axis
      (fun y hy ↦ h.isHalfPlaneStream.contDiffOn.contDiffAt
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)) hpH hp0
  have hx1n : x 1 ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 1; rw [Real.norm_eq_abs, abs_of_pos hx1] at this; exact this
  rcases le_or_gt 1 (x 1) with h1 | h1
  · -- the far form
    have hfar := (hhol h .v (Or.inr rfl) 0 x p hx1 hpH).2 (h1.trans hx1n) (hpn ▸ h1)
    rw [← hDdef, hDp, mul_zero, sub_zero, hxp, abs_mul,
      abs_of_pos (holderWeight_pos 0 (fun h0 ↦ by rw [h0] at hx1; simp at hx1))] at hfar
    -- the weight is removed with `ψ₁ ≥ |x|^{-1/6}/5`, at the cost of the factor `5 |x|^{1/6}`
    have hψ := rpow_le_holderWeight_zero x
    have hr : 0 < ‖x‖ := by linarith
    have hr6 : 0 < ‖x‖ ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos hr _
    have hinv : ‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    have hD : |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) ≤ Kh * M * x 0 ^ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left hψ (abs_nonneg _)).trans (by linarith [hfar])
    have hle : ‖x‖ ^ (1 / 6 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
    have hD' : |D x| ≤ 5 * Kh * M * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ 5 * ‖x‖ ^ (1 / 6 : ℝ))
      calc |D x| = |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) := by
            rw [show |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) =
              |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (1 / 6 : ℝ)) by ring, hinv, mul_one]
        _ ≤ _ := this
        _ = _ := by ring
    calc |D x| ≤ 5 * Kh * M * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) := hD'
      _ ≤ 5 * Kh * M * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (5 * Kh + Kb) * M * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by
          gcongr; linarith
  rcases le_or_gt ‖x‖ 2 with h2 | h2
  · -- the near form
    have hnear := (hhol h .v (Or.inr rfl) 0 x p hx1 hpH).1 h2 (by rw [hpn]; linarith)
    rw [← hDdef, hDp, sub_zero, hxp] at hnear
    calc |D x| ≤ Kh * M * x 0 ^ (1 / 2 : ℝ) := hnear
      _ ≤ (5 * Kh + Kb) * M * x 0 ^ (1 / 2 : ℝ) * 1 := by
          rw [mul_one]; gcongr; linarith
      _ ≤ _ := by gcongr
  · -- far from the axis
    have hx0' : 1 ≤ x 0 := by
      have h2' := EuclideanSpace.norm_sq_fin_two x
      nlinarith
    have hs1 : 1 ≤ x 0 ^ (1 / 2 : ℝ) := Real.one_le_rpow hx0' (by norm_num)
    calc |D x| ≤ Kb * M := ((hb h x hx1).2.2 0).2.2.2
      _ ≤ (5 * Kh + Kb) * M * 1 * 1 := by
          rw [mul_one, mul_one]; gcongr; linarith
      _ ≤ _ := by gcongr

end Euler.BoundaryBlowup
