/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingSourceVelocity
public import EulerBlowup.Boundary.Stability.CouplingTerms
public import EulerBlowup.Boundary.Stability.ResidualNearProfile

/-!
# The transport of the truncated profile by the velocity of an `X₁` source

## Motivation

The main part of the 3D velocity of `ω₁` is the planar velocity of `ω₁` plus the planar velocity
of a small source. Is the transport of the truncated profile by the velocity of this source small
in the norms of the energy, with a constant that does not depend on the truncation radius?
(step 4 of the Euler outline, a part of the comparison of Part I, Section 6.4.9; questions
`bb-steps` and `bb-euler`)

## The idea

The coupling difference of the inner comparisons contains, beyond the lower order operator, the
transport `sourceAdvection Q ψ = (ũ·∇ω̄₀, ∂ₓ(ũ·∇θ̄₀), ∂ᵧ(ũ·∇θ̄₀))` of the truncated profile
`Q = (ω̄₀, θ̄₀)` by the strain-free planar velocity `ũ` of the half-plane stream `ψ = qP(f)` of an
`X₁` source `f`. In the coupling, `f = D₁ = Ω(ω₁) - ω₁` is the difference of the main source of
`ω₁` and `ω₁`, of size `δ + ν^{-γ}` in `X₁` (the field `source`, Part I (6.42)). So it is enough
to prove that the transport is `K M`-bounded in every `Xᵢ` for `‖f‖_{X₁} ≤ M`, with a constant
`K` that does not depend on `ν ≥ 2`, on `f` and on `M`
(`exists_isComponentBounded_sourceAdvection_of_isSource`).

On the open upper half-plane the components of the transport are sums of products of `ũ` or of
a derivative of `ũ` with a derivative of the profile:

`ũ₀ ∂ₓω̄₀ + ũ₁ ∂ᵧω̄₀`, `∂ₓũ₀ ∂ₓθ̄₀ + ũ₀ ∂ₓ²θ̄₀ + ∂ₓũ₁ ∂ᵧθ̄₀ + ũ₁ ∂ₓ∂ᵧθ̄₀`,
`∂ᵧũ₀ ∂ₓθ̄₀ + ũ₀ ∂ᵧ∂ₓθ̄₀ + ∂ᵧũ₁ ∂ᵧθ̄₀ + ũ₁ ∂ᵧ²θ̄₀`.

The cutoff `ζ = radialCutoff (1/2)`, equal to `1` for `|x| ≤ 1/2` and to `0` for `|x| ≥ 1`,
splits every component into two parts, which are bounded by different means:

* near the origin (`exists_isComponentBounded_sourceAdvection_near`) the weights of the norms
  are singular at the origin and at the axis `x₀ = 0`. The strain-free velocity has near bounds
  of order `5/2` and its gradient of order `3/2` (`exists_isNearBound_strainFreeVelocity`), and
  with the profile factors of `FrozenProfile.Spec.exists_isNearBound_factors` every product has
  order at least `5/2`. Every term vanishes on the axis, by the parity of `ũ₀` and of the
  profile. A function of order `5/2` that vanishes on the axis and outside the unit disc is
  bounded in every `Xᵢ` (`IsNearBound.isComponentBounded`);
* away from the origin (`exists_isComponentBounded_sourceAdvection_far`) the velocity does not
  decay: `|ũ₀| ≲ M x₀`, `|ũ₁| ≲ M x₁`, `|∇ũ| ≲ M` with the two-point bounds of the gradient
  (`exists_strainFreeVelocity_bounds`, `exists_strainFreeVelocity_holder`). The products are
  bounded because the derivatives of the truncated profile decay
  (`exists_hasPointBounds_truncatedProfile`), term by term through the far criteria:
  `isComponentBounded_far_smoothTerm` for the products of `ũ` with a derivative of the profile,
  `isComponentBounded_far_roughTerm` for the products of a derivative of `ũ`, which is only
  Hölder, with a first derivative of `θ̄₀`. Each term needs a factor that is small at the axis.
  It comes from `ũ₀`, from the vanishing of the profile factor at the foot `(0, x₁)`, or, for
  `∂ₓũ₁ ∂ᵧθ̄₀`, from the vanishing of `∂ₓũ₁ = ψ_xx` on the axis
  (`exists_abs_partialDeriv_strainFreeVelocity_v_le`).

At the comparison times of a bootstrap history `D₁` is an `X₁` source with
`M = K (δ + ν^{-γ})` (`exists_isSource_couplingSource`), which gives the bound of the term of
the coupling comparison (`exists_isComponentBounded_sourceAdvection`).

## Main results

The constants `K` and the thresholds `ν₁` exist and are not computed. `K` is chosen before `ν`,
`f` and `M` in the first two items, and `K`, `ν₁` before `ν`, `δ`, the history and the time in
the last two.

* `exists_isComponentBounded_sourceAdvection_of_isSource`: for `ν ≥ 2` and `‖f‖_{X₁} ≤ M`, the
  transport `sourceAdvection Q (qP f)` of the truncated profile is `K M`-bounded in every `Xᵢ`
  (all profiles with `P.Spec`, all truncation cutoffs, all `ν ≥ 2`, all `X₁` sources).
* `exists_isComponentBounded_sourceAdvection_near` and
  `exists_isComponentBounded_sourceAdvection_far`: the same bound for the parts `ζ T` and
  `(1 - ζ) T` of the transport `T` (the same scope).
* `exists_isSource_couplingSource`: `D₁ = Ω(ω₁) - ω₁` is an `X₁` source with the bound
  `K (δ + ν^{-γ})` (all profiles with `P.Spec`, all data and budgets with the bundle, all
  bootstrap histories at their comparison times, all `γ`).
* `exists_isComponentBounded_sourceAdvection`: the transport of the truncated profile by the
  strain-free velocity of the stream of `D₁` is `K (δ + ν^{-γ})`-bounded in every `Xᵢ` (the same
  scope).
* `IsSource.sourceAdvection_omega_eq`, `IsSource.sourceAdvection_eta_eq` and
  `IsSource.sourceAdvection_xi_eq`: the three formulas above at the points of the open upper
  half-plane (the first for all pairs `Q` and all streams; the two others for all `X₁` sources
  and all pairs with `Q₂` of class `C²` at the point).
* `transportTerm_eventuallyEq`: near a point of the open upper half-plane the transport term of
  a function is taken with its ordinary derivatives (all fields).
* `IsSource.strainFreeVelocity_u_axis`: `ũ₀ = 0` on the axis (all `X₁` sources).
* `truncatedProfile_partialDeriv_eventuallyEq`: near a point of the open upper half-plane with
  `|x| < ν` the first derivatives of the truncated profile are those of the profile (all
  profiles with `P.Spec`, all truncation cutoffs, all `ν > 0`).

## Relations

The transport `sourceAdvection` and the source `couplingSource` are definitions of
`CouplingTerms.lean`. The bounds of `ũ` are those of `CouplingSourceVelocity.lean`. The near
part uses the profile factors of `ResidualNearProfile.lean` and the criterion
`IsNearBound.isComponentBounded` of `NearBounds.lean`. The far part uses the two far criteria of
`ResidualFarCriteria.lean` and the bounds of the truncated profile
`exists_hasPointBounds_truncatedProfile`, `truncatedProfile_axis` and
`truncatedProfile_derivatives_eq_zero` of `ResidualFarTerms.lean`.
`exists_isSource_couplingSource` takes the norm bound from `exists_remainderComparisons`
(`InnerComparisons.lean`, the field `source`), the even extension of `ω₁` with its rescaled
stream from `SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`
(`FiniteRankVorticity.lean`), and the continuity and the oddness of the main source from
`continuous_mainSource` and `mainSource_coordinateReflection` (`Velocity/MainTerms.lean`).
`exists_isComponentBounded_sourceAdvection` is the corollary of
`exists_isComponentBounded_sourceAdvection_of_isSource` for the source `D₁`.

`CouplingEstimate.lean` uses `exists_isComponentBounded_sourceAdvection` as one of the four terms
of the field `coupling` of `InnerComparisons` (`exists_couplingComparison`).
`CouplingIdentity.lean` uses `exists_isSource_couplingSource` for the identity at the comparison
times (`exists_couplingDifference_eqOn`) and `transportTerm_eventuallyEq` in its pointwise
algebra. No other module uses the remaining results.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses of the two theorems at the comparison
times. The constants and the thresholds are not computed. The bound of the transport is proved
for `ν ≥ 2`. `exists_isComponentBounded_sourceAdvection` has no hypothesis on `χ`: a history with
a comparison time has a truncation cutoff, and without one the statement is empty.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.42), (6.59)-(6.62),
  Sections 6.4.4 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_congr_nhds)

open PDE (partialDeriv_const partialDeriv_mul)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The components of the transport -/

section Expansion

variable {f : ℝ^2 → ℝ} {M : ℝ}

namespace IsSource

/-- The strain-free velocity of an `X₁` source is differentiable on the open upper
half-plane. -/
theorem differentiableAt_strainFreeVelocity (h : IsSource f M) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) :
    DifferentiableAt ℝ (strainFreeVelocity (GreenFunction.quadrantPotential f) .u) y ∧
      DifferentiableAt ℝ (strainFreeVelocity (GreenFunction.quadrantPotential f) .v) y := by
  have hE := h.contDiffAt_strainFreeStream hy
  have h1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] (strainFreeStream f)) y :=
    (hE.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have h0 : DifferentiableAt ℝ (∂[(0 : Fin 2)] (strainFreeStream f)) y :=
    (hE.partialDeriv 0 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ⟨h1.neg.congr_of_eventuallyEq (h.strainFreeVelocity_u_eventuallyEq hy),
    h0.congr_of_eventuallyEq (h.strainFreeVelocity_v_eventuallyEq hy)⟩

/-- The transport term of a function at the points of the open upper half-plane, near which
it uses the ordinary derivatives. The definition `transportTerm` takes the derivatives within the
closed upper half-plane; near a point of the open upper half-plane they are the ordinary ones.
The formulas of this module and the pointwise algebra of `CouplingIdentity.lean` start from this
lemma. -/
theorem _root_.Euler.BoundaryBlowup.transportTerm_eventuallyEq (Uu Uv g : ℝ^2 → ℝ) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) :
    transportTerm Uu Uv g =ᶠ[𝓝 y] fun z ↦ Uu z * (∂[(0 : Fin 2)] g) z +
      Uv z * (∂[(1 : Fin 2)] g) z := by
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz
  simp only [transportTerm, PDE.partialDerivWithin_of_mem_nhds _ hH]

/-- **The vorticity component of the transport**: `ũ₀ ∂ₓω̄₀ + ũ₁ ∂ᵧω̄₀` on the open upper
half-plane. It holds for every pair `Q` and every stream `ψ`: it is `transportTerm_eventuallyEq`
at the point. -/
theorem sourceAdvection_omega_eq (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (ψ : ℝ^2 → ℝ) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) :
    (sourceAdvection Q ψ).omega y =
      strainFreeVelocity ψ .u y * (∂[(0 : Fin 2)] Q.1) y +
        strainFreeVelocity ψ .v y * (∂[(1 : Fin 2)] Q.1) y :=
  (transportTerm_eventuallyEq _ _ _ hy).self_of_nhds

/-- The coordinate derivative of temperature transport is the sum of four Leibniz terms. -/
theorem partialDeriv_temperatureTransport (h : IsSource f M) (j : Fin 2)
    (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (hQ : ContDiffAt ℝ 2 Q.2 y) :
    (∂[j] (transportTerm (strainFreeVelocity (GreenFunction.quadrantPotential f) .u)
      (strainFreeVelocity (GreenFunction.quadrantPotential f) .v) Q.2)) y =
      (∂[j] (strainFreeVelocity (GreenFunction.quadrantPotential f) .u)) y *
          (∂[(0 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .u y *
          (∂[j] (∂[(0 : Fin 2)] Q.2)) y +
        (∂[j] (strainFreeVelocity (GreenFunction.quadrantPotential f) .v)) y *
          (∂[(1 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .v y *
          (∂[j] (∂[(1 : Fin 2)] Q.2)) y := by
  obtain ⟨hU, hV⟩ := h.differentiableAt_strainFreeVelocity hy
  have hd : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] Q.2) y := fun k ↦
    (hQ.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [partialDeriv_congr_nhds j (transportTerm_eventuallyEq _ _ _ hy),
    partialDeriv_add (f := fun z ↦ strainFreeVelocity (GreenFunction.quadrantPotential f) .u z *
      (∂[(0 : Fin 2)] Q.2) z) (g := fun z ↦ strainFreeVelocity (GreenFunction.quadrantPotential f)
      .v z * (∂[(1 : Fin 2)] Q.2) z) (hU.mul (hd 0)) (hV.mul (hd 1)), partialDeriv_mul hU (hd 0),
    partialDeriv_mul hV (hd 1)]
  ring

/-- **The `η` component of the transport**: `∂ₓũ₀ ∂ₓθ̄₀ + ũ₀ ∂ₓ²θ̄₀ + ∂ₓũ₁ ∂ᵧθ̄₀ + ũ₁ ∂ₓ∂ᵧθ̄₀`
on the open upper half-plane, for the stream of an `X₁` source and a pair `Q` whose second
component is `C²` at the point. The near and the far bounds of the transport are bounds of these
four products. Proof: near the point the transport term is `ũ₀ ∂ₓQ₂ + ũ₁ ∂ᵧQ₂` with ordinary
derivatives, and the Leibniz rule applies because `ũ` is differentiable there. -/
theorem sourceAdvection_eta_eq (h : IsSource f M) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (hQ : ContDiffAt ℝ 2 Q.2 y) :
    (sourceAdvection Q (GreenFunction.quadrantPotential f)).eta y =
      (∂[(0 : Fin 2)] (strainFreeVelocity (GreenFunction.quadrantPotential f) .u)) y *
          (∂[(0 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .u y *
          (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] Q.2)) y +
        (∂[(0 : Fin 2)] (strainFreeVelocity (GreenFunction.quadrantPotential f) .v)) y *
          (∂[(1 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .v y *
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Q.2)) y :=
  h.partialDeriv_temperatureTransport 0 Q hy hQ

/-- **The `ξ` component of the transport**: `∂ᵧũ₀ ∂ₓθ̄₀ + ũ₀ ∂ᵧ∂ₓθ̄₀ + ∂ᵧũ₁ ∂ᵧθ̄₀ + ũ₁ ∂ᵧ²θ̄₀`
on the open upper half-plane, under the hypotheses of the `η` component. Proof: as for the `η`
component, with the derivative in `y`. -/
theorem sourceAdvection_xi_eq (h : IsSource f M) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (hQ : ContDiffAt ℝ 2 Q.2 y) :
    (sourceAdvection Q (GreenFunction.quadrantPotential f)).xi y =
      (∂[(1 : Fin 2)] (strainFreeVelocity (GreenFunction.quadrantPotential f) .u)) y *
          (∂[(0 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .u y *
          (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] Q.2)) y +
        (∂[(1 : Fin 2)] (strainFreeVelocity (GreenFunction.quadrantPotential f) .v)) y *
          (∂[(1 : Fin 2)] Q.2) y +
        strainFreeVelocity (GreenFunction.quadrantPotential f) .v y *
          (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] Q.2)) y :=
  h.partialDeriv_temperatureTransport 1 Q hy hQ

/-- **The horizontal strain-free velocity vanishes on the axis**: `ũ₀ = -ψ_y + m x₀`, and `ψ_y`
is odd in `x₀`. The near part of the transport uses it: on the axis the terms with the factor
`ũ₀` vanish. -/
theorem strainFreeVelocity_u_axis (h : IsSource f M) {p : ℝ^2} (hp0 : p 0 = 0)
    (hp1 : 0 < p 1) : strainFreeVelocity (GreenFunction.quadrantPotential f) .u p = 0 := by
  have hs := h.isHalfPlaneStream
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show p ∈ upperHalfPlane from hp1)
  have hodd := hs.odd
  have hd : (∂[(1 : Fin 2)] (GreenFunction.quadrantPotential f)) p = 0 :=
    hodd.partialDeriv_one_axis (fun y hy ↦ (hs.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).differentiableAt (by norm_num))
      hp1 hp0
  simp only [strainFreeVelocity, PDE.partialDerivWithin_of_mem_nhds _ hH, hd, hp0]
  ring

end IsSource

end Expansion

/-! ### Near the origin -/

section Near

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- Inside `|x| < ν` the derivatives of the truncated profile are those of the profile. -/
theorem truncatedProfile_partialDeriv_eventuallyEq (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {ν : ℝ} (hν : 0 < ν) {y : ℝ^2} (hy : y ∈ upperHalfPlane) (hyν : ‖y‖ < ν) (k : Fin 2) :
    ∂[k] (truncatedProfile P χ ν).1 =ᶠ[𝓝 y] ∂[k] P.vorticity ∧
      ∂[k] (truncatedProfile P χ ν).2 =ᶠ[𝓝 y] ∂[k] P.temperature := by
  have hU : Metric.ball (0 : ℝ^2) ν ∩ upperHalfPlane ∈ 𝓝 y :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hyν))
      (isOpen_upperHalfPlane.mem_nhds hy)
  have h1 : (truncatedProfile P χ ν).1 =ᶠ[𝓝 y] P.vorticity :=
    Filter.mem_of_superset hU fun z hz ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hz.1).le
  have h2 : (truncatedProfile P χ ν).2 =ᶠ[𝓝 y]
      fun z ↦ truncationLevel P ν + P.temperature z :=
    Filter.mem_of_superset hU fun z hz ↦
      truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hz.1).le
  refine ⟨h1.partialDeriv k, (h2.partialDeriv k).trans ?_⟩
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz
  have hn := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz
  have hθ : DifferentiableAt ℝ P.temperature z :=
    (hP.temperature_regular.contDiffOn.contDiffAt hn).differentiableAt (by norm_num)
  rw [partialDeriv_add (differentiableAt_const _) hθ, partialDeriv_const, zero_add]

/-- **The transport near the origin**: for `ν ≥ 2` and an `X₁` source with `‖f‖_{X₁} ≤ M`, the
localized transport `ζ (sourceAdvection Q ψ)ᵢ`, `ζ = radialCutoff (1/2)`, is `K M`-bounded in every
`Xᵢ`: its components are sums of products of orders at least `5/2`, vanishing on the axis. The
constant `K` does not depend on `ν`, `f` and `M`. This is the near half of
`exists_isComponentBounded_sourceAdvection_of_isSource`. Proof: for `|x| ≤ 3/2 < ν` the truncated
profile has the derivatives of the profile. The near bounds of `ũ` (order `5/2`), of its gradient
(order `3/2`) and of the profile factors multiply to order at least `5/2` in each of the ten
products. On the axis every product has a factor that vanishes. Then
`IsNearBound.isComponentBounded` gives the bound in `Xᵢ`. -/
theorem exists_isComponentBounded_sourceAdvection_near (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν : ℝ⦄ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, 2 ≤ ν → IsSource f M → ∀ i,
      IsComponentBounded ν i (fun x ↦ radialCutoff (1 / 2) x *
        (sourceAdvection (truncatedProfile P χ ν)
          (GreenFunction.quadrantPotential f)).component i x) (K * M) := by
  -- the near bounds of the velocity, of the profile factors and of the cutoff `ζ`
  obtain ⟨Ku, hKu, hu⟩ := exists_isNearBound_strainFreeVelocity
  obtain ⟨Cf, hCf, fωx, fωy, fθx, fθxx, fθy, fθxy, fθyx, fθyy⟩ := hP.exists_isNearBound_factors
  obtain ⟨Cζ, hζ⟩ := exists_isNearBound_radialCutoff
  have hCζ := hζ.nonneg
  set G := ∑ j : Fin 3, holderGapBound j with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ ↦ holderGapBound_nonneg j
  set K := (12 + 7000 * G) * (2 * (4 * (27 * Ku * Cf)) * Cζ) with hK
  refine ⟨K, by positivity, fun ν f M hν h i ↦ ?_⟩
  have hM := h.nonneg
  have hν0 : 0 < ν := by linarith
  obtain ⟨u0, u1, du⟩ := hu h
  set A := Ku * M with hA
  have hA0 : 0 ≤ A := by positivity
  -- products of two factors with orders summing to `5/2` or `7/2`
  have prod : ∀ {p q : ℝ} {F H : ℝ^2 → ℝ} {B₁ B₂ : ℝ}, IsNearBound p B₁ F →
      IsNearBound q B₂ H → -(1 / 2) ≤ q → q ≤ 5 / 2 → 5 / 2 ≤ p + q + 1 / 2 →
      p + q + 1 / 2 ≤ 7 / 2 → IsNearBound (5 / 2) (27 * B₁ * B₂) fun x ↦ F x * H x := by
    intro p q F H B₁ B₂ hF hH hq hq3 hr hr7
    have h' := (hF.mul_of_order_le hH hq hq3 rfl).of_le_order hr
    refine h'.mono ?_
    have h3 : (3 : ℝ) ^ (p + q + 1 / 2 - 5 / 2) ≤ 3 := by
      calc (3 : ℝ) ^ (p + q + 1 / 2 - 5 / 2) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have := mul_nonneg hF.nonneg hH.nonneg
    nlinarith
  set Q := truncatedProfile P χ ν with hQ
  set U := strainFreeVelocity (GreenFunction.quadrantPotential f) .u with hUdef
  set V := strainFreeVelocity (GreenFunction.quadrantPotential f) .v with hVdef
  -- the components on the near region, with the profile in place of the truncated profile
  have hreg : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 3 / 2 → ‖y‖ < ν := fun y _ hy ↦ by linarith
  have hQ2 : ∀ y : ℝ^2, 0 < y 1 → ContDiffAt ℝ 2 Q.2 y := fun y hy ↦
    ((contDiffOn_truncatedProfile_snd hP hχ hν0).contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  have hform : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).omega y =
        U y * (∂[(0 : Fin 2)] P.vorticity) y + V y * (∂[(1 : Fin 2)] P.vorticity) y ∧
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).eta y =
        (∂[(0 : Fin 2)] U) y * (∂[(0 : Fin 2)] P.temperature) y +
          U y * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) y +
          (∂[(0 : Fin 2)] V) y * (∂[(1 : Fin 2)] P.temperature) y +
          V y * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) y ∧
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).xi y =
        (∂[(1 : Fin 2)] U) y * (∂[(0 : Fin 2)] P.temperature) y +
          U y * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) y +
          (∂[(1 : Fin 2)] V) y * (∂[(1 : Fin 2)] P.temperature) y +
          V y * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) y := by
    intro y hy1 hy3
    have hy : y ∈ upperHalfPlane := hy1
    have e := fun k ↦ truncatedProfile_partialDeriv_eventuallyEq hP hχ hν0 hy (hreg y hy1 hy3) k
    refine ⟨?_, ?_, ?_⟩
    · rw [IsSource.sourceAdvection_omega_eq Q _ hy, (e 0).1.self_of_nhds, (e 1).1.self_of_nhds]
    · rw [h.sourceAdvection_eta_eq Q hy (hQ2 y hy1), (e 0).2.self_of_nhds, (e 1).2.self_of_nhds,
        partialDeriv_congr_nhds 0 (e 0).2, partialDeriv_congr_nhds 0 (e 1).2]
    · rw [h.sourceAdvection_xi_eq Q hy (hQ2 y hy1), (e 0).2.self_of_nhds, (e 1).2.self_of_nhds,
        partialDeriv_congr_nhds 1 (e 0).2, partialDeriv_congr_nhds 1 (e 1).2]
  -- the near bounds of the components
  have hcomp : IsNearBound (5 / 2) (4 * (27 * A * Cf))
      ((sourceAdvection Q (GreenFunction.quadrantPotential f)).component i) := by
    -- the ten products of the three formulas, each of order `5/2` or `7/2`
    have t1 := prod u0 fωx le_rfl (by norm_num) (by norm_num) (by norm_num)
    have t2 := prod u1 fωy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 := prod (du 0).1 fθx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 := prod u0 fθxx le_rfl (by norm_num) (by norm_num) (by norm_num)
    have t5 := prod (du 0).2 fθy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 := prod u1 fθxy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 := prod (du 1).1 fθx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 := prod u0 fθyx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 := prod (du 1).2 fθy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 := prod u1 fθyy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hB : 0 ≤ 27 * A * Cf := by positivity
    fin_cases i
    · refine ((t1.add t2).mono (by linarith)).congr_near fun y _ hy1 hy3 ↦ ?_
      exact ((hform y hy1 hy3).1).symm
    · refine ((((t3.add t4).add t5).add t6).mono (by linarith)).congr_near
        fun y _ hy1 hy3 ↦ ?_
      exact ((hform y hy1 hy3).2.1).symm
    · refine ((((t7.add t8).add t9).add t10).mono (by linarith)).congr_near
        fun y _ hy1 hy3 ↦ ?_
      exact ((hform y hy1 hy3).2.2).symm
  -- the localization and the criterion
  have hz : IsNearBound (5 / 2) (2 * (4 * (27 * A * Cf)) * Cζ) fun x ↦ radialCutoff (1 / 2) x *
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).component i x :=
    (hcomp.mul_bounded hζ).congr fun x _ _ ↦ mul_comm _ _
  have h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → radialCutoff (1 / 2) x *
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).component i x = 0 := fun x hx ↦ by
    rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num) (by linarith),
      zero_mul]
  -- on the axis every product has a factor that vanishes: `ũ₀`, `∂ᵧω̄₀`, `∂ₓθ̄₀`, `∂ₓ∂ᵧθ̄₀`,
  -- and `∂ᵧθ̄₀`, `∂ᵧ²θ̄₀` because `x₁ < ν`
  have haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → radialCutoff (1 / 2) x *
      (sourceAdvection Q (GreenFunction.quadrantPotential f)).component i x = 0 := by
    intro x hx0 hx1
    rcases le_or_gt 1 ‖x‖ with hx | hx
    · exact h0 x hx
    have hxH : x ∈ upperHalfPlane := hx1
    have hx1ν : x 1 < ν := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs, abs_of_pos hx1] at this
      linarith
    obtain ⟨-, a1, a2, a3, a4⟩ := truncatedProfile_axis hP hχ hν0 hx0 hx1
    obtain ⟨a5, a6⟩ := a4 hx1ν
    have hU0 : U x = 0 := h.strainFreeVelocity_u_axis hx0 hx1
    have hc : (sourceAdvection Q (GreenFunction.quadrantPotential f)).component i x = 0 := by
      fin_cases i
      · change (sourceAdvection Q _).omega x = 0
        rw [IsSource.sourceAdvection_omega_eq Q _ hxH]
        rw [← hUdef, ← hVdef, hU0, a1]; ring
      · change (sourceAdvection Q _).eta x = 0
        rw [h.sourceAdvection_eta_eq Q hxH (hQ2 x hx1)]
        rw [← hUdef, ← hVdef, hU0, a2, a3, a5]; ring
      · change (sourceAdvection Q _).xi x = 0
        rw [h.sourceAdvection_xi_eq Q hxH (hQ2 x hx1)]
        rw [← hUdef, ← hVdef, hU0, a2, a5, a6]; ring
    rw [hc, mul_zero]
  refine (hz.isComponentBounded h0 haxis hν i).mono ?_
  have hGi : holderGapBound i ≤ G :=
    Finset.single_le_sum (fun j _ ↦ holderGapBound_nonneg j) (Finset.mem_univ i)
  have hp : 0 ≤ 2 * (4 * (27 * A * Cf)) * Cζ := by positivity
  calc (12 + 7000 * holderGapBound i) * (2 * (4 * (27 * A * Cf)) * Cζ) ≤
      (12 + 7000 * G) * (2 * (4 * (27 * A * Cf)) * Cζ) := by gcongr
    _ = K * M := by rw [hK, hA]; ring

end Near

/-! ### Away from the origin -/

section Far

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The transport away from the origin**: for `ν ≥ 2` and an `X₁` source with `‖f‖_{X₁} ≤ M`,
the part `(1 - ζ) (sourceAdvection Q ψ)ᵢ` is `K M`-bounded in every `Xᵢ`, term by term: the
products of `ũ` with the first derivatives of `ω̄₀` and with the second derivatives of `θ̄₀` by
`isComponentBounded_far_smoothTerm`, those of `∇ũ` with the first derivatives of `θ̄₀` by
`isComponentBounded_far_roughTerm`. The constant `K` does not depend on `ν`, `f` and `M`. This is
the far half of `exists_isComponentBounded_sourceAdvection_of_isSource`. Proof: `ũ` has the point
bounds `(2 K_b M ⟨x⟩, 2 K_b M)` and its gradient is bounded by `K_e M` with the two-point bounds.
The derivatives of the truncated profile decay like `⟨x⟩^{-4/3}` (`∇ω̄₀`), `⟨x⟩^{-2/3}` (`∇θ̄₀`)
and `⟨x⟩^{-5/3}` (`∇²θ̄₀`), uniformly in `ν`, and vanish beyond `2ν`. The factor at the axis of
each term comes from `ũ₀`, from the vanishing of the profile factor at the foot, or from the axis
bound of `∂ₓũ₁`. -/
theorem exists_isComponentBounded_sourceAdvection_far (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν : ℝ⦄ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, 2 ≤ ν → IsSource f M → ∀ i,
      IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (sourceAdvection (truncatedProfile P χ ν)
          (GreenFunction.quadrantPotential f)).component i x) (K * M) := by
  -- the inputs: the cutoff `1 - ζ`, the truncated profile and the three bounds of `ũ`
  obtain ⟨B, hB, hη, hη0⟩ := exists_hasPointBounds_one_sub_radialCutoff
  obtain ⟨Ct, hCt, hT⟩ := exists_hasPointBounds_truncatedProfile hP hχ
  obtain ⟨Kb, hKb, hb⟩ := exists_strainFreeVelocity_bounds
  obtain ⟨Kh, hKh, hhol⟩ := exists_strainFreeVelocity_holder
  obtain ⟨Kf, hKf, hfoot⟩ := exists_abs_partialDeriv_strainFreeVelocity_v_le
  set Gm := ∑ j : Fin 3, holderGapBound j with hGm
  have hGm : 0 ≤ Gm := Finset.sum_nonneg fun j _ ↦ holderGapBound_nonneg j
  have hGi : ∀ j : Fin 3, holderGapBound j ≤ Gm := fun j ↦
    Finset.single_le_sum (fun j _ ↦ holderGapBound_nonneg j) (Finset.mem_univ j)
  set Ke := Kb + Kh + Kf with hKe
  set KS := (48 + 576 * Gm) * (8 * (2 + B) * (2 * Kb) * Ct) with hKS
  set KR := 48 * (8 * Ke * Ct) + Gm * (6000 * Ke * (100000000 * (1 + B) * Ct)) with hKR
  have hKS0 : 0 ≤ KS := by positivity
  have hKR0 : 0 ≤ KR := by positivity
  refine ⟨4 * (KS + KR), by positivity, fun ν f M hν h i ↦ ?_⟩
  have hM := h.nonneg
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  set Q := truncatedProfile P χ ν with hQ
  set U := strainFreeVelocity (GreenFunction.quadrantPotential f) .u with hUdef
  set V := strainFreeVelocity (GreenFunction.quadrantPotential f) .v with hVdef
  have hQ2 : ∀ y : ℝ^2, 0 < y 1 → ContDiffAt ℝ 2 Q.2 y := fun y hy ↦
    ((contDiffOn_truncatedProfile_snd hP hχ hν0).contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  have hnorm : ∀ x : ℝ^2, ∀ j : Fin 2, |x j| ≤ ‖x‖ := fun x j ↦ by
    simpa using PiLp.norm_apply_le x j
  -- the point bounds of `ũ`
  have hvel : ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      PDE.HasPointBounds U x (2 * Kb * M * (1 + ‖x‖) ^ (1 : ℝ))
        (2 * Kb * M * (1 + ‖x‖) ^ ((1 : ℝ) - 1)) ∧
      PDE.HasPointBounds V x (2 * Kb * M * (1 + ‖x‖) ^ (1 : ℝ))
        (2 * Kb * M * (1 + ‖x‖) ^ ((1 : ℝ) - 1)) := by
    intro x hx _
    obtain ⟨hu, hv, hd⟩ := hb h x hx.2
    obtain ⟨dU, dV⟩ := h.differentiableAt_strainFreeVelocity (show x ∈ upperHalfPlane from hx.2)
    have ht : 0 ≤ ‖x‖ := norm_nonneg x
    rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    refine ⟨⟨dU, hu.trans ?_, (norm_fderiv_le_abs_add_abs _ x).trans ?_⟩,
      ⟨dV, hv.trans ?_, (norm_fderiv_le_abs_add_abs _ x).trans ?_⟩⟩
    · have := hnorm x 0
      nlinarith [mul_nonneg hKb hM]
    · linarith [(hd 0).2.2.1, (hd 1).2.2.1]
    · have := hnorm x 1
      have : x 1 ≤ |x 1| := le_abs_self _
      nlinarith [mul_nonneg hKb hM]
    · linarith [(hd 0).2.2.2, (hd 1).2.2.2]
  -- the smooth terms
  have sm : ∀ (j : Fin 3) {v g : ℝ^2 → ℝ} {a : ℝ},
      (∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
        PDE.HasPointBounds v x (2 * Kb * M * (1 + ‖x‖) ^ (1 : ℝ))
          (2 * Kb * M * (1 + ‖x‖) ^ ((1 : ℝ) - 1))) → -2 ≤ a → 1 + a ≤ -envelopeExponent j →
      (∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (Ct * (1 + ‖x‖) ^ a)
        (Ct * (1 + ‖x‖) ^ (a - 1))) → (∀ x : ℝ^2, 2 * ν < ‖x‖ → g =ᶠ[𝓝 x] fun _ ↦ 0) →
      (∀ x ∈ quadrant, (j ≠ 2 ∨ ‖x‖ < ν / 2) → 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 * ν →
        |v x| ≤ 2 * Kb * M * x 0 * (1 + ‖x‖) ^ ((1 : ℝ) - 1) ∨
          g (EuclideanSpace.single 1 (x 1)) = 0) →
      IsComponentBounded ν j (fun y ↦ (1 - radialCutoff (1 / 2) y) * (v y * g y)) (KS * M) := by
    intro j v g a hv ha hpa hg hg0 hax
    refine (isComponentBounded_far_smoothTerm hν j hB hη hη0 (by positivity) hCt zero_le_one
      ha hpa hv hg hg0 hax).mono ?_
    have := hGi j
    rw [hKS]
    have h1 : 0 ≤ 8 * (2 + B) * (2 * Kb * M) * Ct := by positivity
    calc (48 + 576 * holderGapBound j) * (8 * (2 + B) * (2 * Kb * M) * Ct) ≤
        (48 + 576 * Gm) * (8 * (2 + B) * (2 * Kb * M) * Ct) := by gcongr
      _ = _ := by ring
  -- the rough terms
  set ε := Ke * M with hε
  have hε0 : 0 ≤ ε := by positivity
  have ro : ∀ (j : Fin 3) {D g : ℝ^2 → ℝ}, (∀ x ∈ quadrant, |D x| ≤ ε) →
      (∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * D x - holderWeight 0 z * D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ)) →
      (∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
        |D x - D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ)) →
      (∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (Ct * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
        (Ct * (1 + ‖x‖) ^ (-(2 / 3) - 1 : ℝ))) → (∀ x : ℝ^2, 2 * ν < ‖x‖ → g x = 0) →
      (∀ x ∈ quadrant, (j ≠ 2 ∨ ‖x‖ < ν / 2) → 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 * ν →
        |D x| ≤ ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) ∨
          g (EuclideanSpace.single 1 (x 1)) = 0) →
      IsComponentBounded ν j (fun y ↦ (1 - radialCutoff (1 / 2) y) * (D y * g y)) (KR * M) := by
    intro j D g hD hfar hnear hg hg0 hax
    refine (isComponentBounded_far_roughTerm hν j hB hη hη0 hε0 hCt (by norm_num) le_rfl
      (fun x hx _ ↦ hD x hx) (fun x hx z hz h1 h2 _ _ ↦ hfar x hx z hz h1 h2) hnear hg hg0
      hax).mono ?_
    have := hGi j
    rw [hKR, hε]
    have h1 : 0 ≤ 6000 * (Ke * M) * (100000000 * (1 + B) * Ct) := by positivity
    calc 48 * (8 * (Ke * M) * Ct) + holderGapBound j * (6000 * (Ke * M) *
          (100000000 * (1 + B) * Ct)) ≤ 48 * (8 * (Ke * M) * Ct) + Gm * (6000 * (Ke * M) *
          (100000000 * (1 + B) * Ct)) := by gcongr
      _ = _ := by ring
  -- the derivative data of `ũ`
  have hDu : ∀ (w : VelocityComponent), (w = .u ∨ w = .v) → ∀ k : Fin 2,
      (∀ x ∈ quadrant, |(∂[k] (strainFreeVelocity (GreenFunction.quadrantPotential f) w)) x| ≤ ε) ∧
      (∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * (∂[k] (strainFreeVelocity (GreenFunction.quadrantPotential f) w)) x -
          holderWeight 0 z * (∂[k] (strainFreeVelocity (GreenFunction.quadrantPotential f) w)) z| ≤
          ε * ‖x - z‖ ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
        |(∂[k] (strainFreeVelocity (GreenFunction.quadrantPotential f) w)) x -
          (∂[k] (strainFreeVelocity (GreenFunction.quadrantPotential f) w)) z| ≤
          ε * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
    intro w hw k
    have hKbe : Kb * M ≤ ε := by rw [hε, hKe]; nlinarith [mul_nonneg hKh hM, mul_nonneg hKf hM]
    have hKhe : Kh * M ≤ ε := by rw [hε, hKe]; nlinarith [mul_nonneg hKb hM, mul_nonneg hKf hM]
    refine ⟨fun x hx ↦ ?_, fun x hx z hz h1 h2 ↦ ?_, fun x hx z hz h1 h2 ↦ ?_⟩
    · rcases hw with rfl | rfl
      · exact ((hb h x hx.2).2.2 k).2.2.1.trans hKbe
      · exact ((hb h x hx.2).2.2 k).2.2.2.trans hKbe
    · exact ((hhol h w hw k x z hx.2 hz.2).2 h1 h2).trans
        (mul_le_mul_of_nonneg_right hKhe (by positivity))
    · exact ((hhol h w hw k x z hx.2 hz.2).1 h1 h2).trans
        (mul_le_mul_of_nonneg_right hKhe (by positivity))
  -- the derivatives of the truncated profile
  have hz := fun x hx ↦ truncatedProfile_derivatives_eq_zero (P := P) hχ hν0 x hx
  have hax := fun (x : ℝ^2) (hx : x ∈ quadrant) ↦ truncatedProfile_axis hP hχ hν0
    (p := EuclideanSpace.single 1 (x 1)) (by simp) (by simpa using hx.2)
  have hsx : ∀ x : ℝ^2, (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 = x 1 := fun x ↦ by simp
  have hxν : ∀ x ∈ quadrant, ‖x‖ < ν / 2 → (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 < ν :=
    fun x _ hx ↦ by
      rw [hsx]
      have := (le_abs_self (x 1)).trans (hnorm x 1)
      linarith
  -- the horizontal velocity has the factor `x₀` at the axis: `|ũ₀| ≤ 2 K_b M x₀`
  have hUax : ∀ x ∈ quadrant, |U x| ≤ 2 * Kb * M * x 0 * (1 + ‖x‖) ^ ((1 : ℝ) - 1) := by
    intro x hx
    rw [sub_self, Real.rpow_zero, mul_one]
    have := (hb h x hx.2).1
    rw [abs_of_pos hx.1] at this
    nlinarith [mul_nonneg (mul_nonneg hKb hM) hx.1.le]
  have hU := fun x hx hxR ↦ (hvel x hx hxR).1
  have hV := fun x hx hxR ↦ (hvel x hx hxR).2
  -- the components
  fin_cases i
  -- `ω`: `ũ₀ ∂ₓω̄₀ + ũ₁ ∂ᵧω̄₀`, two smooth terms; at the axis `ũ₀` is small and `∂ᵧω̄₀` vanishes
  · have t1 := sm 0 hU (a := -(4 / 3)) (by norm_num) (by norm_num [envelopeExponent])
      (fun x hx ↦ by
        rw [show (-(4 / 3) : ℝ) - 1 = -(7 / 3) by norm_num]; exact (hT ν hν1 x hx).2.1 0)
      (fun x hx ↦ (hz x hx).2.1 0) (fun x hx _ _ _ ↦ Or.inl (hUax x hx))
    have t2 := sm 0 hV (a := -(4 / 3)) (by norm_num) (by norm_num [envelopeExponent])
      (fun x hx ↦ by
        rw [show (-(4 / 3) : ℝ) - 1 = -(7 / 3) by norm_num]; exact (hT ν hν1 x hx).2.1 1)
      (fun x hx ↦ (hz x hx).2.1 1) (fun x hx _ _ _ ↦ Or.inr (hax x hx).2.1)
    refine ((t1.add t2).congr fun x hx ↦ ?_).mono (by nlinarith)
    change _ = (1 - radialCutoff (1 / 2) x) * (sourceAdvection Q _).omega x
    rw [IsSource.sourceAdvection_omega_eq Q _ (show x ∈ upperHalfPlane from hx.2)]
    ring
  -- `η`: `∂ₓũ₀ ∂ₓθ̄₀ + ũ₀ ∂ₓ²θ̄₀ + ∂ₓũ₁ ∂ᵧθ̄₀ + ũ₁ ∂ₓ∂ᵧθ̄₀`; the third term uses the axis bound
  -- of `∂ₓũ₁`
  · obtain ⟨u1, u2, u3⟩ := hDu .u (Or.inl rfl) 0
    obtain ⟨v1, v2, v3⟩ := hDu .v (Or.inr rfl) 0
    have hg1 : ∀ k : Fin 2, ∀ x ∈ upperHalfPlane, PDE.HasPointBounds (∂[k] Q.2) x
        (Ct * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (Ct * (1 + ‖x‖) ^ (-(2 / 3) - 1 : ℝ)) := by
      intro k x hx
      rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]; exact (hT ν hν1 x hx).2.2.1 k
    have hg2 : ∀ k l : Fin 2, ∀ x ∈ upperHalfPlane, PDE.HasPointBounds (∂[l] (∂[k] Q.2)) x
        (Ct * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (Ct * (1 + ‖x‖) ^ (-(5 / 3) - 1 : ℝ)) := by
      intro k l x hx
      rw [show (-(5 / 3) : ℝ) - 1 = -(8 / 3) by norm_num]; exact (hT ν hν1 x hx).2.2.2 k l
    have t3 := ro 1 u1 u2 u3 (hg1 0) (fun x hx ↦ ((hz x hx).2.2.1 0).self_of_nhds)
      (fun x hx _ _ _ ↦ Or.inr (hax x hx).2.2.1)
    have t4 := sm 1 hU (a := -(5 / 3)) (by norm_num)
      (by norm_num [envelopeExponent, growExponent]) (hg2 0 0)
      (fun x hx ↦ (hz x hx).2.2.2 0 0) (fun x hx _ _ _ ↦ Or.inl (hUax x hx))
    have t5 := ro 1 v1 v2 v3 (hg1 1) (fun x hx ↦ ((hz x hx).2.2.1 1).self_of_nhds)
      (fun x hx _ _ _ ↦ Or.inl ((hfoot h x hx).trans (by
        have : Kf * M ≤ ε := by rw [hε, hKe]; nlinarith [mul_nonneg hKb hM, mul_nonneg hKh hM]
        have hp : 0 ≤ x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by
          have := hx.1; positivity
        nlinarith)))
    have t6 := sm 1 hV (a := -(5 / 3)) (by norm_num)
      (by norm_num [envelopeExponent, growExponent]) (hg2 1 0)
      (fun x hx ↦ (hz x hx).2.2.2 1 0) (fun x hx _ _ _ ↦ Or.inr (hax x hx).2.2.2.1)
    refine ((((t3.add t4).add t5).add t6).congr fun x hx ↦ ?_).mono (by nlinarith)
    change _ = (1 - radialCutoff (1 / 2) x) * (sourceAdvection Q _).eta x
    rw [h.sourceAdvection_eta_eq Q (show x ∈ upperHalfPlane from hx.2) (hQ2 x hx.2)]
    ring
  -- `ξ`: the same four terms with `∂ᵧ`; the weights of `ξ` need the factor at the axis only for
  -- `|x| < ν/2`, where `∂ᵧθ̄₀` and `∂ᵧ²θ̄₀` vanish at the foot
  · obtain ⟨u1, u2, u3⟩ := hDu .u (Or.inl rfl) 1
    obtain ⟨v1, v2, v3⟩ := hDu .v (Or.inr rfl) 1
    have hg1 : ∀ k : Fin 2, ∀ x ∈ upperHalfPlane, PDE.HasPointBounds (∂[k] Q.2) x
        (Ct * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (Ct * (1 + ‖x‖) ^ (-(2 / 3) - 1 : ℝ)) := by
      intro k x hx
      rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]; exact (hT ν hν1 x hx).2.2.1 k
    have hg2 : ∀ k l : Fin 2, ∀ x ∈ upperHalfPlane, PDE.HasPointBounds (∂[l] (∂[k] Q.2)) x
        (Ct * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (Ct * (1 + ‖x‖) ^ (-(5 / 3) - 1 : ℝ)) := by
      intro k l x hx
      rw [show (-(5 / 3) : ℝ) - 1 = -(8 / 3) by norm_num]; exact (hT ν hν1 x hx).2.2.2 k l
    have hj2 : ∀ x ∈ quadrant, ((2 : Fin 3) ≠ 2 ∨ ‖x‖ < ν / 2) → ‖x‖ < ν / 2 :=
      fun _ _ hj ↦ hj.resolve_left (by decide)
    have t7 := ro 2 u1 u2 u3 (hg1 0) (fun x hx ↦ ((hz x hx).2.2.1 0).self_of_nhds)
      (fun x hx _ _ _ ↦ Or.inr (hax x hx).2.2.1)
    have t8 := sm 2 hU (a := -(5 / 3)) (by norm_num)
      (by norm_num [envelopeExponent, growExponent]) (hg2 0 1)
      (fun x hx ↦ (hz x hx).2.2.2 0 1) (fun x hx _ _ _ ↦ Or.inl (hUax x hx))
    have t9 := ro 2 v1 v2 v3 (hg1 1) (fun x hx ↦ ((hz x hx).2.2.1 1).self_of_nhds)
      (fun x hx hj _ _ ↦ Or.inr ((hax x hx).2.2.2.2 (hxν x hx (hj2 x hx hj))).1)
    have t10 := sm 2 hV (a := -(5 / 3)) (by norm_num)
      (by norm_num [envelopeExponent, growExponent]) (hg2 1 1)
      (fun x hx ↦ (hz x hx).2.2.2 1 1)
      (fun x hx hj _ _ ↦ Or.inr ((hax x hx).2.2.2.2 (hxν x hx (hj2 x hx hj))).2)
    refine ((((t7.add t8).add t9).add t10).congr fun x hx ↦ ?_).mono (by nlinarith)
    change _ = (1 - radialCutoff (1 / 2) x) * (sourceAdvection Q _).xi x
    rw [h.sourceAdvection_xi_eq Q (show x ∈ upperHalfPlane from hx.2) (hQ2 x hx.2)]
    ring

end Far

/-! ### The transport in the norms `Xᵢ` -/

section Bound

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}

local notation "𝐑" => PDE.Common.coordinateReflection

/-- **The transport of the truncated profile by the strain-free velocity of an `X₁` source**:
for `ν ≥ 2` and `‖f‖_{X₁} ≤ M`, `sourceAdvection Q (qP f)` is `K M`-bounded in every `Xᵢ`. The
constant `K` is chosen before `ν`, `f` and `M`, so a source that is small in `X₁` gives a
transport that is small in every `Xᵢ`; this is how the smallness of `Ω(ω₁) - ω₁` enters the
coupling comparison. Proof: the sum of the near part and of the far part, `ζ T + (1 - ζ) T = T`,
with `K = K_n + K_f`. -/
theorem exists_isComponentBounded_sourceAdvection_of_isSource (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν : ℝ⦄ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, 2 ≤ ν → IsSource f M → ∀ i,
      IsComponentBounded ν i ((sourceAdvection (truncatedProfile P χ ν)
        (GreenFunction.quadrantPotential f)).component i) (K * M) := by
  obtain ⟨Kn, hKn, hn⟩ := exists_isComponentBounded_sourceAdvection_near hP hχ
  obtain ⟨Kf, hKf, hf⟩ := exists_isComponentBounded_sourceAdvection_far hP hχ
  refine ⟨Kn + Kf, by positivity, fun ν f M hν h i ↦ ?_⟩
  refine ((hn hν h i).add (hf hν h i)).congr (fun x _ ↦ ?_) |>.mono (by ring_nf; rfl)
  ring

/-- **The difference of the main source and the vorticity of `W₁` is an `X₁` source** of size
`K (δ + ν^{-γ})` at the comparison times (the field `source`, with the continuity and the oddness of
`Ω(ω₁) - ω₁` from those of the even extension of `ω₁` and of its main source). The constants `K`
and `ν₁` are chosen before `ν`, `δ`, the history and the time, for every `γ`. The bound of the
transport `exists_isComponentBounded_sourceAdvection` and the identity
`exists_couplingDifference_eqOn` use this theorem as their hypothesis `IsSource` on `Ω(ω₁) - ω₁`.
Proof: the norm bound is `exists_remainderComparisons`. On the closed upper half-plane the source
of `ω₁` is the source of its even extension across the wall, which has the rescaled stream `φ₁`
(`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`); the main source of the
extension is continuous and odd in `x₀`, and so is the extension. -/
theorem exists_isSource_couplingSource (hP : P.Spec) (C : Certificates P D B) {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        IsSource (couplingSource (S.scale t) (S.remainder t).omega (S.remainderStream t))
          (K * (δ + ν ^ (-γ))) := by
  obtain ⟨K, ν₁, hK, hν₁, hcmp⟩ := exists_remainderComparisons (B := B) (χ := χ) (ν₂ := ν₂)
    (γ := γ) hP C
  refine ⟨K, ν₁, hK, hν₁, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  -- the even extension `ω₁'` of `ω₁` across the wall has the rescaled stream `φ₁`
  obtain ⟨-, -, hIS, -, -, -, -⟩ :=
    hS.remainder_omega_mem_weighted hP C hν0 ht.mem ht.energy_le
  set c := S.scale t
  set ω₁ := (S.remainder t).omega
  set ω₁' := PDE.Analysis.evenReflection ω₁
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁' y = ω₁ y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  -- on the closed upper half-plane the sources of `ω₁` and of `ω₁'` agree
  have heq : ∀ y : ℝ^2, 0 ≤ y 1 → couplingSource c ω₁ (S.remainderStream t) y =
      couplingSource c ω₁' (S.remainderStream t) y := fun y hy ↦ by
    simp only [couplingSource, mainSource, weightedVorticity, he y hy]
  have hcont : Continuous (couplingSource c ω₁' (S.remainderStream t)) :=
    (continuous_mainSource hIS).sub hIS.continuous
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  refine ⟨by positivity, hcont.continuousOn.congr fun y hy ↦ heq y hy, fun y hy ↦ ?_,
    (hcmp ν hν δ hδ S t ht).1⟩
  -- the oddness in `x₀`: the main source of `ω₁'` and `ω₁'` are odd
  have hRy : 0 ≤ (𝐑 0 y) 1 := by rw [coordinateReflection_zero_apply_one]; exact hy
  rw [heq _ hRy, heq y hy]
  simp only [couplingSource]
  rw [mainSource_coordinateReflection hIS hy, hIS.odd y hy]
  ring

/-- **The source advection of the coupling comparison** (Part I, Section 6.4.9): for every `γ`,
at the comparison times the transport of the truncated profile by the strain-free planar velocity
of the half-plane stream of `Ω(ω₁) - ω₁` is `K (δ + ν^{-γ})`-bounded in every `Xᵢ`. The constants
`K` and `ν₁` are chosen before `ν`, `δ`, the history and the time. This is one of the four terms
of the coupling comparison `exists_couplingComparison`. Proof:
`exists_isComponentBounded_sourceAdvection_of_isSource` for the source of
`exists_isSource_couplingSource`, with `K = K_a K_s` and the threshold `max(ν₁, 2)`. If `χ` is
not a truncation cutoff there is no comparison time and the statement is empty. -/
theorem exists_isComponentBounded_sourceAdvection (hP : P.Spec) (C : Certificates P D B)
    {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
        IsComponentBounded ν i ((sourceAdvection (truncatedProfile P χ ν)
          (GreenFunction.quadrantPotential
            (couplingSource (S.scale t) (S.remainder t).omega (S.remainderStream t)))).component i)
          (K * (δ + ν ^ (-γ))) := by
  -- a history with a comparison time is admissible, so its `χ` is a truncation cutoff
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, one_pos, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Ka, hKa, ha⟩ := exists_isComponentBounded_sourceAdvection_of_isSource hP hχ
  obtain ⟨Ks, ν₁, hKs, hν₁, hs⟩ := exists_isSource_couplingSource (χ := χ) (ν₂ := ν₂) (γ := γ)
    hP C
  refine ⟨Ka * Ks, max ν₁ 2, by positivity, by positivity, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have h1 : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have h2 : 2 ≤ ν := (le_max_right _ _).trans hν
  have hδ' : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  refine (ha h2 (hs ν h1 δ hδ' S t ht) i).mono (le_of_eq ?_)
  ring

end Bound

end Euler.BoundaryBlowup
