/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarXiLinear
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolder
public import EulerBlowup.Boundary.Velocity.HessianExpansion
public import EulerBlowup.Boundary.Stability.ProfileBounds
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Localized.Hessian
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The combined velocity and the weight transports on the pairs reaching far

## Motivation

On a pair of points that reaches beyond `|x| = ν/2`, the nonlinear two-point estimate of `η₁` and
`ξ₁` multiplies increments of the velocity by a value of `ξ₁` at a far endpoint, which the energy
bounds only weakly. How regular are the gradient of the combined velocity `U = u(ω + ε̄)` and the
transport rates of the Hölder weights away from the origin, uniformly in the history and the
time? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.8; questions `bb-steps`
and `bb-euler`)

## The idea

The nonlinear part of the two-point estimate of `ξ₁` and `η₁` reads the endpoint values of
`J = ξ₁ ψ₃` through the increments of the velocity quantities of the combined velocity
`U = u(ω + ε̄)` and of the transport rates of the Hölder weight (Part I, Section 6.4.8, stretching
and transport). Beyond `|x| = ν/2` the energy `E_{4,m}` only gives `|J| ≲ |y|^{-1/6} E`, without the
factor `|y₀|^{1/2}` of the Boussinesq tables at the axis, so these increments are needed in a
form uniform in the history and time. There are two estimates.

**The gradient of the combined velocity.** For the gradient quantities `U_x`, `V_x`, `U_y` at
`|x|, |z| ≥ 1`, `ψ₁(z) |U_g(x) - U_g(z)| ≤ C |x - z|^{1/2}`, the planar form of Part I (6.62a).
On the closed upper half-plane `U = ∇^⊥(ψ + ψ̄ - φ̄^N)`, so the gradient quantities are second
derivatives of two streams, and each stream is a sum of potentials by the uniqueness of
half-plane streams:

* the stream `ψ` of the perturbation is the sum of the potentials of `ω₁`, an `X₁` source by
  `E_{4,m}`, and of `ω̂₂`, which is in the weighted class and globally Hölder by the vorticity
  budgets of the modes;
* the Poisson-error stream `ψ̄ - φ̄^N` is the sum of the potentials of the truncated profile at
  `ν = 1`, in the weighted class and globally Hölder, and of its `X₁` tail, minus `φ̄^N`, whose
  second and third derivatives are bounded.

For the potential `Ψ` of an `X₁` source the bound follows from the weighted Hölder bound (6.62a)
of `ψ₁ ∂²Ψ` and the bounded Hessian (6.59a). For a globally Hölder source of the weighted class
the Hessian is globally `1/2`-Hölder ((6.60)) and `ψ₁ ≤ 2` beyond the unit circle.

**The transport rates.** Let a field `V` grow at most linearly from the axis and from the wall,
`|Vₗ(y)| ≤ ε yₗ`, with `|∂ₖVₗ| ≤ ε`. Then the transport rate `T_V = ψⱼ⁻¹ V·∇ψⱼ` of the Hölder
weight satisfies `gⱼ(x - z) |T_V(x) - T_V(z)| ≤ 132 Gⱼ ε` at the pairs with an endpoint beyond
`|y| = 2`: the rate is Lipschitz on a short segment that stays beyond the unit circle, and
bounded at distance at least `1`. The strain field `(x₀, -x₁)` is such a field with `ε = 1`,
and its transport rate is the strain rate `(x ∂ₓψⱼ - y ∂ᵧψⱼ)/ψⱼ`.

## Main results

* `exists_holderWeight_mul_abs_modifiedVelocity_sub_le`: there are `C₀ ≥ 0` and `ν₁ ≥ 1` such
  that `ψ₁(z) |U_g(x) - U_g(z)| ≤ C₀ |x - z|^{1/2}` for the three gradient quantities of the
  combined velocity of every half-plane stream of `ω`, at the points of the quadrant with
  `|x|, |z| ≥ 1` (all profiles with `P.Spec`, all data and budgets with the bundle and the
  vorticity budgets of the modes, all `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, all bootstrap histories and
  bootstrap times). The constants exist and are chosen before `ν`, `δ`, the history and the time.
* `exists_holderWeight_mul_abs_hessian_stream_sub_le`: the same bound for the second derivatives
  of a half-plane stream `ψ` of the perturbation vorticity, at points of the open upper
  half-plane (the same scope).
* `FrozenProfile.Spec.exists_holderWeight_mul_abs_hessian_poissonErrorStream_sub_le`: the same
  bound for the Poisson-error stream `ψ̄ - φ̄^N` (all profiles with `P.Spec`, all truncation
  cutoffs; the constant exists).
* `exists_holderWeight_mul_abs_hessian_sub_le_of_isSource` and
  `exists_holderWeight_mul_abs_hessian_sub_le_of_mul`: the bound for the quadrant potential of
  an `X₁` source, with the constant `C M`, and of a globally Hölder source of the weighted class,
  with the constant `2 C L` (all such sources; the constants `C` exist).
* `FrozenProfile.Spec.abs_hessian_numericalStream_sub_le`: the Hessian of `φ̄^N` is `1/2`-Hölder
  with the constant `2 C` when `D²φ̄^N` and `D³φ̄^N` are bounded by `C` (all profiles with
  `P.Spec`).
* `holderGap_mul_abs_holderWeightTransport_sub_le_of_far`: the bound `132 Gⱼ ε` of the increment
  of the transport rate (all fields of linear growth, all pairs of distinct points of the
  quadrant with `|x| ≥ 2` or `|z| ≥ 2`).
* `strainField`, `strainField_bounds`, `holderWeightTransport_strainField`: the strain field
  `(x₀, -x₁)` (definition), its linear growth with `ε = 1` and its transport rate (all points of
  the quadrant, respectively of the open upper half-plane).

## Relations

The potential estimates are `exists_abs_weighted_hessian_sub_le_of_one_le`
(`Velocity/RescaledVelocityHolder.lean`), `exists_decay_of_source` and
`exists_abs_hessian_sub_le_of_holder_of_mul` (`Velocity/HessianExpansion.lean`). The uniqueness of
half-plane streams is `IsHalfPlaneStream.eqOn`
(`BoussinesqBlowup/Boundary/Stream/HalfPlaneStream.lean`). The sources come from
`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted` and
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`),
`SplitHistory.IsBootstrapTime.finiteRankPart_omega_le` (`InnerComparisons.lean`),
`SplitHistory.exists_finiteRankPart_omega_le` (`FiniteRankSpan.lean`), and, for the profile,
`exists_sourceNorm_truncatedProfile_le`, `exists_holder_truncatedProfile_fst` and
`exists_sourceNorm_vorticity_sub_truncatedProfile_le` (`ProfileBounds.lean`). The bounds of
`D²φ̄^N` and `D³φ̄^N` are `FrozenProfile.Spec.exists_norm_iteratedFDeriv_numericalStream_le`
(`FarXiLinear.lean`). The identity `U = ∇^⊥(ψ + ψ̄ - φ̄^N)` is
`FrozenProfile.Spec.modifiedVelocity_eq`
(`BoussinesqBlowup/Boundary/Stability/CombinedVelocity.lean`). The transport estimate uses
`abs_holderWeightTransport_sub_le` (`WeightTransport.lean`) and the lemmas on the gap weight of
`FarXiLinear.lean`.

The results are used in `FarXiForcing.lean` only. `exists_twoPointFar` takes the velocity
regularity from `exists_holderWeight_mul_abs_modifiedVelocity_sub_le`, for the stretching error
at a far endpoint. `holderFactor_mul_transport_error_le` applies
`holderGap_mul_abs_holderWeightTransport_sub_le_of_far` to the combined velocity and, with
`strainField_bounds` and `holderWeightTransport_strainField`, to the strain field. The estimates
of the potentials and of the two streams serve the first result of the list; no other module
uses them.

## What stays open

`P.Spec`, the bundle `Certificates P D B` and the vorticity budgets of the modes
(`ModeVorticityCertificates D b`, the field `modeVorticity` of `CylinderCertificates`) are
hypotheses. The constants `C₀` and `ν₁` are not computed. The velocity bound is proved for
`|x|, |z| ≥ 1` only: near the origin `ψ₁ ~ |x|⁻²` is singular, and the estimates on the pairs
reaching far do not need it there. The transport bound needs an endpoint beyond `|y| = 2`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.59a), (6.60), (6.62a),
  Section 6.4.8.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped ENNReal Topology

set_option linter.missingDocs true

namespace Euler.BoundaryBlowup

/-! ### The `ψ₁`-weighted increments of potential Hessians away from the origin -/

/-- **An `X₁` potential**: for every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M` and points `x`, `z` of the
open upper half-plane with `|x|, |z| ≥ 1`,
`ψ₁(z) |∂ₗ∂ₖΨ(x) - ∂ₗ∂ₖΨ(z)| ≤ C M |x - z|^{1/2}`, `Ψ = quadrantPotential Ω`: the weighted
Hölder bound (6.62a) of `ψ₁ ∂²Ψ` and `ψ₁(z) - ψ₁(x)` times the bounded Hessian (6.59a). The
estimates of the two streams below apply it to the even extension of `ω₁` and to the tail
`ω̄ - ω̄₀` of the profile. -/
theorem exists_holderWeight_mul_abs_hessian_sub_le_of_isSource : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 →
      1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        holderWeight 0 z * |(∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) x -
            (∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) z| ≤
          C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Cf, hCf, hfar⟩ := exists_abs_weighted_hessian_sub_le_of_one_le
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  refine ⟨Cf + 400 * Cd, by positivity, fun Ω M h k l x z hx hz hx1 hz1 ↦ ?_⟩
  have hM := h.nonneg
  set H := ∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))
  have hw := hfar h k l x z hx hz hx1 hz1
  have hd : |H x| ≤ Cd * M := by
    refine ((hdec h x hx).1 k l).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hp := abs_holderWeight_zero_sub_le_sqrt hx1 hz1
  have hz0 : 0 < holderWeight 0 z :=
    holderWeight_pos 0 (by rintro rfl; norm_num at hz1)
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  rw [← abs_of_pos hz0, ← abs_mul,
    show holderWeight 0 z * (H x - H z) =
      (holderWeight 0 x * H x - holderWeight 0 z * H z) -
        (holderWeight 0 x - holderWeight 0 z) * H x by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul hp hd (abs_nonneg _) (by positivity)
  nlinarith

/-- **A globally Hölder potential of the weighted class**: for `f` continuous on the closed upper
half-plane, odd in `x₀`, with `‖|x|²/⟨x⟩² f‖_{X₁} ≤ M` and `1/2`-Hölder there with constant `L`,
`ψ₁(z) |∂ₗ∂ₖΨ(x) - ∂ₗ∂ₖΨ(z)| ≤ 2 C L |x - z|^{1/2}` for `x`, `z` in the open upper half-plane with
`|z| ≥ 1`, `Ψ = quadrantPotential f` (`exists_abs_hessian_sub_le_of_holder_of_mul` with its
constant `C`, and `ψ₁ ≤ 2`). The estimates of the two streams below apply it to the finite-rank
vorticity `ω̂₂` and to the truncated profile at `ν = 1`, which need not be `X₁` sources. -/
theorem exists_holderWeight_mul_abs_hessian_sub_le_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M L : ℝ⦄, 0 ≤ M → ContinuousOn f {y | 0 ≤ y 1} →
    (∀ y, 0 ≤ y 1 → f (PDE.Common.coordinateReflection 0 y) = -f y) →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
    (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
    ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 → 1 ≤ ‖z‖ →
      holderWeight 0 z * |(∂[l] (∂[k] (GreenFunction.quadrantPotential f))) x -
          (∂[l] (∂[k] (GreenFunction.quadrantPotential f))) z| ≤
        2 * C * L * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hH⟩ := exists_abs_hessian_sub_le_of_holder_of_mul
  refine ⟨C, hC, fun f M L hM hf hodd hn hL k l x z hx hz hz1 ↦ ?_⟩
  have h := hH hM hf hodd hn hL x z hx hz k l
  have hz0 : 0 < holderWeight 0 z := holderWeight_pos 0 (by rintro rfl; norm_num at hz1)
  have h2 := holderWeight_zero_le_two hz1
  calc holderWeight 0 z * |_| ≤ 2 * (C * L * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
        mul_le_mul h2 h (abs_nonneg _) (by norm_num)
    _ = 2 * C * L * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

end Euler.BoundaryBlowup

namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

open Euler.BoundaryBlowup

variable {P : FrozenProfile}

/-- **The Hessian of `φ̄^N` is `1/2`-Hölder** on the open upper half-plane: if `‖D²φ̄^N‖ ≤ C` and
`‖D³φ̄^N‖ ≤ C` there, then `|∂ₗ∂ₖφ̄^N(x) - ∂ₗ∂ₖφ̄^N(z)| ≤ 2 C |x - z|^{1/2}` (Lipschitz for
`|x - z| ≤ 1`, bounded beyond). It is the part of `φ̄^N` in the bound of the Poisson-error stream
`ψ̄ - φ̄^N`. -/
theorem abs_hessian_numericalStream_sub_le (hP : P.Spec)
    {C : ℝ} (hC : ∀ y ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ 2 P.numericalStream y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ C)
    (k l : Fin 2) {x z : ℝ^2} (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane) :
    |(∂[l] (∂[k] P.numericalStream)) x - (∂[l] (∂[k] P.numericalStream)) z| ≤
      2 * C * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hφ : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 P.numericalStream y := fun y hy ↦
    (hP.numericalStream_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  rw [show (∂[l] (∂[k] P.numericalStream)) x = (∂[l] (fun y ↦ (∂[k] P.numericalStream) y)) x
      from rfl, secondPartialDeriv_eq_iteratedFDeriv_apply l k (hφ x hx),
    show (∂[l] (∂[k] P.numericalStream)) z = (∂[l] (fun y ↦ (∂[k] P.numericalStream) y)) z
      from rfl, secondPartialDeriv_eq_iteratedFDeriv_apply l k (hφ z hz)]
  set v : Fin 2 → ℝ^2 := ![EuclideanSpace.single l (1 : ℝ), EuclideanSpace.single k (1 : ℝ)]
  have hA : |(iteratedFDeriv ℝ 2 P.numericalStream x - iteratedFDeriv ℝ 2 P.numericalStream z) v|
      ≤ ‖iteratedFDeriv ℝ 2 P.numericalStream x - iteratedFDeriv ℝ 2 P.numericalStream z‖ := by
    have h := (iteratedFDeriv ℝ 2 P.numericalStream x -
      iteratedFDeriv ℝ 2 P.numericalStream z).le_opNorm v
    simpa [v, Fin.prod_univ_two] using h
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx).1
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  change |(iteratedFDeriv ℝ 2 P.numericalStream x - iteratedFDeriv ℝ 2 P.numericalStream z) v| ≤ _
  refine hA.trans ?_
  rcases le_or_gt ‖x - z‖ 1 with h1 | h1
  -- at distance at most `1`: the Lipschitz bound of `D²φ̄^N`, and `|x - z| ≤ |x - z|^{1/2}`
  · have hL := norm_iteratedFDeriv_two_numericalStream_sub_le hP
      (fun y hy ↦ (hC y hy).2) hx hz
    have hle : ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by
      calc ‖x - z‖ = ‖x - z‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 (by norm_num) (by norm_num)
    calc _ ≤ C * ‖x - z‖ := hL
      _ ≤ C * ‖x - z‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle hC0
      _ ≤ 2 * C * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith
  -- at distance above `1`: the bound of `D²φ̄^N` at the two points
  · have hge : 1 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    calc _ ≤ ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ +
          ‖iteratedFDeriv ℝ 2 P.numericalStream z‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC x hx).1 (hC z hz).1
      _ ≤ 2 * C * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith

/-- **The Poisson-error stream `ψ̄ - φ̄^N` away from the origin**: from `P.Spec` and a truncation
cutoff there is `C` with `ψ₁(z) |∂ₗ∂ₖ(ψ̄ - φ̄^N)(x) - ∂ₗ∂ₖ(ψ̄ - φ̄^N)(z)| ≤ C |x - z|^{1/2}` for
`x`, `z` in the open upper half-plane with `|x|, |z| ≥ 1`. It is the part of the Poisson error
`ε̄` in the gradient of the combined velocity `U = u(ω + ε̄)`. Proof: near such a point
`ψ̄ = Ψ(ω̄₀) + Ψ(ω̄ - ω̄₀)` with the truncated profile `ω̄₀ = χ₁ ω̄` at `ν = 1`, of the weighted
class and globally Hölder, and the `X₁` tail (uniqueness of half-plane streams); `φ̄^N` has bounded
second and third derivatives. -/
theorem exists_holderWeight_mul_abs_hessian_poissonErrorStream_sub_le (hP : P.Spec)
    {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      holderWeight 0 z * |(∂[l] (∂[k] P.poissonErrorStream)) x -
          (∂[l] (∂[k] P.poissonErrorStream)) z| ≤ C * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  -- the bounds of the truncated profile, of its tail, of the two kinds of potentials and of `φ̄^N`
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨LP, hLP, hPH⟩ := exists_holder_truncatedProfile_fst hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨Cs, hCs, hsrc⟩ := exists_holderWeight_mul_abs_hessian_sub_le_of_isSource
  obtain ⟨Cm, hCm, hmul⟩ := exists_holderWeight_mul_abs_hessian_sub_le_of_mul
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_iteratedFDeriv_numericalStream_le hP
  have hα := hP.farFieldExponent_mem
  have hCφ' : ∀ y ∈ upperHalfPlane, ‖iteratedFDeriv ℝ 2 P.numericalStream y‖ ≤ Cφ ∧
      ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ Cφ := fun y hy ↦
    ⟨(hCφ y hy).1.trans (mul_le_of_le_one_right hCφ0 (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg y]) (by linarith [hα.2]))), (hCφ y hy).2⟩
  refine ⟨2 * Cm * LP + Cs * CT + 2 * (2 * Cφ), by positivity,
    fun k l x z hx hz hx1 hz1 ↦ ?_⟩
  -- the truncated profile at `ν = 1` and the tail
  set ωp := (truncatedProfile P χ 1).1 with hωpdef
  set ωp' := PDE.Analysis.evenReflection ωp with hωp'def
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ωp' y = ωp y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  obtain ⟨hPX, -⟩ := hPM 1 le_rfl
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) quadrant := fun y hy ↦ by
    simp only [he y hy.2.le]
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr hw]; exact hPX
  have hodd' : ∀ y : ℝ^2, 0 ≤ y 1 →
      ωp' (PDE.Common.coordinateReflection 0 y) = -ωp' y := fun y hy ↦ by
    have hy' : 0 ≤ (PDE.Common.coordinateReflection (0 : Fin 2) y) 1 := by
      rw [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide) y]; exact hy
    rw [he _ hy', he y hy]
    exact isTangentiallyOdd_truncatedProfile_fst hP y hy
  have hcont := (continuous_evenReflection_truncatedProfile hP hχ 1).continuousOn
    (s := {y : ℝ^2 | 0 ≤ y 1})
  have hhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ωp' y - ωp' z| ≤ LP * ‖y - z‖ ^ (1 / 2 : ℝ) :=
    fun y z hy hz ↦ by rw [he y hy, he z hz]; exact hPH 1 le_rfl y z hy hz
  -- the potential of the truncated profile is a half-plane stream of it
  have hψp : IsHalfPlaneStream ωp' (GreenFunction.quadrantPotential ωp') :=
    isHalfPlaneStream_quadrantPotential_of_mul hMP hcont hodd' hn
  -- the tail `ω̄ - ω̄₀` is an `X₁` source, and its potential is a half-plane stream of it
  set f : ℝ^2 → ℝ := fun y ↦ P.vorticity y - ωp y with hfdef
  have hfs : IsSource f (CT * (1 : ℝ) ^ (-(1 / 4) : ℝ)) :=
    { nonneg := mul_nonneg hCT (Real.rpow_nonneg zero_le_one _)
      continuousOn := hP.vorticity_regular.contDiffOn.continuousOn.sub
        (continuousOn_truncatedProfile_fst hP hχ 1)
      odd := fun y hy ↦ by
        simp only [hfdef, hωpdef, hP.symmetric.vorticity_odd y hy,
          isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := 1) hP y hy]
        ring
      norm_le := hT 1 le_rfl }
  have hψf := hfs.isHalfPlaneStream.congr_vorticity (ω' := fun y ↦ P.vorticity y - ωp' y)
    fun y (hy : 0 < y 1) ↦ by simp only [hfdef, he y hy.le]
  -- the germ of `ψ̄ - φ̄^N` at a point of the open half-plane
  have hsplit : ∀ y : ℝ^2, 0 < y 1 → (∂[l] (∂[k] P.poissonErrorStream)) y =
      (∂[l] (∂[k] (GreenFunction.quadrantPotential ωp'))) y +
        (∂[l] (∂[k] (GreenFunction.quadrantPotential f))) y -
          (∂[l] (∂[k] P.numericalStream)) y := by
    intro y hy
    have hH : {w : ℝ^2 | 0 ≤ w 1} ∈ 𝓝 y :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy)
    have hgerm : P.poissonErrorStream =ᶠ[𝓝 y] fun w ↦
        (GreenFunction.quadrantPotential ωp' w + GreenFunction.quadrantPotential f w) -
          P.numericalStream w := by
      refine Filter.mem_of_superset hH fun w hw ↦ ?_
      have h := (hP.stream.sub hψp).eqOn hψf hw
      simp only [Pi.sub_apply] at h
      change P.streamFunction w - P.numericalStream w = _
      linarith
    have c1 : ContDiffAt ℝ 2 (GreenFunction.quadrantPotential ωp') y :=
      hψp.contDiffOn.contDiffAt hH
    have c2 : ContDiffAt ℝ 2 (GreenFunction.quadrantPotential f) y :=
      hfs.isHalfPlaneStream.contDiffOn.contDiffAt hH
    have c3 : ContDiffAt ℝ 2 P.numericalStream y :=
      (hP.numericalStream_regular.contDiffOn.contDiffAt hH).of_le (by norm_num)
    rw [secondPartialDeriv_congr hgerm l k]
    change (∂[l] fun w ↦ (∂[k] fun w ↦ (GreenFunction.quadrantPotential ωp' w +
      GreenFunction.quadrantPotential f w) - P.numericalStream w) w) y = _
    rw [secondPartialDeriv_sub l k (c1.add c2) c3, secondPartialDeriv_add l k c1 c2]
  -- the three parts: the truncated profile, the tail and `φ̄^N`
  rw [hsplit x hx, hsplit z hz]
  have hz0 : 0 ≤ holderWeight 0 z := (holderWeight_pos 0 (by rintro rfl; norm_num at hz1)).le
  have e1 := hmul hMP hcont hodd' hn hhol k l x z hx hz hz1
  have e2 := hsrc hfs k l x z hx hz hx1 hz1
  have e3 := abs_hessian_numericalStream_sub_le hP hCφ' k l
    (show x ∈ upperHalfPlane from hx) (show z ∈ upperHalfPlane from hz)
  have h2 := holderWeight_zero_le_two hz1
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  rw [Real.one_rpow, mul_one] at e2
  set a := (∂[l] (∂[k] (GreenFunction.quadrantPotential ωp'))) x
  set a' := (∂[l] (∂[k] (GreenFunction.quadrantPotential ωp'))) z
  set b := (∂[l] (∂[k] (GreenFunction.quadrantPotential f))) x
  set b' := (∂[l] (∂[k] (GreenFunction.quadrantPotential f))) z
  set c := (∂[l] (∂[k] P.numericalStream)) x
  set c' := (∂[l] (∂[k] P.numericalStream)) z
  have e3' : holderWeight 0 z * |c - c'| ≤ 2 * (2 * Cφ * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
    mul_le_mul h2 e3 (abs_nonneg _) (by norm_num)
  calc holderWeight 0 z * |a + b - c - (a' + b' - c')|
      ≤ holderWeight 0 z * |a - a'| + holderWeight 0 z * |b - b'| +
          holderWeight 0 z * |c - c'| := by
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hz0
        rw [show a + b - c - (a' + b' - c') = (a - a') + (b - b') - (c - c') by ring]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * Cm * LP * ‖x - z‖ ^ (1 / 2 : ℝ) + Cs * CT * ‖x - z‖ ^ (1 / 2 : ℝ) +
          2 * (2 * Cφ * ‖x - z‖ ^ (1 / 2 : ℝ)) := add_le_add (add_le_add e1 e2) e3'
    _ = (2 * Cm * LP + Cs * CT + 2 * (2 * Cφ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec

namespace Euler.BoundaryBlowup

/-! ### The streams of the combined velocity away from the origin -/

/-- `ψ₁(z) |a + b - (a' + b')| ≤ ψ₁(z) |a - a'| + ψ₁(z) |b - b'|`. -/
private theorem mul_abs_add_sub_le {w a b a' b' : ℝ} (hw : 0 ≤ w) :
    w * |a + b - (a' + b')| ≤ w * |a - a'| + w * |b - b'| := by
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]
  exact abs_add_le _ _

/-- **The perturbation stream away from the origin**: from `P.Spec`, the certificate bundle and
the vorticity budgets of the modes there are `C ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹`, every bootstrap history and bootstrap time, every half-plane stream `ψ` of the
perturbation vorticity `ω` and `x`, `z` in the open upper half-plane with `|x|, |z| ≥ 1`,
`ψ₁(z) |∂ₗ∂ₖψ(x) - ∂ₗ∂ₖψ(z)| ≤ C |x - z|^{1/2}`. It is the part of the perturbation in the
gradient of the combined velocity. Proof: on the closed half-plane `ψ = Ψ(ω₁') + Ψ(ω̂₂')`
(uniqueness of half-plane streams) with the even extensions across the wall: `ω₁'` is an `X₁`
source by `E_{4,m}` (`remainder_omega_mem_weighted`) and `ω̂₂'` is of the weighted class and
globally Hölder (`FiniteRankVorticityBound`, `exists_finiteRankPart_omega_le`). -/
theorem exists_holderWeight_mul_abs_hessian_stream_sub_le {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ C₀ ν₁, 0 ≤ C₀ ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
          holderWeight 0 z * |(∂[l] (∂[k] ψ)) x - (∂[l] (∂[k] ψ)) z| ≤
            C₀ * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  -- the weighted bound of `ω̂₂`, its Hölder constant, and the bounds of the two kinds of potentials
  obtain ⟨CV, ν₁', hν₁', hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := 1) le_rfl
  obtain ⟨C₁, L, hC₁, hL, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  obtain ⟨Cs, hCs, hsrc⟩ := exists_holderWeight_mul_abs_hessian_sub_le_of_isSource
  obtain ⟨Cm, hCm, hmul⟩ := exists_holderWeight_mul_abs_hessian_sub_le_of_mul
  -- the bound `M₀` of the `X₁` norm of `ω₁` under `E_{4,m} ≤ E_*`
  set M₀ : ℝ := energyThreshold * (1 + (EnergyComponent.grow 0).scale⁻¹ +
    (EnergyComponent.holder 0).scale⁻¹) + 5 / 3 * energyThreshold with hM₀def
  have hM₀ : 0 ≤ M₀ := by
    have h1 := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have h2 := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    positivity
  have hν1 : (1 : ℝ) ≤ ν₁' := le_rfl.trans hν₁'
  refine ⟨Cs * M₀ + 2 * Cm * (L * max CV 0), ν₁', by positivity, hν1,
    fun ν hν δ hδ S t ht ψ hψ k l x z hx hz hx1 hz1 ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := by linarith
  have hEt := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have he : ∀ f : ℝ^2 → ℝ, ∀ y : ℝ^2, 0 ≤ y 1 → PDE.Analysis.evenReflection f y = f y :=
    fun f y hy ↦ PDE.Analysis.evenReflection_of_nonneg hy
  -- the remainder: an `X₁` source
  obtain ⟨-, -, hIS₁, -, hsn₁, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  set F₁ := PDE.Analysis.evenReflection (S.remainder t).omega with hF₁def
  have hF₁ : IsSource F₁ M₀ := ⟨hM₀, hIS₁.continuous.continuousOn, hIS₁.odd, hsn₁⟩
  -- the finite-rank part: weighted class and globally Hölder
  obtain ⟨-, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  set F₂ : ℝ^2 → ℝ := fun y ↦
    PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
    PDE.Analysis.evenReflection (S.remainder t).omega y with hF₂def
  have hCV0 : 0 ≤ CV := by
    have h := hV₂ (EuclideanSpace.single 1 1) (by simp)
    have hn : ‖(EuclideanSpace.single 1 1 : ℝ^2)‖ = 1 := by simp
    rw [hn, mul_one] at h
    exact (abs_nonneg _).trans h
  have hw₂ : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * F₂ x) quadrant := fun y hy ↦ by
    simp only [hF₂def, h₂ y hy.2.le]
  have hsn₂ : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * F₂ x) ≤ ENNReal.ofReal CV := by
    rw [← sourceNorm_congr hw₂]; exact hV₁
  have hhol₂ : ∀ y w : ℝ^2, 0 ≤ y 1 → 0 ≤ w 1 →
      |F₂ y - F₂ w| ≤ L * CV * ‖y - w‖ ^ (1 / 2 : ℝ) := fun y w hy hw ↦ by
    simp only [hF₂def]
    rw [h₂ y hy, h₂ w hw]
    exact (hU χ ν ν₂ δ S hS t ht.mem CV hV₂).2 y w hy hw
  -- the stream as the sum of the two potentials
  have hψ₁ : IsHalfPlaneStream F₁ (GreenFunction.quadrantPotential F₁) := hF₁.isHalfPlaneStream
  have hψ₂ : IsHalfPlaneStream F₂ (GreenFunction.quadrantPotential F₂) :=
    isHalfPlaneStream_quadrantPotential_of_mul hCV0 hIS₂.continuous.continuousOn hIS₂.odd hsn₂
  have hsum : IsHalfPlaneStream (S.perturbation P χ ν t).omega
      (GreenFunction.quadrantPotential F₁ + GreenFunction.quadrantPotential F₂) :=
    (hψ₁.add hψ₂).congr_vorticity fun y hy ↦ by
      have hy' : 0 ≤ y 1 := le_of_lt (by rwa [upperHalfPlane_eq_setOf] at hy)
      simp only [Pi.add_apply, hF₂def, hF₁def, he _ y hy']
      ring
  have heq := hψ.eqOn hsum
  have hsplit : ∀ y : ℝ^2, 0 < y 1 → (∂[l] (∂[k] ψ)) y =
      (∂[l] (∂[k] (GreenFunction.quadrantPotential F₁))) y +
        (∂[l] (∂[k] (GreenFunction.quadrantPotential F₂))) y := by
    intro y hy
    have hH : {w : ℝ^2 | 0 ≤ w 1} ∈ 𝓝 y :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy)
    have hgerm : ψ =ᶠ[𝓝 y] fun w ↦
        GreenFunction.quadrantPotential F₁ w + GreenFunction.quadrantPotential F₂ w :=
      Filter.mem_of_superset hH fun w hw ↦ heq hw
    rw [secondPartialDeriv_congr hgerm l k]
    exact secondPartialDeriv_add l k (hψ₁.contDiffOn.contDiffAt hH)
      (hψ₂.contDiffOn.contDiffAt hH)
  -- the bounds of the two potentials
  rw [hsplit x hx, hsplit z hz]
  have hz0 : 0 ≤ holderWeight 0 z := (holderWeight_pos 0 (by rintro rfl; norm_num at hz1)).le
  have e1 := hsrc hF₁ k l x z hx hz hx1 hz1
  have e2 := hmul hCV0 hIS₂.continuous.continuousOn hIS₂.odd hsn₂ hhol₂ k l x z hx hz hz1
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  have e2' : 2 * Cm * (L * CV) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
      2 * Cm * (L * max CV 0) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    gcongr; exact le_max_left _ _
  calc _ ≤ holderWeight 0 z * |(∂[l] (∂[k] (GreenFunction.quadrantPotential F₁))) x -
          (∂[l] (∂[k] (GreenFunction.quadrantPotential F₁))) z| +
        holderWeight 0 z * |(∂[l] (∂[k] (GreenFunction.quadrantPotential F₂))) x -
          (∂[l] (∂[k] (GreenFunction.quadrantPotential F₂))) z| := mul_abs_add_sub_le hz0
    _ ≤ Cs * M₀ * ‖x - z‖ ^ (1 / 2 : ℝ) + 2 * Cm * (L * max CV 0) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
        refine add_le_add e1 (le_trans ?_ e2')
        calc _ ≤ 2 * Cm * (L * CV) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
              convert e2 using 1
          _ = _ := rfl
    _ = (Cs * M₀ + 2 * Cm * (L * max CV 0)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- The gradient quantities `U_x`, `V_x`, `U_y` of `∇^⊥Φ` at a point of the open upper half-plane
are `-∂₀∂₁Φ`, `∂₀∂₀Φ`, `-∂₁∂₁Φ`. -/
private theorem streamVelocity_gradientComponent_eq {Φ : ℝ^2 → ℝ} {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (k : Fin 3) :
    streamVelocity Φ (gradientComponent k) x =
      ![-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Φ)) x, (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] Φ)) x,
        -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] Φ)) x] k := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have h := fun i j ↦ PDE.eqOn_partialDerivWithin_partialDerivWithin (f := Φ)
    isOpen_upperHalfPlane hs i j hx
  fin_cases k
  · change -partialDerivWithin 0 (partialDerivWithin 1 Φ _) _ x = _
    rw [h 1 0]; rfl
  · change partialDerivWithin 0 (partialDerivWithin 0 Φ _) _ x = _
    rw [h 0 0]; rfl
  · change -partialDerivWithin 1 (partialDerivWithin 1 Φ _) _ x = _
    rw [h 1 1]; rfl

/-- **The gradient of the combined velocity away from the origin**, the regularity behind the
stretching estimate of Part I, Section 6.4.8: from `P.Spec`, the certificate bundle and the
vorticity budgets of the modes there are `C ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹`, every bootstrap history and bootstrap time, every half-plane stream `ψ` of `ω` and
`x`, `z` in the quadrant with `|x|, |z| ≥ 1`, the gradient quantities `U_x`, `V_x`, `U_y` of
`U = u(ω + ε̄)` obey `ψ₁(z) |U_g(x) - U_g(z)| ≤ C |x - z|^{1/2}`: `U = ∇^⊥(ψ + ψ̄ - φ̄^N)` and the
two streams are treated by `exists_holderWeight_mul_abs_hessian_stream_sub_le` and
`FrozenProfile.Spec.exists_holderWeight_mul_abs_hessian_poissonErrorStream_sub_le`.
`exists_twoPointFar` uses this bound for the stretching error at a far endpoint, where the energy
gives only the decay of `ξ₁ ψ₃`. If `χ` is not a truncation cutoff there is no bootstrap history
and the statement is empty. -/
theorem exists_holderWeight_mul_abs_modifiedVelocity_sub_le {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ C₀ ν₁, 0 ≤ C₀ ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ (k : Fin 3) (x z : ℝ^2),
        x ∈ quadrant → z ∈ quadrant → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
          holderWeight 0 z * |P.modifiedVelocity ψ (gradientComponent k) x -
              P.modifiedVelocity ψ (gradientComponent k) z| ≤ C₀ * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  -- if `χ` is not a truncation cutoff there is no bootstrap history
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  -- the constants of the stream of the perturbation and of the Poisson-error stream
  obtain ⟨C₁, ν₁, hC₁, hν₁, hS⟩ := exists_holderWeight_mul_abs_hessian_stream_sub_le hP C hV
    (χ := χ) (ν₂ := ν₂)
  obtain ⟨C₂, hC₂, hε⟩ :=
    FrozenProfile.Spec.exists_holderWeight_mul_abs_hessian_poissonErrorStream_sub_le hP hχ
  refine ⟨C₁ + C₂, ν₁, by positivity, hν₁, fun ν hν δ hδ S t ht ψ hψ k x z hx hz hx1 hz1 ↦ ?_⟩
  -- the Hessian of the combined stream `ψ + ψ̄ - φ̄^N` is the sum of the two Hessians
  have hU : ∀ y ∈ quadrant, ∀ k' : Fin 2, ∀ l : Fin 2,
      (∂[l] (∂[k'] fun w ↦ ψ w + P.poissonErrorStream w)) y =
        (∂[l] (∂[k'] ψ)) y + (∂[l] (∂[k'] P.poissonErrorStream)) y := by
    intro y hy k' l
    have hH : {w : ℝ^2 | 0 ≤ w 1} ∈ 𝓝 y :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
    exact secondPartialDeriv_add l k' (hψ.contDiffOn.contDiffAt hH)
      ((hP.poissonErrorStream_contDiffOn.contDiffAt hH).of_le (by norm_num))
  -- on the quadrant `U` is the velocity of the combined stream
  have hv : ∀ y ∈ quadrant, P.modifiedVelocity ψ (gradientComponent k) y =
      streamVelocity (fun w ↦ ψ w + P.poissonErrorStream w) (gradientComponent k) y :=
    fun y hy ↦ hP.modifiedVelocity_eq hψ.contDiffOn hy.2.le _
  rw [hv x hx, hv z hz, streamVelocity_gradientComponent_eq hx.2,
    streamVelocity_gradientComponent_eq hz.2]
  have hw0 : 0 ≤ holderWeight 0 z := (holderWeight_pos 0 (by rintro rfl; norm_num at hz1)).le
  have key : ∀ k' l : Fin 2, holderWeight 0 z *
      |(∂[l] (∂[k'] fun w ↦ ψ w + P.poissonErrorStream w)) x -
        (∂[l] (∂[k'] fun w ↦ ψ w + P.poissonErrorStream w)) z| ≤
      (C₁ + C₂) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro k' l
    rw [hU x hx, hU z hz]
    refine (mul_abs_add_sub_le hw0).trans ?_
    rw [add_mul]
    exact add_le_add (hS ν hν δ hδ S t ht ψ hψ k' l x z hx.2 hz.2 hx1 hz1)
      (hε k' l x z hx.2 hz.2 hx1 hz1)
  have hneg : ∀ a c : ℝ, |-a - -c| = |a - c| := fun a c ↦ by rw [neg_sub_neg, abs_sub_comm]
  -- the three gradient quantities `U_x = -∂₀∂₁Φ`, `V_x = ∂₀∂₀Φ`, `U_y = -∂₁∂₁Φ` of `∇^⊥Φ`
  fin_cases k
  · change holderWeight 0 z * |-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun w ↦ ψ w +
      P.poissonErrorStream w)) x - -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun w ↦ ψ w +
        P.poissonErrorStream w)) z| ≤ _
    rw [hneg]; exact key 1 0
  · exact key 0 0
  · change holderWeight 0 z * |-(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] fun w ↦ ψ w +
      P.poissonErrorStream w)) x - -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] fun w ↦ ψ w +
        P.poissonErrorStream w)) z| ≤ _
    rw [hneg]; exact key 1 1

/-! ### The transport of the Hölder weights on pairs with a far endpoint -/

/-- **The weight transport by a field of linear growth on pairs with a far endpoint**: if on the
quadrant `V` is `C¹` with `|Vₗ(y)| ≤ ε yₗ` and `|∂ₖVₗ| ≤ ε`, then for distinct points of the
quadrant with `|x| ≥ 2` or `|z| ≥ 2`, `gⱼ(x - z) |T_V(x) - T_V(z)| ≤ 132 Gⱼ ε`: Lipschitz on the
short segment, which stays beyond the unit circle (`abs_holderWeightTransport_sub_le`), and
bounded values `|T_V| ≤ (5/2) ε` with `gⱼ ≤ Gⱼ` at distance at least `1`.
`holderFactor_mul_transport_error_le` (`FarXiForcing.lean`) applies it to the combined velocity
and to the strain field, for the transport error at a far endpoint. -/
theorem holderGap_mul_abs_holderWeightTransport_sub_le_of_far (j : Fin 3) {V : ℝ^2 → ℝ^2}
    {ε : ℝ} (hV : ∀ y ∈ quadrant, ContDiffAt ℝ 1 V y ∧ (|V y 0| ≤ ε * y 0 ∧ |V y 1| ≤ ε * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun y ↦ V y l) y| ≤ ε)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z)
    (hfar : 2 ≤ ‖x‖ ∨ 2 ≤ ‖z‖) :
    holderGap j (x - z) * |holderWeightTransport j V x - holderWeightTransport j V z| ≤
      132 * holderGapBound j * ε := by
  have hε : 0 ≤ ε := by
    have h := (hV x hx).2.1.1
    by_contra hneg
    have : ε * x 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hx.1
    linarith [abs_nonneg (V x 0)]
  have hG : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have hKj : holderWeightExponentBound j ≤ 5 / 2 := by
    fin_cases j <;> norm_num [holderWeightExponentBound]
  have hT : ∀ y ∈ quadrant, |holderWeightTransport j V y| ≤ 5 / 2 * ε := fun y hy ↦
    (abs_holderWeightTransport_le j hy (hV y hy).2.1.1 (hV y hy).2.1.2).trans
      (mul_le_mul_of_nonneg_right hKj hε)
  have hh0 : x - z ≠ 0 := sub_ne_zero.2 hxz
  rcases le_or_gt ‖x - z‖ 1 with h1 | h1
  -- at distance at most `1`: the rate is Lipschitz, since an endpoint lies beyond `|y| = 2`
  · have hL : |holderWeightTransport j V x - holderWeightTransport j V z| ≤
        132 * ε * ‖x - z‖ := by
      have hR : ‖x‖ < ‖x‖ + ‖z‖ + 1 := by linarith [norm_nonneg z]
      have hR' : ‖z‖ < ‖x‖ + ‖z‖ + 1 := by linarith [norm_nonneg x]
      rcases hfar with h2 | h2
      · have hle : ‖z - x‖ ≤ ‖x‖ / 2 := by rw [norm_sub_rev]; linarith
        have h := abs_holderWeightTransport_sub_le j (R := ‖x‖ + ‖z‖ + 1)
          (fun y hy _ ↦ hV y hy) hz hx hR' hR hle
        rw [abs_sub_comm, norm_sub_rev] at h
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by linarith))
          (by positivity)
      · have hle : ‖x - z‖ ≤ ‖z‖ / 2 := by linarith
        have h := abs_holderWeightTransport_sub_le j (R := ‖x‖ + ‖z‖ + 1)
          (fun y hy _ ↦ hV y hy) hx hz hR hR' hle
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by linarith))
          (by positivity)
    have := holderGap_mul_le_of_le_mul_norm j hh0 h1 hL
    linarith
  -- at distance above `1`: the gap weight is at most `Gⱼ`, and `|T_V| ≤ (5/2) ε` at both points
  · have hg1 : holderGap j (x - z) ≤ holderGapBound j := by
      have := holderGap_le_mul_rpow_of_le_norm j one_pos h1.le
      rwa [Real.one_rpow, mul_one] at this
    have hδ : |holderWeightTransport j V x - holderWeightTransport j V z| ≤ 5 * ε :=
      (abs_sub _ _).trans (by linarith [hT x hx, hT z hz])
    calc holderGap j (x - z) * |holderWeightTransport j V x - holderWeightTransport j V z|
        ≤ holderGapBound j * (5 * ε) := mul_le_mul hg1 hδ (abs_nonneg _) hG
      _ ≤ 132 * holderGapBound j * ε := by nlinarith [mul_nonneg hG hε]

/-- The linear strain field `(x₀, -x₁)`. -/
def strainField : ℝ^2 →L[ℝ] ℝ^2 :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) -
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The first coordinate of the strain field at `y` is `y₀`. -/
theorem strainField_apply_zero (y : ℝ^2) : strainField y 0 = y 0 := by
  simp [strainField]

/-- The second coordinate of the strain field at `y` is `-y₁`. -/
theorem strainField_apply_one (y : ℝ^2) : strainField y 1 = -y 1 := by
  simp [strainField]

/-- **The strain field is a field of linear growth with `ε = 1`**. -/
theorem strainField_bounds (y : ℝ^2) (hy : y ∈ quadrant) :
    ContDiffAt ℝ 1 strainField y ∧
      (|strainField y 0| ≤ 1 * y 0 ∧ |strainField y 1| ≤ 1 * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun w ↦ strainField w l) y| ≤ 1 := by
  refine ⟨strainField.contDiff.contDiffAt, ⟨?_, ?_⟩, fun k l ↦ ?_⟩
  · rw [strainField_apply_zero, one_mul, abs_of_pos hy.1]
  · rw [strainField_apply_one, one_mul, abs_neg, abs_of_pos hy.2]
  · fin_cases l
    · have e : (fun w ↦ strainField w 0) = fun w : ℝ^2 ↦ w 0 :=
        funext strainField_apply_zero
      change |(∂[k] fun w ↦ strainField w 0) y| ≤ 1
      rw [e, partialDeriv_coord]
      split_ifs <;> simp
    · have e : (fun w ↦ strainField w 1) = -fun w : ℝ^2 ↦ w 1 :=
        funext strainField_apply_one
      change |(∂[k] fun w ↦ strainField w 1) y| ≤ 1
      rw [e, partialDeriv_neg, abs_neg, partialDeriv_coord]
      split_ifs <;> simp

/-- The transport of the Hölder weight by the strain field is the strain rate
`(x ∂ₓψⱼ - y ∂ᵧψⱼ)/ψⱼ` on the open upper half-plane. -/
theorem holderWeightTransport_strainField (j : Fin 3) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    holderWeightTransport j strainField y = strainWeightRate j y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  rw [holderWeightTransport, strainWeightRate, fderiv_apply_eq_sum_partialDeriv_mul,
    Fin.sum_univ_two, strainField_apply_zero, strainField_apply_one,
    partialDerivWithin_of_mem_nhds 0 hH, partialDerivWithin_of_mem_nhds 1 hH]
  ring

end Euler.BoundaryBlowup
