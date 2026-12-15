/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# Stability and blowup in a periodic cylinder with a solid wall

## Motivation

For the inviscid, unforced 3D axisymmetric Euler equations with swirl, which rescaled system
describes the flow near the wall, which data have axial reflection symmetry, and what does
Theorem 5 say? (question `bb-assumed`; what differs from the half-plane is question `bb-euler`)

## The idea

The module contains the statements of Chen and Hou, Part I, Section 6 and Theorems 2 and 5, for the
axisymmetric Euler equations in the cylinder `{r ≤ 1} × ℝ/2ℤ` with the solid wall `r = 1`. It
has definitions only, and one lemma on the restriction of a solution to fewer times.

### The physical system

Points of the meridian plane are `p = (r, z)` (`p 0 = r`, `p 1 = z`). The fields are the swirl
`u^θ`, the angular vorticity `ω^θ` and the angular stream function `φ̃`, with
`u^r = -φ̃_z` and `u^z = φ̃_r + φ̃/r`, and `IsClassicalAxisymmetricSolutionOn` is Part I
(6.1)-(6.4): `∂_t(r u^θ) + u^r ∂_r(r u^θ) + u^z ∂_z(r u^θ) = 0`,
`∂_t(ω^θ/r) + u^r ∂_r(ω^θ/r) + u^z ∂_z(ω^θ/r) = r⁻⁴ ∂_z((r u^θ)²)`,
`-(∂_rr + r⁻¹ ∂_r + ∂_zz) φ̃ + r⁻² φ̃ = ω^θ`, `φ̃(1, z) = 0`, `φ̃(0, z) = 0`, and period `2` in
`z`. `StableCylinderBlowup` is Part I, Theorem 2 in these variables, for the data of Theorem 5;
`FiniteTimeBlowup` is its one-datum form.

### The rescaled system

With `x = z / C_l`, `y = (1 - r) / C_l` and the amplitudes of Part I (6.8)-(6.11), the variables
`θ = C_θ (r u^θ)²`, `ω = C_ω ω^θ / r`, `φ = C_ω C_l⁻² φ̃` solve Part I (6.13), with the term
`c_ω ω` that the version of 9 December 2026 prints:
`θ_t + (c_l x + u)·∇θ = c_θ θ`, `ω_t + (c_l x + u)·∇ω = c_ω ω + θ_x / r⁴`,
`-Δφ + (C_l/r) φ_y + (C_l²/r²) φ = r ω`, `u = -φ_y + (C_l/r) φ`, `v = φ_x`, `φ(x, 0) = 0`,
`r = 1 - C_l y`, and `C_l(τ) = C_l(0) exp(-∫₀^τ c_l)`.

### Theorem 5

`Stability P` is Part I, Theorem 5 of the version of 9 December 2026, for every cutoff and with a
bound `S₀` of the support (the differences are listed below). The profile
is the truncation
`ω̄₀ = χ_ν ω̄`, `θ̄₀ = χ_ν (m_ν + θ̄)` of (6.64)-(6.66) of the Boussinesq profile `P`, and the
energy is `E_in,m` of (6.15) with the weights `φ_{3,m}`, `φ_{g,3,m}` of (6.74) and the Hölder weight
`ψ₁` of (C.1a) (`BoussinesqBlowup/Boundary/Interfaces/Parameters.lean`), which enters the Hölder
seminorm of `ω` and its sup norm with `φ₄`. The data have the
properties (a)-(c) of the theorem: (a) `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2` (the print has
`y ≤ ν/2`; by continuity of `∂_y θ₀` the two are the same); (b) compact support of size
`S(0) ≥ ν` (Definition 6.2: every radius `r < ν` is exceeded by a point of the support, and the
support lies in the ball of radius `S₀`, an upper bound, so `ν ≤ S(0) ≤ S₀`);
(c) `θ₀` even and `ω₀` odd in `x`, `ω₀ ∈ C^{k₀,α₀}`, `θ₀ ∈ C^{k₀+1,α₀}` with `k₀ ≥ 5`,
`α₀ ∈ (0, 1)`, and `E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`. The
quantifiers are those of the proof, Section 6.4.2: every cutoff `χ̃` of (6.65), then `ν`, then
for every bound `S₀ ≥ ν` of the support one threshold `C(S₀)` of the initial scale `C_l(0)` for
all sizes `ν ≤ S(0) ≤ S₀`, stronger than one for each `S(0)` (`StabilityAt`). The last sentence of
the theorem, "In particular, there exists smooth initial data `ω₀, θ₀ ∈ C_c^∞` in this class with
finite energy ... blows up in finite time `T`", is the second part of `Stability P`: at the same
`ν`, smooth data of the class (`IsCylinderBlowupData`) that blow up in the cylinder at every small
initial scale (`BlowsUpInCylinder`). Since `γ = α_{g,n} - 1/3 = 10⁻⁸`, the `ν` of the proof is
astronomically large (Part I (6.113)), so it is existential. The data of the stability part need
no sign condition on `θ₀`; the smooth data of the last sentence have `θ₀ = a₀²`.

The conclusions say more than the print. The version of 9 December 2026 prints `201 E_*` for the
three fields and `|u_x(t, 0) - ū_x(0)|, |c̄_ω,2D - c_ω(t)| < 101 E_*`; the statement has `200 E_*`
for the fields, `|u_x(t, 0) - ū_x(0)| < 100 E_*` and `|c̄_ω - c_ω(t)| < 100 E_*`, and
`|c_ω - c̄_ω,2D| < 100 E_*`. The last is not the
printed (6.112), whose right side is `100 E_{4,m}(t) + C_{2,*} (ν^{-γ} + C_l S)`: the proof bounds
the rate by `61 E_{4,m}` plus errors that it keeps below `39 E_*`. Here `ū` is the rescaled velocity
of a rescaled stream `Ψ̄` of `ω̄₀` at the initial scale `C_l(0)` (so
`ū_x(0) = rescaledStrain C₀ Ψ̄`), `c̄_ω = c̄_l/2 + ū_x(0)` (6.69): the profile variables associated
with `θ̄₀`, `ω̄₀` and `C_l(0)`, and `c̄_ω,2D = c̄_l/2 + c_ω(ω̄)` is the rate of the two-dimensional
profile. Such a stream exists, and the bounds hold for every one of them (the class
`IsRescaledStream` is not proved to have one member only). Since `c_ω = c_l/2 + u_x(0)` and
`c_l ≡ c̄_l`, the first two bounds are one estimate. All three bounds hold strictly at every time:
the strain of the perturbation is the scalar functional with scale `μ₆ = 61`, so
`|c_ω - c̄_ω,2D| < C₂ (δ + ν^{-γ}) + 61 E_*`, and the centring error `|ū_x(0) - c_ω(ω̄)|` is at most
`K (C_l(0) ν + ν^{-1/3})`; the choice of `ν` and of the threshold of `C_l(0)` keeps
`C₂ (δ + ν^{-γ})` below `29 E_*` and the centring error below `10 E_*`.

### Theorem 2

`StableCylinderBlowup P` is Part I, Theorem 2 for the data of Theorem 5 (by p. 2, "the precise
statement of Theorem 2 is given by Theorem 5"): for every cutoff there is `ν`, the class of data
is not empty, and every datum of the class at a small initial scale gives some smooth physical
data, fixed on the closed cell of (6.12) by the datum, and a classical solution in the cylinder
from them; the physical data are supported away from the axis, `u^θ₀` even and `ω^θ₀` odd and
periodic in `z`, with finite energy at every time, whose angular vorticity is unbounded at a
finite time `T`, and which is nearly self-similar (`BlowsUpInCylinder`): after the rescaling
(6.8)-(6.11) the swirl, through `θ = C_θ (r u^θ)²`, the angular vorticity, through
`ω^θ = r ω / C_ω`, and the stream function are, on the whole closed cell of (6.12), the fields
of a global rescaled solution that stays near the truncated profile. The data are given as
`(ω₀, a₀)` with `θ₀ = a₀²` (`IsCylinderBlowupData`): Theorem 2 has a smooth swirl `u^θ₀`, whose
angular momentum `r u^θ₀` at `(r, z) = (1 - C₀ y, C₀ x)` is `√C₀ a₀(x, y)`, and a smooth
`θ₀ ≥ 0` need not have a smooth square root. The data are smooth with
compact support in the whole plane, which the lift to the cylinder uses.

## Main results

All items are definitions except the restriction lemma `IsRescaledSolutionOn.mono`; the module
proves no theorem of the papers.

* `AxisymmetricFields`, `meridian`, `AxisymmetricFields.meridionalVelocity`,
  `AxisymmetricFields.angularMomentum`, `AxisymmetricFields.scaledVorticity`: the fields
  `(u^θ, ω^θ, φ̃)` of an axisymmetric flow, the meridian `0 < r < 1`, and the quantities
  `(u^r, u^z)`, `r u^θ`, `ω^θ/r`.
* `IsClassicalAxisymmetricSolutionOn F times`: a classical solution of Part I (6.1)-(6.4) in
  the cylinder, on a set of times.
* `AxisymmetricFields.HasFiniteEnergy`: the velocity has finite energy at a time.
* `HasCylinderSupportsOn`, `IsAxiallyOddOn`, `IsUniqueCylinderSolution`: supports below `1/16`
  about the wall point on compact intervals of times, an angular vorticity odd in `z`, and the
  uniqueness of a solution in the cylinder among the solutions with these two properties.
* `FiniteTimeBlowup`: the one-datum form of Part I, Theorem 2, with the uniqueness of its
  solution.
* `radius`, `rescaledVelocity`, `rescaledStrain`, `rescaledDomain`, `IsRescaledStream`: the
  radius `r = 1 - C_l y`, the velocity `(u, v)` of (6.13), its strain `u_x(0)`, the interior of
  the cell of (6.12), and the class of rescaled stream functions of a vorticity at the scale `C_l`.
* `IsRescaledSolutionOn`: a classical solution of (6.13) with the scale law,
  the support control and the normalization (6.69); `IsRescaledSolutionOn.mono` restricts it to
  fewer times.
* `IsTruncationCutoff χ`: the class of cutoffs `χ̃` of (6.65). `truncatedProfile P χ ν`: the
  truncated profile `(ω̄₀, θ̄₀)` of (6.64)-(6.66).
* `modifiedDecayWeight`, `modifiedGrowWeight`, `modifiedEnergy`: the weights `φ_{3,m}`,
  `φ_{g,3,m}` of (6.74) and the energy `E_in,m` of (6.15).
* `IsAdmissibleData ν S₀ k α ω₀ θ₀`: the data of Theorem 5 with the support bound `S₀`; the reach
  and the energy bound are separate hypotheses of `StabilityAt`.
* `StabilityAt P χ ν`: the stability of Theorem 5 for one cutoff at the radius `ν`, a statement
  about all admissible data of reach `ν` near the truncated profile and all small initial scales.
  `StaysNearTruncatedProfile`: its bounds at one rescaled time.
* `IsCylinderBlowupData P χ ν S₀ ω₀ a₀`: the smooth data of Theorem 5 with `θ₀ = a₀²`.
* `BlowsUpInCylinder P χ ν C₀ ω₀ a₀`: the nearly self-similar blowup in the cylinder of a
  solution from physical data that the datum `(ω₀, a₀)` fixes on the closed cell of (6.12), at
  the initial scale `C₀`, with finite energy and the bounds of Theorem 5.
* `Stability P`: Part I, Theorem 5 with the printed rates and its last sentence, a statement
  about **all** truncation cutoffs (`StabilityAt` and one datum of the class that blows up), for
  one profile `P`.
* `StableCylinderBlowup P`: Part I, Theorem 2 for the data of Theorem 5, a statement about
  **all** truncation cutoffs, all data of the class and all small initial scales.

## Relations

The classes of the half-plane are in `BoussinesqBlowup/Boundary/Interfaces/`: `IsHolderClass`
and `HasInitialData` in `Statements.lean`, `IsTangentiallyOdd` in `Velocity.lean`,
`PerturbationState` in `Perturbation.lean`, and the weights and the energy in `Weights.lean` and
`Energy.lean`.
The headline propositions `StabilityFromBounds` and `BlowupFromBounds` (`Statement.lean`) have
the conclusions `Stability P` and `StableCylinderBlowup P`; they are proved in `Outline.lean`
from `stability_of_certificates` and `stableCylinderBlowup_of_certificates`
(`Blowup/FiniteTime.lean`). A truncation cutoff exists:
`isTruncationCutoff_stepCutoff` (`Interfaces/TruncationCutoff.lean`). The definitions of this
module are used in most modules of the folder; `rescaledVelocity`, `truncatedProfile`,
`IsTruncationCutoff` and `IsRescaledStream` each by more than two hundred declarations.

## What stays open

This module proves only the restriction lemma. The radius `ν` of `Stability P` is existential
and not computed. `BlowsUpInCylinder` gives one classical solution in the cylinder, the lift of the
solution near the wall; it is the only solution from its data in the class of
`IsUniqueCylinderSolution`, whose supports stay below `1/16` about the wall point and whose
angular vorticity is odd in `z`; uniqueness among all classical solutions in the cylinder would
need a local theory in the whole cylinder, which Part I does not give.
`IsClassicalAxisymmetricSolutionOn` states the equations in the meridian coordinates off the
axis, not the Cartesian equations.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Filter Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open PDE (laplacian advectiveDerivative)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### The physical axisymmetric system -/

/-- The swirl `u^θ`, the angular vorticity `ω^θ` and the angular stream function `φ̃` of an
axisymmetric flow, as functions of `p = (r, z)` and time. -/
structure AxisymmetricFields where
  /-- The swirl `u^θ`. -/
  swirl : ℝ^2 → ℝ → ℝ
  /-- The angular vorticity `ω^θ`. -/
  vorticity : ℝ^2 → ℝ → ℝ
  /-- The angular stream function `φ̃`. -/
  stream : ℝ^2 → ℝ → ℝ

/-- The open meridian cross-section `{0 < r < 1}` of the cylinder. -/
def meridian : Set (ℝ^2) :=
  {p | 0 < p 0 ∧ p 0 < 1}

namespace AxisymmetricFields

variable (F : AxisymmetricFields)

/-- The meridional velocity `(u^r, u^z) = (-φ̃_z, φ̃_r + φ̃/r)` at time `t`, for `r ≠ 0`. -/
def meridionalVelocity (t : ℝ) (p : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-(∂[(1 : Fin 2)] (fun q ↦ F.stream q t)) p,
    (∂[(0 : Fin 2)] (fun q ↦ F.stream q t)) p + F.stream p t / p 0]

/-- The angular momentum `r u^θ` at time `t`. -/
def angularMomentum (t : ℝ) (p : ℝ^2) : ℝ :=
  p 0 * F.swirl p t

/-- The scaled vorticity `ω^θ / r` at time `t`. -/
def scaledVorticity (t : ℝ) (p : ℝ^2) : ℝ :=
  F.vorticity p t / p 0

end AxisymmetricFields

/-- A classical meridian solution of the inviscid, unforced 3D axisymmetric Euler equations with
swirl in a periodic cylinder with a solid wall (6.1)-(6.4). The wall is at `r = 1`, the period in
`z` is `2`, and the fields satisfy parity and boundary conditions at the axis. The fields are
functions of `(r, z) ∈ ℝ²` that are odd in `r`, and the equations hold off the axis, for
`0 < r < 1`. At `r = 0` the formula of `meridionalVelocity` reads `φ̃ / r` as `0`, not as its limit
`∂_r φ̃(0, z)`, so it is not the axial velocity there; this structure does not state the Cartesian
equations. -/
structure IsClassicalAxisymmetricSolutionOn (F : AxisymmetricFields) (times : Set ℝ) :
    Prop where
  /-- The swirl and the vorticity are jointly `C¹` and the stream function is `C³` in space. -/
  regularity : ContDiffOn ℝ 1 (fun pt : ℝ^2 × ℝ ↦ F.swirl pt.1 pt.2) (univ ×ˢ times) ∧
    ContDiffOn ℝ 1 (fun pt : ℝ^2 × ℝ ↦ F.vorticity pt.1 pt.2) (univ ×ˢ times) ∧
    ∀ t ∈ times, ContDiff ℝ 3 (fun p ↦ F.stream p t)
  /-- The swirl and the vorticity are differentiable in time at the admitted times. -/
  differentiableAt_time : ∀ (p : ℝ^2), ∀ t ∈ times,
    DifferentiableAt ℝ (fun s ↦ F.swirl p s) t ∧ DifferentiableAt ℝ (fun s ↦ F.vorticity p s) t
  /-- The regular axis: the swirl, the vorticity and the stream function are odd in `r`. -/
  odd_radius : ∀ t ∈ times,
    IsOddUnderCoordinateReflection (0 : Fin 2) (fun p ↦ F.swirl p t) ∧
    IsOddUnderCoordinateReflection (0 : Fin 2) (fun p ↦ F.vorticity p t) ∧
    IsOddUnderCoordinateReflection (0 : Fin 2) (fun p ↦ F.stream p t)
  /-- The angular momentum is transported. -/
  swirl_equation : ∀ p ∈ meridian, ∀ t ∈ times,
    deriv (fun s ↦ F.angularMomentum s p) t +
      advectiveDerivative (F.meridionalVelocity t) (F.angularMomentum t) p = 0
  /-- The scaled vorticity equation with the swirl source `r⁻⁴ ∂_z((r u^θ)²)`. -/
  vorticity_equation : ∀ p ∈ meridian, ∀ t ∈ times,
    deriv (fun s ↦ F.scaledVorticity s p) t +
        advectiveDerivative (F.meridionalVelocity t) (F.scaledVorticity t) p =
      (∂[(1 : Fin 2)] (fun q ↦ F.angularMomentum t q ^ 2)) p / p 0 ^ 4
  /-- The elliptic equation `-(∂_rr + r⁻¹ ∂_r + ∂_zz) φ̃ + r⁻² φ̃ = ω^θ`. -/
  stream_equation : ∀ p ∈ meridian, ∀ t ∈ times,
    -(laplacian (fun q ↦ F.stream q t) p +
        (∂[(0 : Fin 2)] (fun q ↦ F.stream q t)) p / p 0) + F.stream p t / p 0 ^ 2 =
      F.vorticity p t
  /-- No flow through the wall and a regular axis: `φ̃(1, z) = φ̃(0, z) = 0`. -/
  stream_boundary : ∀ p : ℝ^2, ∀ t ∈ times, (p 0 = 1 ∨ p 0 = 0) → F.stream p t = 0
  /-- Period `2` in `z`. -/
  periodic : ∀ p : ℝ^2, ∀ t ∈ times,
    F.swirl (p + EuclideanSpace.single 1 2) t = F.swirl p t ∧
    F.vorticity (p + EuclideanSpace.single 1 2) t = F.vorticity p t ∧
    F.stream (p + EuclideanSpace.single 1 2) t = F.stream p t

/-- The velocity of the fields has finite energy at the time `t`: `r (|u^r|² + |u^z|² + |u^θ|²)`
is integrable over one period `0 < r < 1`, `|z| ≤ 1` of the meridian plane. The integral is
`‖u(t)‖²_{L²} / (2π)` of one period of the cylinder. -/
def AxisymmetricFields.HasFiniteEnergy (F : AxisymmetricFields) (t : ℝ) : Prop :=
  MeasureTheory.IntegrableOn
    (fun p : ℝ^2 ↦ p 0 * (‖F.meridionalVelocity t p‖ ^ 2 + F.swirl p t ^ 2))
    (meridian ∩ {p | |p 1| ≤ 1})

/-- The supports of a solution in the cylinder stay near the wall point: for every admitted time
`t₀`, at all admitted times up to `t₀` the swirl and the angular vorticity vanish on the period
cell `|z| ≤ 1` of the closed meridian strip outside one half-disc `(r - 1)² + z² < ρ²` about the
wall point `(1, 0)`, with `0 < ρ < 1/16`. This is the class of the local theory near the wall
that Part I uses for (6.7) in the wall coordinates (`IsWallSolutionOn.eq_of_hasWallSupportsOn`).
-/
def HasCylinderSupportsOn (F : AxisymmetricFields) (times : Set ℝ) : Prop :=
  ∀ t₀ ∈ times, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 16 ∧ ∀ t ∈ times, t ≤ t₀ →
    ∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → |p 1| ≤ 1 → ρ ^ 2 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 →
      F.swirl p t = 0 ∧ F.vorticity p t = 0

/-- The angular vorticity is odd in `z` on the closed meridian strip `0 ≤ r ≤ 1` at the times, as
in the symmetry class of Part I (the oddness of `ω^θ` in `z` before (6.5)). -/
def IsAxiallyOddOn (F : AxisymmetricFields) (times : Set ℝ) : Prop :=
  ∀ t ∈ times, ∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 →
    F.vorticity (coordinateReflection (1 : Fin 2) p) t = -F.vorticity p t

/-- **The solution in the cylinder is the only one from its data** before the time `T`: every
classical solution `F'` on `[0, T')` with the supports of `HasCylinderSupportsOn` and an angular
vorticity odd in `z` (`IsAxiallyOddOn`), from the data `(u₀, ω₀)` on the closed meridian strip
`0 ≤ r ≤ 1`, has the swirl, the angular vorticity and the stream function of `F` on the closed
strip at every time of `[0, T')` before `T`. The predicate compares the other solutions with `F`
and does not say that `F` is one. -/
def IsUniqueCylinderSolution (F : AxisymmetricFields) (T : ℝ) (u₀ ω₀ : ℝ^2 → ℝ) : Prop :=
  ∀ (T' : ℝ) (F' : AxisymmetricFields), IsClassicalAxisymmetricSolutionOn F' (Ico 0 T') →
    HasCylinderSupportsOn F' (Ico 0 T') → IsAxiallyOddOn F' (Ico 0 T') →
    (∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → F'.swirl p 0 = u₀ p ∧ F'.vorticity p 0 = ω₀ p) →
    ∀ t ∈ Ico 0 T', t < T → ∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 →
      F'.swirl p t = F.swirl p t ∧ F'.vorticity p t = F.vorticity p t ∧
        F'.stream p t = F.stream p t

open scoped ContDiff in
/-- **Finite-time blowup for the inviscid, unforced 3D axisymmetric Euler equations with swirl in
a periodic cylinder with a solid wall** (Part I, Theorem 2): there
are smooth data `(u^θ₀, ω^θ₀)`, `2`-periodic in `z`, with `u^θ₀` even and `ω^θ₀` odd in `z`,
supported within one period in the half-disk `(r - 1)² + z² < 1/4` at the wall, and a classical
solution on `[0, T)`, `T > 0`, from them whose angular vorticity is unbounded as `t → T⁻`. The
stable theorem gives the smaller disk of squared radius `1/64`. This solution stays near the wall
(`HasCylinderSupportsOn`) and an angular vorticity odd in `z` (`IsAxiallyOddOn`), and it is the
only solution with these two properties from these data (`IsUniqueCylinderSolution`). -/
def FiniteTimeBlowup : Prop :=
  ∃ u₀ ω₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ ω₀ ∧
    IsEvenUnderCoordinateReflection (1 : Fin 2) u₀ ∧
    IsOddUnderCoordinateReflection (1 : Fin 2) ω₀ ∧
    (∀ p : ℝ^2, u₀ (p + EuclideanSpace.single 1 2) = u₀ p ∧
      ω₀ (p + EuclideanSpace.single 1 2) = ω₀ p) ∧
    (∀ p : ℝ^2, |p 1| ≤ 1 → 1 / 4 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 → u₀ p = 0 ∧ ω₀ p = 0) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ F : AxisymmetricFields,
      IsClassicalAxisymmetricSolutionOn F (Ico 0 T) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → F.swirl p 0 = u₀ p ∧ F.vorticity p 0 = ω₀ p) ∧
      Tendsto (fun t ↦ supNormOn meridian (fun p ↦ F.vorticity p t)) (𝓝[<] T) (𝓝 ⊤) ∧
      HasCylinderSupportsOn F (Ico 0 T) ∧ IsAxiallyOddOn F (Ico 0 T) ∧
      IsUniqueCylinderSolution F T u₀ ω₀

/-! ### The rescaled system near the wall -/

/-- The radius `r = 1 - C_l y` of the rescaled point `x = (x, y)` at the scale `C_l`. -/
def radius (scale : ℝ) (x : ℝ^2) : ℝ :=
  1 - scale * x 1

/-- The rescaled velocity `(u, v) = (-φ_y + (C_l/r) φ, φ_x)` of Part I (6.13). -/
def rescaledVelocity (scale : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-(∂[(1 : Fin 2)] φ) x + scale / radius scale x * φ x,
    (∂[(0 : Fin 2)] φ) x]

/-- The strain `u_x(0)` of the rescaled velocity `(u, v) = (-φ_y + (C_l/r) φ, φ_x)` of the stream
`φ` at the scale `c`, the strain in the rate `c_ω = c_l/2 + u_x(0)` of the normalization (6.69).
-/
def rescaledStrain (c : ℝ) (φ : ℝ^2 → ℝ) : ℝ :=
  (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity c φ x 0)) 0

/-- The interior `{|x| < C_l⁻¹, 0 < y < C_l⁻¹}` of the rescaled cell of Part I (6.12). -/
def rescaledDomain (scale : ℝ) : Set (ℝ^2) :=
  {x | |x 0| < 1 / scale ∧ 0 < x 1 ∧ x 1 < 1 / scale}

/-- `φ` is the rescaled stream function of `ω` at the scale `C_l`: it is `C²`, solves
`-Δφ + (C_l/r) φ_y + (C_l²/r²) φ = r ω` on the rescaled domain, vanishes at the wall `y = 0` and
on the axis `y = C_l⁻¹`, is odd in `x`, and has period `2 C_l⁻¹` in `x`. Here `ω` is the compactly
supported representative on one period; on the rescaled domain it agrees with the periodic
extension when its support lies inside the cell, as the support control of
`IsRescaledSolutionOn` ensures. -/
structure IsRescaledStream (scale : ℝ) (ω φ : ℝ^2 → ℝ) : Prop where
  /-- The stream function is `C²`. -/
  contDiff : ContDiff ℝ 2 φ
  /-- The rescaled elliptic equation. -/
  equation : ∀ x ∈ rescaledDomain scale,
    -laplacian φ x + scale / radius scale x * (∂[(1 : Fin 2)] φ) x +
      scale ^ 2 / radius scale x ^ 2 * φ x = radius scale x * ω x
  /-- The wall and axis values. -/
  boundary : ∀ x : ℝ^2, (x 1 = 0 ∨ x 1 = 1 / scale) → φ x = 0
  /-- Oddness in `x` on the closed upper half-plane. -/
  odd : IsTangentiallyOdd φ
  /-- Period `2 C_l⁻¹` in `x`. -/
  periodic : ∀ x : ℝ^2, φ (x + EuclideanSpace.single 0 (2 / scale)) = φ x

/-- A classical solution of the rescaled system (6.13) with the term `c_ω ω`, the scale law
`C_l' = -c_l C_l`, the support control, and the normalization (6.69):
`c_l = 2 θ_xx(0)/ω_x(0)`, `c_ω = c_l/2 + u_x(0)` with the rescaled velocity, `c_θ = c_l + 2 c_ω`. -/
structure IsRescaledSolutionOn (sol : VorticityStreamFields) (scale : ℝ → ℝ)
    (cl cω cθ : ℝ → ℝ) (times : Set ℝ) : Prop where
  /-- Classical regularity of the fields. -/
  regularity : HasClassicalVorticityStreamRegularityOn sol times
  /-- The scale is positive. -/
  scale_pos : ∀ t ∈ times, 0 < scale t
  /-- The scale law `C_l' = -c_l C_l`, Part I (6.11). -/
  scale_hasDerivAt : ∀ t ∈ times, HasDerivAt scale (-cl t * scale t) t
  /-- Support control: the fields vanish outside the half-disk `|x| < 1/(2 C_l)` of the rescaled
  cell, which keeps the support away from the axis and from the period seams (Part I, Lemma 6.1
  and Assumption 1). -/
  support : ∀ t ∈ times, ∀ x : ℝ^2, 0 ≤ x 1 → 1 / (2 * scale t) ≤ ‖x‖ →
    sol.vorticity x t = 0 ∧ sol.temperature x t = 0
  /-- The temperature equation `θ_t + (c_l x + u)·∇θ = c_θ θ`. -/
  temperature_equation : ∀ t ∈ times, ∀ x ∈ rescaledDomain (scale t),
    deriv (fun s ↦ sol.temperature x s) t +
        advectiveDerivative (fun y ↦ cl t • y +
          rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) y)
          (fun y ↦ sol.temperature y t) x =
      cθ t * sol.temperature x t
  /-- The vorticity equation `ω_t + (c_l x + u)·∇ω = c_ω ω + θ_x / r⁴`. -/
  vorticity_equation : ∀ t ∈ times, ∀ x ∈ rescaledDomain (scale t),
    deriv (fun s ↦ sol.vorticity x s) t +
        advectiveDerivative (fun y ↦ cl t • y +
          rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) y)
          (fun y ↦ sol.vorticity y t) x =
      cω t * sol.vorticity x t +
        (∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t)) x / radius (scale t) x ^ 4
  /-- The stream function is the rescaled stream function of the vorticity. -/
  stream : ∀ t ∈ times, IsRescaledStream (scale t) (fun x ↦ sol.vorticity x t)
    (fun x ↦ sol.streamFunction x t)
  /-- The normalization (6.69) with the rescaled velocity. -/
  normalization : ∀ t ∈ times,
    (∂[(0 : Fin 2)] (fun x ↦ sol.vorticity x t)) 0 ≠ 0 ∧
    cl t = 2 * xxDerivAtOrigin (fun x ↦ sol.temperature x t) /
      (∂[(0 : Fin 2)] (fun x ↦ sol.vorticity x t)) 0 ∧
    cω t = cl t / 2 + (∂[(0 : Fin 2)] (fun x ↦
      rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) x 0)) 0 ∧
    cθ t = cl t + 2 * cω t

/-- **The rescaled class restricts to fewer times.** -/
theorem IsRescaledSolutionOn.mono {sol : VorticityStreamFields} {scale cl cω cθ : ℝ → ℝ}
    {s t : Set ℝ} (h : IsRescaledSolutionOn sol scale cl cω cθ s) (hts : t ⊆ s) :
    IsRescaledSolutionOn sol scale cl cω cθ t where
  regularity :=
    { vorticity_contDiffOn := h.regularity.vorticity_contDiffOn.mono (prod_mono subset_rfl hts)
      temperature_contDiffOn :=
        h.regularity.temperature_contDiffOn.mono (prod_mono subset_rfl hts)
      vorticity_differentiableAt_time := fun hτ ↦
        h.regularity.vorticity_differentiableAt_time (hts hτ)
      temperature_differentiableAt_time := fun hτ ↦
        h.regularity.temperature_differentiableAt_time (hts hτ)
      streamFunction_spatial_contDiff := fun hτ ↦
        h.regularity.streamFunction_spatial_contDiff (hts hτ) }
  scale_pos τ hτ := h.scale_pos τ (hts hτ)
  scale_hasDerivAt τ hτ := h.scale_hasDerivAt τ (hts hτ)
  support τ hτ := h.support τ (hts hτ)
  temperature_equation τ hτ := h.temperature_equation τ (hts hτ)
  vorticity_equation τ hτ := h.vorticity_equation τ (hts hτ)
  stream τ hτ := h.stream τ (hts hτ)
  normalization τ hτ := h.normalization τ (hts hτ)

/-- The control of a rescaled solution on the life span `[0, T)` beyond `IsRescaledSolutionOn`,
which the solution of the proof of Theorem 5 has: the rates `c_l`, `c_ω` are continuous, the
temperature slices are `C²`, and on every `[0, σ₀] ⊂ [0, T)` the vorticity and the temperature
vanish on the closed upper half-plane where `|x| ≥ ρ / C_l` for one `ρ < 1/16` (nothing is asked
of the stream function there). With the rescaling undone, the last clause puts the physical
supports of the vorticity and the temperature in one period in the disk of radius `ρ` around the
wall point, the class in which the
system near the wall is the half-plane system with the wall law
(`LocalTheory/WellPosednessUniqueness.lean`). -/
structure HasWallControlOn (sol : VorticityStreamFields) (scale cl cω : ℝ → ℝ) (T : ℝ≥0∞) :
    Prop where
  /-- The dilation rate is continuous on the life span. -/
  spatialRate_continuousOn : ContinuousOn cl (Boussinesq.HalfPlane.lifeSpan T)
  /-- The vorticity rate is continuous on the life span. -/
  vorticityRate_continuousOn : ContinuousOn cω (Boussinesq.HalfPlane.lifeSpan T)
  /-- The temperature slices are `C²`. -/
  temperature_contDiff : ∀ σ ∈ Boussinesq.HalfPlane.lifeSpan T,
    ContDiff ℝ 2 (fun x ↦ sol.temperature x σ)
  /-- On every `[0, σ₀]` the vorticity and the temperature vanish where `|x| ≥ ρ / C_l`, for one
  `ρ < 1/16`. -/
  support : ∀ σ₀ ∈ Boussinesq.HalfPlane.lifeSpan T, ∃ ρ < (1 / 16 : ℝ), ∀ σ ∈ Icc 0 σ₀,
    ∀ x : ℝ^2, 0 ≤ x 1 → ρ / scale σ ≤ ‖x‖ → sol.vorticity x σ = 0 ∧ sol.temperature x σ = 0

/-- Every solution `sol'` of `IsRescaledSolutionOn` on a life span `[0, T)` with the control
`HasWallControlOn`, the initial scale `C_l(0)` of `scale` and the data `(ω₀, θ₀)` has at every
time of `[0, T)` the scale `C_l = scale`, the rates `c_l`, `c_ω`, `c_θ` and, on the closed upper
half-plane, the vorticity and the temperature of `sol`. The predicate compares the other solutions
with `sol` and does not say that `sol` is one; with `IsRescaledSolutionOn`, `HasWallControlOn` and
the data `(ω₀, θ₀)` of `sol` it says that `sol` is the only solution from `(ω₀, θ₀)` at its
initial scale in the class of the proof of Theorem 5. The initial scale is fixed because it is a
parameter of (6.13) (Part I, footnote 89 to Theorem 5). -/
def IsUniqueWallRescaledSolution (sol : VorticityStreamFields) (scale cl cω cθ : ℝ → ℝ)
    (ω₀ θ₀ : ℝ^2 → ℝ) : Prop :=
  ∀ (T : ℝ≥0∞) (sol' : VorticityStreamFields) (scale' cl' cω' cθ' : ℝ → ℝ),
    IsRescaledSolutionOn sol' scale' cl' cω' cθ' (Boussinesq.HalfPlane.lifeSpan T) →
    HasWallControlOn sol' scale' cl' cω' T → scale' 0 = scale 0 → HasInitialData sol' ω₀ θ₀ →
    ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, scale' t = scale t ∧ cl' t = cl t ∧ cω' t = cω t ∧
      cθ' t = cθ t ∧ ∀ x : ℝ^2, 0 ≤ x 1 →
        sol'.vorticity x t = sol.vorticity x t ∧ sol'.temperature x t = sol.temperature x t

/-! ### The truncated profile and the modified energy -/

open scoped ContDiff in
/-- A truncation cutoff `χ̃` of Part I (6.65): smooth, even, nonincreasing in `|z|`, equal to `1`
on `[-1, 1]` and to `0` outside `(-2, 2)`, with values in `[0, 1]`. -/
structure IsTruncationCutoff (χ : ℝ → ℝ) : Prop where
  /-- Smoothness. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- Evenness. -/
  even : ∀ z, χ (-z) = χ z
  /-- Monotonicity in `|z|`. -/
  antitoneOn : AntitoneOn χ (Ici 0)
  /-- `χ̃ = 1` on `[-1, 1]`. -/
  eq_one : ∀ z, |z| ≤ 1 → χ z = 1
  /-- `χ̃ = 0` for `|z| ≥ 2`. -/
  eq_zero : ∀ z, 2 ≤ |z| → χ z = 0
  /-- Values in `[0, 1]`. -/
  mem_Icc : ∀ z, χ z ∈ Icc 0 1

/-- The truncated profile of Part I (6.64)-(6.66): `ω̄₀ = χ_ν ω̄` and
`θ̄₀ = χ_ν (m_ν + θ̄)` with `χ_ν(x) = χ̃(|x|/ν)²` and `m_ν = 2 max_{|x| ≤ 2ν} |θ̄(x)|`, the maximum
over the closed upper half-plane, where `θ̄` is continuous. Its stream functions and velocity are
not fields: the rescaled elliptic law depends on the scale. -/
def truncatedProfile (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) : (ℝ^2 → ℝ) × (ℝ^2 → ℝ) :=
  let cutoff : ℝ^2 → ℝ := fun x ↦ χ (‖x‖ / ν) ^ 2
  let m : ℝ := 2 * ⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1}, |P.temperature x|
  (fun x ↦ cutoff x * P.vorticity x, fun x ↦ cutoff x * (m + P.temperature x))

/-- The weight `φ_{3,m} = 1_{|x| < ν/2} φ₃ + 1_{|x| ≥ ν/2} p₆₅ |x|^(1/7)` of Part I (6.74). -/
def modifiedDecayWeight (ν : ℝ) (x : ℝ^2) : ℝ :=
  if ‖x‖ < ν / 2 then decayWeight 2 x else (decayCoeff 2 4 : ℝ) * ‖x‖ ^ (1 / 7 : ℝ)

/-- The weight `φ_{g,3,m} = 1_{|x| < ν/2} φ_{g,3} + 1_{|x| ≥ ν/2} p₉₂ |x|^(α_{g,n})` of Part I
(6.74). -/
def modifiedGrowWeight (ν : ℝ) (x : ℝ^2) : ℝ :=
  if ‖x‖ < ν / 2 then growWeight 2 x else (growCoeff 2 1 : ℝ) * ‖x‖ ^ (growExponent : ℝ)

/-- The modified initial energy `E_in,m` of Part I (6.15): the energy `E_in = E₄(f, f)` with the
weights of `ξ` replaced by `φ_{3,m}` and `φ_{g,3,m}`, and the same two-dimensional strain
functional in the scalar part. The Hölder weight `ψ₁` in the slots of `ω` (its seminorm and its
sup norm with `axisWeight`) is that of (C.1a). -/
def modifiedEnergy (ν : ℝ) (f : PerturbationState) : ℝ≥0∞ :=
  max (max (⨆ i : Fin 2, weightedNorm (f.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i)))
    (⨆ i : Fin 2, ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
      weightedNorm (f.component (Fin.castLE (by norm_num) i))
        (growWeight (Fin.castLE (by norm_num) i))))
  (max (max (ENNReal.ofReal (√2 / holderCoupling) * weightedNorm f.omega axisWeight)
      (max (weightedNorm f.xi (modifiedDecayWeight ν))
        (ENNReal.ofReal (growScale 2) * weightedNorm f.xi (modifiedGrowWeight ν))))
    (max (⨆ i : Fin 3, ENNReal.ofReal (holderScale i) * weightedHolder i (f.component i))
      (scalarEnergy f f)))

/-- The admissible data of Part I, Theorem 5: `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`, `ω₀` odd and `θ₀`
even in `x`, support in the ball of radius `S₀ ≥ ν` (an upper bound of the size `S(0)` of Part I,
Definition 6.2), and `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2` (Section 6.4.2). The reach `S(0) ≥ ν`
of (6.67) and the energy bound are the further hypotheses of `StabilityAt`. There is
no sign condition on `θ₀`: the rescaled system does not use one; the blowup theorem takes a
signed `a₀` with `θ₀ = a₀²`, and its physical data have `r u^θ₀ = √C₀ a₀` on the cell. -/
structure IsAdmissibleData (ν S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop where
  /-- `ω₀ ∈ C^{k,α}`. -/
  vorticity_holder : IsHolderClass k α ω₀
  /-- `θ₀ ∈ C^{k+1,α}`. -/
  temperature_holder : IsHolderClass (k + 1) α θ₀
  /-- `ω₀` is odd in `x`. -/
  vorticity_odd : IsTangentiallyOdd ω₀
  /-- `θ₀` is even in `x`. -/
  temperature_even : IsTangentiallyEven θ₀
  /-- `ν ≤ S₀`, and the data vanish in the upper half-plane outside the ball of radius `S₀`. -/
  support : ν ≤ S₀ ∧ ∀ x : ℝ^2, 0 ≤ x 1 → S₀ ≤ ‖x‖ → ω₀ x = 0 ∧ θ₀ x = 0
  /-- `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2`. -/
  temperature_axis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → x 1 < ν / 2 →
    (∂[(1 : Fin 2)] θ₀) x = 0

/-- The bounds of Part I, Theorem 5 at the rescaled time `t` for the rescaled fields `sol` with
the scale `C_l = scale` and the rates `c_l = cl`, `c_ω = cω`, around the truncated profile
`(ω̄₀, θ̄₀) = truncatedProfile P χ ν` at the initial scale `C₀`: `c_l(t) = c̄_l`; `‖ω - ω̄₀‖`,
`‖θ_x - θ̄₀ₓ‖`, `‖θ_y - θ̄₀ᵧ‖ < 200 E_*` on the rescaled domain; `|c_ω(t) - c̄_ω,2D| < 100 E_*` for
the rate of the two-dimensional profile, the centre of (6.112) (whose right side is
`100 E_{4,m}(t)` plus errors); and for every rescaled stream `Ψ̄` of `ω̄₀` at
`C₀`, `|u_x(t, 0) - ū_x(0)| < 100 E_*` and `|c̄_ω - c_ω(t)| < 100 E_*` with
`c̄_ω = c̄_l/2 + ū_x(0)` (6.69a). -/
def StaysNearTruncatedProfile (P : FrozenProfile) (χ : ℝ → ℝ) (ν C₀ : ℝ)
    (sol : VorticityStreamFields) (scale cl cω : ℝ → ℝ) (t : ℝ) : Prop :=
  cl t = P.spatialRate ∧
    supNormOn (rescaledDomain (scale t))
        (fun x ↦ sol.vorticity x t - (truncatedProfile P χ ν).1 x) <
      ENNReal.ofReal (200 * energyThreshold) ∧
    supNormOn (rescaledDomain (scale t))
        (fun x ↦ (∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t)) x -
          (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold) ∧
    supNormOn (rescaledDomain (scale t))
        (fun x ↦ (∂[(1 : Fin 2)] (fun y ↦ sol.temperature y t)) x -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x) <
      ENNReal.ofReal (200 * energyThreshold) ∧
    |cω t - P.vorticityRate| < 100 * (energyThreshold : ℝ) ∧
    ∀ Ψ : ℝ^2 → ℝ, IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ →
      |rescaledStrain (scale t) (fun q ↦ sol.streamFunction q t) -
          rescaledStrain C₀ Ψ| < 100 * (energyThreshold : ℝ) ∧
      |P.spatialRate / 2 + rescaledStrain C₀ Ψ - cω t| < 100 * (energyThreshold : ℝ)

/-- The stability of Part I, Theorem 5 for the cutoff `χ̃` at the truncation radius `ν`: for every
bound `S₀ ≥ ν` of the support there is `ε > 0` with the following property. For admissible data
`(ω₀, θ₀)` whose support reaches the radius `ν` (every radius `r < ν` is exceeded by a point where
the data do not vanish, so that `S(0) ≥ ν`, Part I (6.67)), with
`E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`, and every initial scale `C_l(0) ∈ (0, ε)`, the
normalized rescaled system has a global solution from `(ω₀, θ₀)` with `c_l(t) = c̄_l` for all
`t ≥ 0`. The solution has the control `HasWallControlOn` and is the only solution from `(ω₀, θ₀)`
at the initial scale `C_l(0)` of `IsRescaledSolutionOn` with that control on any life span
(`IsUniqueWallRescaledSolution`: the scale, the rates and, on the closed upper half-plane, the
vorticity and the temperature are determined). For all `t ≥ 0`,
`‖ω - ω̄₀‖, ‖θ_x - θ̄₀ₓ‖, ‖θ_y - θ̄₀ᵧ‖ < 200 E_*` on the rescaled domain and
`|c_ω(t) - c̄_ω,2D| < 100 E_*` for the total rate `c_ω` and the rate `c̄_ω,2D` of the
two-dimensional profile, the centre of the printed rate bound and of (6.112) (the version of
9 December 2026 prints `201 E_*` and `101 E_*`; see the module docstring). A rescaled stream `Ψ̄` of
`ω̄₀` at `C_l(0)` exists, and for every one of them `|u_x(t, 0) - ū_x(0)| < 100 E_*` and
`|c̄_ω - c_ω(t)| < 100 E_*`, with `ū` the rescaled velocity of `Ψ̄` and `c̄_ω = c̄_l/2 + ū_x(0)`:
the profile variables associated with `θ̄₀`, `ω̄₀` and `C_l(0)` of the printed theorem. `Stability`
adds the last sentence of the theorem. -/
def StabilityAt (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) : Prop :=
  ∀ S₀ : ℝ, ν ≤ S₀ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
      IsAdmissibleData ν S₀ k α ω₀ θ₀ →
      (∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0)) →
      modifiedEnergy ν (PerturbationState.ofScalars
          (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
          (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) <
        ENNReal.ofReal energyThreshold →
      ∀ C₀ : ℝ, 0 < C₀ → C₀ < ε →
        ∃ (sol : VorticityStreamFields) (scale cl cω cθ : ℝ → ℝ),
          IsRescaledSolutionOn sol scale cl cω cθ (Ici 0) ∧ HasWallControlOn sol scale cl cω ⊤ ∧
          IsUniqueWallRescaledSolution sol scale cl cω cθ ω₀ θ₀ ∧ scale 0 = C₀ ∧
          HasInitialData sol ω₀ θ₀ ∧
          (∃ Ψ : ℝ^2 → ℝ, IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ) ∧
          ∀ t, 0 ≤ t → StaysNearTruncatedProfile P χ ν C₀ sol scale cl cω t

/-! ### The data and the blowup of Theorem 2 -/

open scoped ContDiff in
/-- The smooth data of Part I, Theorem 5 in the variables of the blowup: a rescaled vorticity
`ω₀` and a rescaled angular momentum `a₀`, with `θ₀ = a₀²`. Both are smooth, `ω₀` is odd and `a₀`
even in `x`, both vanish outside the ball of radius `S₀ ≥ ν` (an upper bound of the size `S(0)`
of Definition 6.2), `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2`, the support reaches the radius `ν`
(`S(0) ≥ ν`, (6.67)), and `E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`
(`IsCylinderBlowupData.isAdmissibleData`: they are admissible data of `StabilityAt`). -/
structure IsCylinderBlowupData (P : FrozenProfile) (χ : ℝ → ℝ) (ν S₀ : ℝ) (ω₀ a₀ : ℝ^2 → ℝ) :
    Prop where
  /-- `ω₀` is smooth. -/
  vorticity_smooth : ContDiff ℝ ∞ ω₀
  /-- `a₀` is smooth. -/
  momentum_smooth : ContDiff ℝ ∞ a₀
  /-- `ω₀` is odd in `x`. -/
  vorticity_odd : ∀ x, ω₀ (coordinateReflection 0 x) = -ω₀ x
  /-- `a₀` is even in `x`. -/
  momentum_even : ∀ x, a₀ (coordinateReflection 0 x) = a₀ x
  /-- `ν ≤ S₀`, and the data vanish outside the ball of radius `S₀`. -/
  support : ν ≤ S₀ ∧ ∀ x : ℝ^2, S₀ ≤ ‖x‖ → ω₀ x = 0 ∧ a₀ x = 0
  /-- `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2`. -/
  temperature_axis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → x 1 < ν / 2 →
    (∂[(1 : Fin 2)] (fun y ↦ a₀ y ^ 2)) x = 0
  /-- The support reaches the radius `ν`. -/
  reach : ∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ a₀ x ≠ 0)
  /-- `E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`. -/
  energy_lt : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ a₀ x ^ 2 - (truncatedProfile P χ ν).2 x)) < ENNReal.ofReal energyThreshold

open scoped ContDiff in
/-- **The nearly self-similar blowup in the cylinder** from the rescaled data `(ω₀, a₀)` with
`θ₀ = a₀²` at the initial scale `C₀` (Part I, Theorem 2, and the last sentence of Theorem 5).
There are smooth physical data `(u^θ₀, ω^θ₀)` of the kind of `FiniteTimeBlowup` (even and odd in
`z`, `2`-periodic), with the smaller support: zero in `|z| ≤ 1` where `(r - 1)² + z² ≥ 1/64`, so
away from the axis (`FiniteTimeBlowup` asks this only where `(r - 1)² + z² ≥ 1/4`); the data
`(ω₀, a₀)` in physical variables: at `(r, z) = (1 - C₀ y, C₀ x)` for `(x, y)` in the closed cell
`|x| ≤ C₀⁻¹`, `0 ≤ y ≤ C₀⁻¹` of (6.12), that is `0 ≤ r ≤ 1`, `|z| ≤ 1`,
`r u^θ₀ = √C₀ a₀(x, y)` and `ω^θ₀ = r ω₀(x, y)` (so with the period the pair is fixed on
`0 ≤ r ≤ 1` by `(ω₀, a₀)`), a time `T > 0` and a classical solution on `[0, T)` from them
whose velocity has finite energy at every time and whose angular vorticity is unbounded as
`t → T⁻`. Its supports stay near the wall point (`HasCylinderSupportsOn`), its angular vorticity
is odd in `z` (`IsAxiallyOddOn`), and it is the only solution with these two properties from
these data (`IsUniqueCylinderSolution`), the solution of "the corresponding solution to the physical
equations (6.2)-(6.4)" of Theorem 5. It is nearly self-similar: a dynamic rescaling (the laws
(6.8)-(6.11), clock from `[0, ∞)` onto `[0, T)`, initial scale `C₀`) and a global solution of
(6.13)
from `(ω₀, a₀²)`, with the control `HasWallControlOn` and the only one from these data at the
initial scale `C₀` in that class (`IsUniqueWallRescaledSolution`, as in `StabilityAt`), such that
at every rescaled time, at `(r, z) = (1 - C_l y, C_l x)` for `(x, y)`
in the closed cell `|x| ≤ C_l⁻¹`, `0 ≤ y ≤ C_l⁻¹`, the angular vorticity is `r C_ω⁻¹ ω(x, y)`,
the rescaled temperature is `θ(x, y) = C_θ (r u^θ)²` and the rescaled stream function is
`φ(x, y) = C_ω C_l⁻² φ̃(r, z)` ((6.10) on the whole cell), and the rescaled fields satisfy the
bounds of Theorem 5 (`StaysNearTruncatedProfile`); a rescaled stream of the truncated profile at
`C₀` exists. -/
def BlowsUpInCylinder (P : FrozenProfile) (χ : ℝ → ℝ) (ν C₀ : ℝ) (ω₀ a₀ : ℝ^2 → ℝ) : Prop :=
  ∃ u₀ ω₀' : ℝ^2 → ℝ, ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ ω₀' ∧
    IsEvenUnderCoordinateReflection (1 : Fin 2) u₀ ∧
    IsOddUnderCoordinateReflection (1 : Fin 2) ω₀' ∧
    (∀ p : ℝ^2, u₀ (p + EuclideanSpace.single 1 2) = u₀ p ∧
      ω₀' (p + EuclideanSpace.single 1 2) = ω₀' p) ∧
    (∀ p : ℝ^2, |p 1| ≤ 1 → 1 / 64 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 → u₀ p = 0 ∧ ω₀' p = 0) ∧
    (∀ x : ℝ^2, |x 0| ≤ 1 / C₀ → 0 ≤ x 1 → x 1 ≤ 1 / C₀ →
      radius C₀ x * u₀ (WithLp.toLp 2 ![radius C₀ x, C₀ * x 0]) = √C₀ * a₀ x ∧
      ω₀' (WithLp.toLp 2 ![radius C₀ x, C₀ * x 0]) = radius C₀ x * ω₀ x) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ F : AxisymmetricFields,
      IsClassicalAxisymmetricSolutionOn F (Ico 0 T) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → F.swirl p 0 = u₀ p ∧ F.vorticity p 0 = ω₀' p) ∧
      (∀ t ∈ Ico 0 T, F.HasFiniteEnergy t) ∧
      Tendsto (fun t ↦ supNormOn meridian (fun p ↦ F.vorticity p t)) (𝓝[<] T) (𝓝 ⊤) ∧
      HasCylinderSupportsOn F (Ico 0 T) ∧ IsAxiallyOddOn F (Ico 0 T) ∧
      IsUniqueCylinderSolution F T u₀ ω₀' ∧
      ∃ (data : DynamicRescalingData) (sol : VorticityStreamFields),
        data.physicalTime '' Ici 0 = Ico 0 T ∧
        IsRescaledSolutionOn sol data.spatialScale data.spatialRate data.vorticityRate
          data.temperatureRate (Ici 0) ∧
        HasWallControlOn sol data.spatialScale data.spatialRate data.vorticityRate ⊤ ∧
        IsUniqueWallRescaledSolution sol data.spatialScale data.spatialRate data.vorticityRate
          data.temperatureRate ω₀ (fun x ↦ a₀ x ^ 2) ∧
        data.spatialScale 0 = C₀ ∧ HasInitialData sol ω₀ (fun x ↦ a₀ x ^ 2) ∧
        (∃ Ψ : ℝ^2 → ℝ, IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ) ∧
        ∀ τ, 0 ≤ τ → SatisfiesDynamicRescalingLawsAt data τ ∧
          (∀ x : ℝ^2, |x 0| ≤ 1 / data.spatialScale τ → 0 ≤ x 1 →
            x 1 ≤ 1 / data.spatialScale τ →
            F.vorticity (WithLp.toLp 2 ![radius (data.spatialScale τ) x,
                data.spatialScale τ * x 0]) (data.physicalTime τ) =
              radius (data.spatialScale τ) x * (data.vorticityScale τ)⁻¹ * sol.vorticity x τ) ∧
          (∀ x : ℝ^2, |x 0| ≤ 1 / data.spatialScale τ → 0 ≤ x 1 →
            x 1 ≤ 1 / data.spatialScale τ →
            sol.temperature x τ = data.temperatureScale τ *
              F.angularMomentum (data.physicalTime τ) (WithLp.toLp 2
                ![radius (data.spatialScale τ) x, data.spatialScale τ * x 0]) ^ 2) ∧
          (∀ x : ℝ^2, |x 0| ≤ 1 / data.spatialScale τ → 0 ≤ x 1 →
            x 1 ≤ 1 / data.spatialScale τ →
            sol.streamFunction x τ = data.vorticityScale τ / data.spatialScale τ ^ 2 *
              F.stream (WithLp.toLp 2 ![radius (data.spatialScale τ) x,
                data.spatialScale τ * x 0]) (data.physicalTime τ)) ∧
          StaysNearTruncatedProfile P χ ν C₀ sol data.spatialScale data.spatialRate
            data.vorticityRate τ

/-! ### Theorems 5 and 2 -/

/-- **Part I, Theorem 5**: for every truncation cutoff `χ̃` of (6.65) there is `ν > 1` at which
the truncated profile is stable (`StabilityAt`: for every bound `S₀ ≥ ν` of the support a
threshold `ε`
of the initial scale such that admissible data near the truncated profile whose support reaches
`ν` have a global rescaled solution that stays near it), and, the last sentence of the theorem,
"in particular, there exists smooth initial data `ω₀, θ₀ ∈ C_c^∞` in this class with finite
energy `‖u₀‖_{L²} < +∞`, such that the corresponding solution to the physical equations
(6.2)-(6.4) blows up in finite time `T`": at the same `ν` there are smooth data `(ω₀, a₀)` of the
class (`IsCylinderBlowupData`, with `θ₀ = a₀²`) and `ε > 0` such that at every initial scale
`C_l(0) ∈ (0, ε)` they blow up in the cylinder (`BlowsUpInCylinder`, whose solution has finite
energy at every time). The cutoff comes before `ν`, as in Section 6.4.2, which fixes `χ̃` before
the theorem; such cutoffs exist (`isTruncationCutoff_stepCutoff`). -/
def Stability (P : FrozenProfile) : Prop :=
  ∀ χ : ℝ → ℝ, IsTruncationCutoff χ → ∃ ν : ℝ, 1 < ν ∧ StabilityAt P χ ν ∧
    ∃ (S₀ : ℝ) (ω₀ a₀ : ℝ^2 → ℝ), IsCylinderBlowupData P χ ν S₀ ω₀ a₀ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ C₀ : ℝ, 0 < C₀ → C₀ < ε → BlowsUpInCylinder P χ ν C₀ ω₀ a₀

/-- **Part I, Theorem 2 for the data of Theorem 5**: for every truncation cutoff `χ̃` of (6.65)
there is `ν > 1` such that the class `IsCylinderBlowupData` is not empty, and for every bound
`S₀ ≥ ν` of the support there is `ε > 0` such that every datum `(ω₀, a₀)` of the class with
support in the ball of radius `S₀`, at every initial scale `C_l(0) ∈ (0, ε)`, blows up in the
cylinder in the sense of `BlowsUpInCylinder`: some smooth physical data, which on the closed
cell of (6.12) are the dilated datum, have a classical solution that blows up and whose
rescaling (6.10) stays near the truncated profile. The constraint on the initial support size
of the printed theorem is the threshold `ε` of `C_l(0)`, which depends on `S₀`. -/
def StableCylinderBlowup (P : FrozenProfile) : Prop :=
  ∀ χ : ℝ → ℝ, IsTruncationCutoff χ → ∃ ν : ℝ, 1 < ν ∧
    (∃ (S₀ : ℝ) (ω₀ a₀ : ℝ^2 → ℝ), IsCylinderBlowupData P χ ν S₀ ω₀ a₀) ∧
    ∀ S₀ : ℝ, ν ≤ S₀ → ∃ ε : ℝ, 0 < ε ∧
      ∀ ω₀ a₀ : ℝ^2 → ℝ, IsCylinderBlowupData P χ ν S₀ ω₀ a₀ → ∀ C₀ : ℝ, 0 < C₀ → C₀ < ε →
        BlowsUpInCylinder P χ ν C₀ ω₀ a₀

end Euler.BoundaryBlowup
