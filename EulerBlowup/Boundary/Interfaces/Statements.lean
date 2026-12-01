/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# The stability and blowup statements for 3D axisymmetric Euler with a wall

## Motivation

What exactly do the Euler theorems say: which equations in the cylinder, which rescaled system
near the wall, which data, and which form of Theorem 5? (question `bb-assumed`; what differs from
the half-plane is question `bb-euler`)

## The idea

The module contains the statements of Chen and Hou, Part I, Section 6 and Theorem 5, for the
axisymmetric Euler equations in the cylinder `{r ≤ 1} × ℝ/2ℤ` with the solid wall `r = 1`. It
has definitions only, and one lemma on the restriction of a solution to fewer times.

### The physical system

Points of the meridian plane are `p = (r, z)` (`p 0 = r`, `p 1 = z`). The fields are the swirl
`u^θ`, the angular vorticity `ω^θ` and the angular stream function `φ̃`, with
`u^r = -φ̃_z` and `u^z = φ̃_r + φ̃/r`, and `IsClassicalAxisymmetricSolutionOn` is Part I
(6.1)-(6.4): `∂_t(r u^θ) + u^r ∂_r(r u^θ) + u^z ∂_z(r u^θ) = 0`,
`∂_t(ω^θ/r) + u^r ∂_r(ω^θ/r) + u^z ∂_z(ω^θ/r) = r⁻⁴ ∂_z((r u^θ)²)`,
`-(∂_rr + r⁻¹ ∂_r + ∂_zz) φ̃ + r⁻² φ̃ = ω^θ`, `φ̃(1, z) = 0`, `φ̃(0, z) = 0`, and period `2` in
`z`. `FiniteTimeBlowup` is Part I, Theorem 2 in these variables.

### The rescaled system

With `x = z / C_l`, `y = (1 - r) / C_l` and the amplitudes of Part I (6.8)-(6.11), the variables
`θ = C_θ (r u^θ)²`, `ω = C_ω ω^θ / r`, `φ = C_ω C_l⁻² φ̃` solve Part I (6.13) with the term
`c_ω ω` that the printed (6.13) drops (the line above it and (6.73) keep it):
`θ_t + (c_l x + u)·∇θ = c_θ θ`, `ω_t + (c_l x + u)·∇ω = c_ω ω + θ_x / r⁴`,
`-Δφ + (C_l/r) φ_y + (C_l²/r²) φ = r ω`, `u = -φ_y + (C_l/r) φ`, `v = φ_x`, `φ(x, 0) = 0`,
`r = 1 - C_l y`, and `C_l(τ) = C_l(0) exp(-∫₀^τ c_l)`.

### Theorem 5

`Stability P` is Part I, Theorem 5 with the corrections that its proof needs: the profile is
the truncation `ω̄₀ = χ_ν ω̄`, `θ̄₀ = χ_ν (m_ν + θ̄)` of (6.64)-(6.66) of the Boussinesq profile
`P`; the energy is `E_in,m` of (6.15) with the weights `φ_{3,m}`, `φ_{g,3,m}` of (6.74); the
support of the data reaches the radius `ν`, so that the support size of Definition 6.2 has
`S(0) ≥ ν`, and `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2` (both used in the proof, (6.67) and
Section 6.4.2); and the quantifiers are those of the proof: `ν` first, then for every support size
a threshold for the initial scale `C_l(0)`. Since `γ = α_{g,n} - 1/3 = 10⁻⁸`, the required `ν` is
astronomically large (Part I (6.112)), so it is existential.

The rate conclusion is the one the proof gives, (6.111): the total rate `c_ω` of the solution
is centred at the rate `c̄_ω,2D = c̄_l/2 + ū_x(0)` of the two-dimensional profile, and not at the
rate of the truncated profile at the scale `C_l(t)` (Part I uses `c̄_ω` for both). The bound
`100 E_*` holds strictly at every time because the strain of the perturbation is the scalar
functional with scale `μ₆ = 61`: `|c_ω - c̄_ω,2D| ≤ 61 E_{4,m}(t) + C₂ (ν^{-γ} + C_l S)`.

## Main results

All items are definitions; the module proves no theorem of the papers.

* `AxisymmetricFields`, `meridian`, `AxisymmetricFields.meridionalVelocity`,
  `AxisymmetricFields.angularMomentum`, `AxisymmetricFields.scaledVorticity`: the fields
  `(u^θ, ω^θ, φ̃)` of an axisymmetric flow, the meridian `0 < r < 1`, and the quantities
  `(u^r, u^z)`, `r u^θ`, `ω^θ/r`.
* `IsClassicalAxisymmetricSolutionOn F times`: a classical solution of Part I (6.1)-(6.4) in
  the cylinder, on a set of times.
* `FiniteTimeBlowup`: the statement of Part I, Theorem 2.
* `radius`, `rescaledVelocity`, `rescaledDomain`, `IsRescaledStream`: the radius
  `r = 1 - C_l y`, the velocity `(u, v)` of (6.13), the rescaled cell of (6.12), and the class of
  rescaled stream functions of a vorticity at the scale `C_l`.
* `IsRescaledSolutionOn`: a classical solution of the rescaled system (6.13) with the scale law,
  the support control and the normalization (6.69); `IsRescaledSolutionOn.mono` restricts it to
  fewer times.
* `IsTruncationCutoff χ`: the class of cutoffs `χ̃` of (6.65). `truncatedProfile P χ ν`: the
  truncated profile `(ω̄₀, θ̄₀)` of (6.64)-(6.66).
* `modifiedDecayWeight`, `modifiedGrowWeight`, `modifiedEnergy`: the weights `φ_{3,m}`,
  `φ_{g,3,m}` of (6.74) and the energy `E_in,m` of (6.15).
* `IsAdmissibleData ν S₀ k α ω₀ θ₀`: the data of Theorem 5.
* `Stability P`: Part I, Theorem 5 in the corrected form, a statement about **all** admissible
  data near the truncated profile and all small initial scales, for one profile `P`.

## Relations

The classes of the half-plane are in `BoussinesqBlowup/Boundary/Interfaces/`: `IsHolderClass`
and `HasInitialData` in `Statements.lean`, `IsTangentiallyOdd` in `Velocity.lean`,
`PerturbationState` in `Perturbation.lean`, and the weights and the energy in `Weights.lean` and
`Energy.lean`.
The headline propositions `StabilityFromBounds` and `BlowupFromBounds` (`Statement.lean`) have
the conclusions `Stability P` and `FiniteTimeBlowup`; they are proved in `Outline.lean` from
`stability_of_certificates` (`Stability/Closing.lean`) and `finiteTimeBlowup_of_certificates`
(`Blowup/FiniteTime.lean`). A truncation cutoff exists: `isTruncationCutoff_stepCutoff`
(`Interfaces/TruncationCutoff.lean`). The definitions of this module are used in most modules of
the folder; `rescaledVelocity`, `truncatedProfile`, `IsTruncationCutoff` and `IsRescaledStream`
each by more than two hundred declarations.

## What stays open

Nothing is proved in this module. `Stability P` is the corrected form of Theorem 5, not the
printed one; the differences are listed above. The radius `ν` of `Stability P` is existential
and not computed. `IsClassicalAxisymmetricSolutionOn` states the equations in the meridian
coordinates off the axis, not the Cartesian equations.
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

/-- A classical solution of the axisymmetric Euler equations (6.1)-(6.4) in the cylinder with the
solid wall `r = 1`, period `2` in `z` and a regular axis, on a set of times. The fields are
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

open scoped ContDiff in
/-- **Finite-time blowup of 3D axisymmetric Euler with a solid wall** (Part I, Theorem 2): there
are smooth data `(u^θ₀, ω^θ₀)`, `2`-periodic in `z`, with `u^θ₀` even and `ω^θ₀` odd in `z`,
supported within one period in the half-disk `(r - 1)² + z² < 1/4` at the wall, and a classical
solution on `[0, T)`, `T > 0`, whose angular vorticity is unbounded as `t → T⁻`. -/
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
      Tendsto (fun t ↦ supNormOn meridian (fun p ↦ F.vorticity p t)) (𝓝[<] T) (𝓝 ⊤)

/-! ### The rescaled system near the wall -/

/-- The radius `r = 1 - C_l y` of the rescaled point `x = (x, y)` at the scale `C_l`. -/
def radius (scale : ℝ) (x : ℝ^2) : ℝ :=
  1 - scale * x 1

/-- The rescaled velocity `(u, v) = (-φ_y + (C_l/r) φ, φ_x)` of Part I (6.13). -/
def rescaledVelocity (scale : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-(∂[(1 : Fin 2)] φ) x + scale / radius scale x * φ x,
    (∂[(0 : Fin 2)] φ) x]

/-- The rescaled domain `{|x| < C_l⁻¹, 0 < y < C_l⁻¹}` of Part I (6.12), one period in `x`. -/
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
  /-- The scale law `C_l' = -c_l C_l`, Part I (6.10). -/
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
functional in the scalar part. -/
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
even in `x`, support in the ball of radius `S₀ ≥ ν` (the bound `S(0)` of Part I, Definition 6.2,
with `S(0) ≥ ν` as in (6.67)), `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2` (Section 6.4.2), and a square
root `a₀ ∈ C^{k+1,α}` of `θ₀`, even in `x`: the rescaled angular momentum `r u^θ` of the data, from
which the swirl `u^θ` is recovered (the theorem needs `θ_tot ≥ 0` with a smooth square root, which
Part I leaves implicit; it is carried as its own field, never as the square root of `θ₀`). -/
structure IsAdmissibleData (ν S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop where
  /-- `ω₀ ∈ C^{k,α}`. -/
  vorticity_holder : IsHolderClass k α ω₀
  /-- `θ₀ ∈ C^{k+1,α}`. -/
  temperature_holder : IsHolderClass (k + 1) α θ₀
  /-- `ω₀` is odd in `x`. -/
  vorticity_odd : IsTangentiallyOdd ω₀
  /-- `θ₀` is even in `x`. -/
  temperature_even : IsTangentiallyEven θ₀
  /-- `ν ≤ S₀`, and the data vanish outside the ball of radius `S₀`. -/
  support : ν ≤ S₀ ∧ ∀ x : ℝ^2, 0 ≤ x 1 → S₀ ≤ ‖x‖ → ω₀ x = 0 ∧ θ₀ x = 0
  /-- `∂_y θ₀(0, y) = 0` for `0 ≤ y < ν/2`. -/
  temperature_axis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → x 1 < ν / 2 →
    (∂[(1 : Fin 2)] θ₀) x = 0
  /-- `θ₀ = a₀²` on the closed upper half-plane for some `a₀ ∈ C^{k+1,α}` even in `x`. -/
  swirl : ∃ a₀ : ℝ^2 → ℝ, IsHolderClass (k + 1) α a₀ ∧ IsTangentiallyEven a₀ ∧
    ∀ x : ℝ^2, 0 ≤ x 1 → θ₀ x = a₀ x ^ 2

/-- **Part I, Theorem 5** (corrected): there are a truncation cutoff and `ν ≥ 1` such that for
every support size `S₀ ≥ ν` there is `ε > 0` with the following property. For admissible data
`(ω₀, θ₀)` whose support reaches the radius `ν` (every radius `r < ν` is exceeded by a point where
the data do not vanish, so that `S(0) ≥ ν`, Part I (6.67)), with
`E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`, and every initial scale `C_l(0) ∈ (0, ε)`, the
normalized rescaled system has a global solution from `(ω₀, θ₀)` with `c_l ≡ c̄_l`, and for all
`t ≥ 0`: `‖ω - ω̄₀‖, ‖θ_x - θ̄₀ₓ‖, ‖θ_y - θ̄₀ᵧ‖ < 200 E_*` on the rescaled domain and
`|c_ω(t) - c̄_ω| < 100 E_*` for the total rate `c_ω` and the rate `c̄_ω` of the two-dimensional
profile (Part I (6.111)). -/
def Stability (P : FrozenProfile) : Prop :=
  ∃ (χ : ℝ → ℝ) (ν : ℝ), IsTruncationCutoff χ ∧ 1 ≤ ν ∧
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
            IsRescaledSolutionOn sol scale cl cω cθ (Ici 0) ∧ scale 0 = C₀ ∧
            HasInitialData sol ω₀ θ₀ ∧
            ∀ t, 0 ≤ t → cl t = P.spatialRate ∧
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
              |cω t - P.vorticityRate| < 100 * (energyThreshold : ℝ)

end Euler.BoundaryBlowup
