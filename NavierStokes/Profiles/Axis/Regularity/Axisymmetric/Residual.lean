/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Fields
import Mathlib.Tactic.Ring

/-!
# Cartesian Navier–Stokes residual in regular axisymmetric coordinates

The Navier–Stokes residual of an axisymmetric field in the Cartesian form of Section 4.1 of the
paper, with the squared radial variable `s = (x₀² + x₁²)/2` of (4.1). The velocity is written as
`(-(x₀ B + x₁ F), x₀ F - x₁ B, U)`, so the radial velocity is `-r B` and the angular velocity is
`r F`. Every derivative is an ordinary Fréchet derivative and no formula divides by the radius.

## Main definitions

* `velocity`, `pressure`: the Cartesian fields lifted from profiles.
* `residualRadial`, `residualAngular`, `residualAxial`: the three residual coefficients.

## Main results

* `velocity_from_potential_at`: the curl field of `AxisymmetricFields` in this convention.
-/

noncomputable section

namespace NavierStokes.AxisymmetricResidual

open ProblemStatement AxisymmetricFields
open scoped BigOperators ContDiff

/-- The vector `(a, b, c)` in Cartesian coordinates. -/
def pack (a b c : ℝ) : ℝ^3 :=
  a • coordinateVector 0 + b • coordinateVector 1 + c • coordinateVector 2

/-- The first component of `pack a b c` is `a`. -/
@[simp] theorem pack_zero (a b c : ℝ) : pack a b c 0 = a := by
  simp [pack, coordinateVector]
/-- The second component of `pack a b c` is `b`. -/
@[simp] theorem pack_one (a b c : ℝ) : pack a b c 1 = b := by
  simp [pack, coordinateVector]
/-- The third component of `pack a b c` is `c`. -/
@[simp] theorem pack_two (a b c : ℝ) : pack a b c 2 = c := by
  simp [pack, coordinateVector]

/-- Three scalar derivatives packed into one vector-valued derivative. -/
def packDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E →L[ℝ] ℝ) : E →L[ℝ] ℝ^3 :=
  a.smulRight (coordinateVector 0) + b.smulRight (coordinateVector 1) +
    c.smulRight (coordinateVector 2)

/-- The packed derivative evaluates componentwise. -/
@[simp] theorem packDerivative_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E →L[ℝ] ℝ) (v : E) : packDerivative a b c v = pack (a v) (b v) (c v) := rfl

/-- A vector with differentiable components has the packed derivative. -/
theorem hasFDerivAt_pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {da db dc : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) (hc : HasFDerivAt c dc x) :
    HasFDerivAt (fun y ↦ pack (a y) (b y) (c y)) (packDerivative da db dc) x :=
  ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

/-- The derivative of a packed vector, evaluated on a direction, is the packed vector of directional
derivatives. -/
theorem fderiv_pack_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) (v : E) :
    fderiv ℝ (fun y ↦ pack (a y) (b y) (c y)) x v =
      pack (fderiv ℝ a x v) (fderiv ℝ b x v) (fderiv ℝ c x v) := by
  rw [(hasFDerivAt_pack ha.hasFDerivAt hb.hasFDerivAt hc.hasFDerivAt).fderiv]
  rfl

/-- The Cartesian function `x ↦ G(t, s(x), x₂)` obtained from a profile at time `t`. -/
def lift (G : Profile) (t : ℝ) (x : ℝ^3) : ℝ := G (profilePoint t x)

/-- The time derivative of a profile. -/
def partialT (G : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ G p (1, (0, 0))
/-- The Laplacian of a lifted profile written in `(s, z)`: `2 s ∂_s² G + 2 ∂_s G + ∂_z² G`. -/
def laplaceScalar (G : Profile) (p : ProfilePoint) : ℝ :=
  2 * p.2.1 * partialS (partialS G) p + 2 * partialS G p + partialZ (partialZ G) p
/-- The Laplacian of `x_i` times a lifted profile, divided by `x_i`:
`2 s ∂_s² G + 4 ∂_s G + ∂_z² G`. -/
def laplaceWeighted (G : Profile) (p : ProfilePoint) : ℝ :=
  2 * p.2.1 * partialS (partialS G) p + 4 * partialS G p + partialZ (partialZ G) p

/-- The first Cartesian velocity component `-(x₀ B + x₁ F)`. -/
def componentX (B F : Profile) (t : ℝ) (x : ℝ^3) : ℝ :=
  -(x 0 * lift B t x + x 1 * lift F t x)
/-- The second Cartesian velocity component `x₀ F - x₁ B`. -/
def componentY (B F : Profile) (t : ℝ) (x : ℝ^3) : ℝ :=
  x 0 * lift F t x - x 1 * lift B t x

/-- Convention: radial velocity `-r B`, angular velocity `r F`, axial velocity `U`. -/
def velocity (B F U : Profile) : VelocityField :=
  fun w ↦ pack (componentX B F w.1 w.2) (componentY B F w.1 w.2) (lift U w.1 w.2)
/-- The pressure field lifted from a profile. -/
def pressure (P : Profile) : PressureField := fun w ↦ lift P w.1 w.2

/-- The spatial Jacobian of `velocity B F U` at a fixed time. -/
def velocityJacobian (B F U : Profile) (t : ℝ) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  packDerivative
    (-(x 0 • profileDerivative B t x + lift B t x • projection 0 +
      (x 1 • profileDerivative F t x + lift F t x • projection 1)))
    ((x 0 • profileDerivative F t x + lift F t x • projection 0) -
      (x 1 • profileDerivative B t x + lift B t x • projection 1))
    (profileDerivative U t x)

/-- The radial advection coefficient `B² - F² + 2 s B ∂_s B - U ∂_z B`. -/
def advectionRadial (B F U : Profile) (p : ProfilePoint) : ℝ :=
  (B p) ^ 2 - (F p) ^ 2 + 2 * p.2.1 * B p * partialS B p - U p * partialZ B p
/-- The angular advection coefficient `2 B F + 2 s B ∂_s F - U ∂_z F`. -/
def advectionAngular (B F U : Profile) (p : ProfilePoint) : ℝ :=
  2 * B p * F p + 2 * p.2.1 * B p * partialS F p - U p * partialZ F p
/-- The axial advection coefficient `-2 s B ∂_s U + U ∂_z U`. -/
def advectionAxial (B U : Profile) (p : ProfilePoint) : ℝ :=
  -2 * p.2.1 * B p * partialS U p + U p * partialZ U p

/-- The derivative of `s ↦ (s, 0, 0)` in the time direction. -/
def timeProfileJacobian : ℝ →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)
/-- The time derivative of a profile as a linear map on `ℝ`. -/
def timeProfileDerivative (G : Profile) (p : ProfilePoint) : ℝ →L[ℝ] ℝ :=
  (fderiv ℝ G p).comp timeProfileJacobian

/-- The time derivative map evaluated at `1` is `partialT`. -/
@[simp] theorem timeProfileDerivative_one (G : Profile) (p : ProfilePoint) :
    timeProfileDerivative G p 1 = partialT G p := rfl

/-- The radial residual coefficient multiplying `x₀` and `x₁` in the first two Cartesian components.
-/
def residualRadial (B F U P : Profile) (p : ProfilePoint) : ℝ :=
  -partialT B p + advectionRadial B F U p + laplaceWeighted B p + partialS P p
/-- The angular residual coefficient. -/
def residualAngular (B F U : Profile) (p : ProfilePoint) : ℝ :=
  -partialT F p + advectionAngular B F U p + laplaceWeighted F p
/-- The axial residual coefficient. -/
def residualAxial (B U P : Profile) (p : ProfilePoint) : ℝ :=
  partialT U p + advectionAxial B U p - laplaceScalar U p + partialZ P p

/-- The radial coefficient `B = ∂_z H / 2` of the curl field of `(H, K)`. -/
def fromPotentialB (H : Profile) (p : ProfilePoint) : ℝ := partialZ H p / 2
/-- The angular coefficient `F = -∂_s K` of the curl field of `(H, K)`. -/
def fromPotentialF (K : Profile) (p : ProfilePoint) : ℝ := -partialS K p
/-- The axial coefficient `U = H + s ∂_s H` of the curl field of `(H, K)`. -/
def fromPotentialU (H : Profile) (p : ProfilePoint) : ℝ := H p + p.2.1 * partialS H p

/-- The curl field of `(H, K)` is `velocity` with coefficients `fromPotentialB`,
`fromPotentialF` and `fromPotentialU`. -/
theorem velocity_from_potential_at (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    AxisymmetricFields.velocity H K (t, x) =
      velocity (fromPotentialB H) (fromPotentialF K) (fromPotentialU H) (t, x) := by
  ext i
  fin_cases i
  · change AxisymmetricFields.velocity H K (t, x) 0 = _
    rw [AxisymmetricFields.velocity_zero H K t x hH hK]
    simp [velocity, componentX, lift, fromPotentialB, fromPotentialF]
    ring
  · change AxisymmetricFields.velocity H K (t, x) 1 = _
    rw [AxisymmetricFields.velocity_one H K t x hH hK]
    simp [velocity, componentY, lift, fromPotentialB, fromPotentialF]
    ring
  · change AxisymmetricFields.velocity H K (t, x) 2 = _
    rw [AxisymmetricFields.velocity_two H K t x hH hK]
    simp [velocity, lift, fromPotentialU, profilePoint]

end NavierStokes.AxisymmetricResidual
