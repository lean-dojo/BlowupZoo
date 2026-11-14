/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Calculus.PhysicalCurl
import NavierStokes.Analysis.Periodic.Integration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import CAS.CEGA

/-!
# Smooth axisymmetric fields in Cartesian coordinates

Cartesian representatives of the axisymmetric fields of Section 4.1 of the paper, around (4.3)
to (4.5). Profiles are functions of `(t, s, z)` with the squared radial variable
`s = (x₀² + x₁²)/2` of (4.1). The velocity is the Euclidean curl of the potential
`(-(1/2) x₁ H, (1/2) x₀ H, K)`, so it is smooth whenever `H` and `K` are, and no division by the
radius appears, including at the axis.

## Main definitions

* `radialEnergy`: the squared radial variable `s`.
* `potential`, `velocity`: the vector potential and its curl.

## Main results

* `velocity_zero`, `velocity_one`, `velocity_two`: the velocity components.
* `contDiffOn_velocity`: the velocity is smooth when the profiles are.
* `divergence_velocity_on`: the velocity is divergence free.
* `velocity_on_axis`: on the axis the velocity is axial with value `H(t, 0, z)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.1: the Cartesian form (4.5) of an axisymmetric field; Section 5.4: the potential
  `A = (S/r²)(−x₂, x₁, 0)` and its curl.
-/

noncomputable section

namespace NavierStokes.AxisymmetricFields

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

/-- Profile coordinates `(t, s, z)` with `s = (x₀² + x₁²)/2`. -/
abbrev ProfilePoint := ℝ × (ℝ × ℝ)
/-- A scalar profile in the coordinates `(t, s, z)`. -/
abbrev Profile := ProfilePoint → ℝ

/-- The Cartesian coordinate projection `x ↦ x i` as a continuous linear map. -/
def projection (i : Fin 3) : ℝ^3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The coordinate projection evaluates the `i`th component. -/
@[simp] theorem projection_apply (i : Fin 3) (x : ℝ^3) : projection i x = x i := rfl

/-- The squared radial variable `s = (x₀² + x₁²)/2 = r²/2` of (4.1). -/
def radialEnergy (x : ℝ^3) : ℝ := (x 0 ^ 2 + x 1 ^ 2) / 2

/-- The profile point `(t, s(x), x₂)` of a space-time point. -/
def profilePoint (t : ℝ) (x : ℝ^3) : ProfilePoint := (t, (radialEnergy x, x 2))

/-- The derivative of a profile in the `s` direction. -/
def partialS (F : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ F p (0, (1, 0))
/-- The derivative of a profile in the `z` direction. -/
def partialZ (F : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ F p (0, (0, 1))

/-- The Cartesian vector potential `(-(1/2) x₁ H, (1/2) x₀ H, K)` built from two profiles. -/
def potential (H K : Profile) : VelocityField := fun w ↦
  ((-(1 / 2) : ℝ) * (w.2 1 * H (profilePoint w.1 w.2))) • coordinateVector 0 +
  ((1 / 2 : ℝ) * (w.2 0 * H (profilePoint w.1 w.2))) • coordinateVector 1 +
  K (profilePoint w.1 w.2) • coordinateVector 2

/-- The velocity field, the spatial curl of `potential H K`. -/
def velocity (H K : Profile) : VelocityField := SpatialCurl.spatialCurl (potential H K)

/-- The squared radial variable is nonnegative. -/
theorem radialEnergy_nonneg (x : ℝ^3) : 0 ≤ radialEnergy x := by cas

/-- The squared radial variable is smooth on all of space. -/
theorem contDiff_radialEnergy {n : WithTop ℕ∞} : ContDiff ℝ n radialEnergy := by cas

/-- The map `(t, x) ↦ (t, s(x), x₂)` is smooth. -/
theorem contDiff_profilePoint {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : SpaceTime ↦ profilePoint w.1 w.2) :=
  contDiff_fst.prodMk ((contDiff_radialEnergy.comp contDiff_snd).prodMk
    ((projection 2).contDiff.comp contDiff_snd))

/-- At a fixed time, `x ↦ (t, s(x), x₂)` is smooth. -/
theorem contDiff_profilePoint_slice (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (profilePoint t) :=
  contDiff_const.prodMk (contDiff_radialEnergy.prodMk (projection 2).contDiff)

/-- The derivative `v ↦ x₀ v₀ + x₁ v₁` of the squared radial variable at `x`. -/
def radialLinear (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ :=
  x 0 • projection 0 + x 1 • projection 1

/-- The derivative of the squared radial variable is `radialLinear x`. -/
private theorem hasFDerivAt_radialEnergy (x : ℝ^3) :
    HasFDerivAt radialEnergy (radialLinear x) x := by
  have h0 := (projection 0).hasFDerivAt (x := x)
  have h1 := (projection 1).hasFDerivAt (x := x)
  convert! ((h0.fun_mul h0).fun_add (h1.fun_mul h1)).mul_const (1 / 2 : ℝ) using 1
  · funext y
    simp only [radialEnergy, projection_apply]
    ring
  · ext v
    simp [radialLinear]
    ring

/-- The spatial derivative of `x ↦ (t, s(x), x₂)`. -/
def profileJacobian (x : ℝ^3) : ℝ^3 →L[ℝ] ProfilePoint :=
  (0 : ℝ^3 →L[ℝ] ℝ).prod ((radialLinear x).prod (projection 2))

/-- The spatial derivative of the profile point map is `profileJacobian x`. -/
private theorem hasFDerivAt_profilePoint (t : ℝ) (x : ℝ^3) :
    HasFDerivAt (profilePoint t) (profileJacobian x) x :=
  (hasFDerivAt_const t x).prodMk
    ((hasFDerivAt_radialEnergy x).prodMk (projection 2).hasFDerivAt)

/-- The spatial Jacobian of the profile point map, evaluated on a vector. -/
@[simp] theorem profileJacobian_apply (x v : ℝ^3) :
    profileJacobian x v = (0, (x 0 * v 0 + x 1 * v 1, v 2)) := by rfl

/-- The spatial derivative of `x ↦ F(t, s(x), x₂)`, computed by the chain rule. -/
def profileDerivative (F : Profile) (t : ℝ) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ :=
  (fderiv ℝ F (profilePoint t x)).comp (profileJacobian x)

/-- The chain rule for a profile composed with the profile point map. -/
theorem hasFDerivAt_profile_composition (F : Profile) (t : ℝ) (x : ℝ^3)
    (hF : DifferentiableAt ℝ F (profilePoint t x)) :
    HasFDerivAt (fun y ↦ F (profilePoint t y)) (profileDerivative F t x) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_profilePoint t x)

/-- The chain rule derivative expressed through `partialS` and `partialZ`. -/
theorem profileDerivative_apply (F : Profile) (t : ℝ) (x v : ℝ^3) :
    profileDerivative F t x v =
      (x 0 * v 0 + x 1 * v 1) * partialS F (profilePoint t x) +
        v 2 * partialZ F (profilePoint t x) := by
  unfold profileDerivative
  rw [ContinuousLinearMap.comp_apply, profileJacobian_apply]
  have hsplit : (0, (x 0 * v 0 + x 1 * v 1, v 2)) =
      (x 0 * v 0 + x 1 * v 1) • ((0, (1, 0)) : ProfilePoint) +
        v 2 • ((0, (0, 1)) : ProfilePoint) := by norm_num
  rw [hsplit, map_add, map_smul, map_smul]
  rfl

/-- The spatial derivative of the vector potential at a fixed time. -/
def potentialJacobian (H K : Profile) (t : ℝ) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  ((-(1 / 2) : ℝ) •
    (x 1 • profileDerivative H t x + H (profilePoint t x) • projection 1)).smulRight
      (coordinateVector 0) +
  ((1 / 2 : ℝ) •
    (x 0 • profileDerivative H t x + H (profilePoint t x) • projection 0)).smulRight
      (coordinateVector 1) +
  (profileDerivative K t x).smulRight (coordinateVector 2)

/-- The vector potential has spatial derivative `potentialJacobian H K t x`. -/
private theorem hasFDerivAt_potential (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    HasFDerivAt (fun y ↦ potential H K (t, y)) (potentialJacobian H K t x) x := by
  have hHv := hasFDerivAt_profile_composition H t x hH
  have hKv := hasFDerivAt_profile_composition K t x hK
  exact ((((projection 1).hasFDerivAt.mul hHv).const_mul (-(1 / 2))).smul_const
      (coordinateVector 0)).add
    (((((projection 0).hasFDerivAt.mul hHv).const_mul (1 / 2)).smul_const
      (coordinateVector 1))) |>.add (hKv.smul_const (coordinateVector 2))

/-- The first velocity component is `-x₀ ∂_z H / 2 + x₁ ∂_s K`. -/
theorem velocity_zero (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 0 =
      -x 0 * partialZ H (profilePoint t x) / 2 + x 1 * partialS K (profilePoint t x) := by
  change (Core.SpatialCurl.curlLinear (fderiv ℝ (fun y ↦ potential H K (t, y)) x)) 0 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, Core.SpatialCurl.curlLinear_apply_zero]
  simp [potentialJacobian, profileDerivative_apply, coordinateVector]
  ring

/-- The second velocity component is `-x₁ ∂_z H / 2 - x₀ ∂_s K`. -/
theorem velocity_one (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 1 =
      -x 1 * partialZ H (profilePoint t x) / 2 - x 0 * partialS K (profilePoint t x) := by
  change (Core.SpatialCurl.curlLinear (fderiv ℝ (fun y ↦ potential H K (t, y)) x)) 1 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, Core.SpatialCurl.curlLinear_apply_one]
  simp [potentialJacobian, profileDerivative_apply, coordinateVector]
  ring

/-- The axial velocity component is `H + s ∂_s H`. -/
theorem velocity_two (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 2 =
      H (profilePoint t x) + radialEnergy x * partialS H (profilePoint t x) := by
  change (Core.SpatialCurl.curlLinear (fderiv ℝ (fun y ↦ potential H K (t, y)) x)) 2 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, Core.SpatialCurl.curlLinear_apply_two]
  simp only [Fin.isValue, potentialJacobian, one_div, smul_add, neg_smul, coordinateVector,
    add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, profileDerivative_apply,
    PiLp.single_eq_same, mul_one, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
    mul_zero, add_zero, Fin.reduceEq, zero_mul, smul_eq_mul, projection_apply, neg_zero,
    PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, zero_add, zero_ne_one]
  unfold radialEnergy
  ring

/-- Smoothness may be required only on a prescribed set of times. -/
theorem contDiffOn_potential {H K : Profile} {times : Set ℝ} {n : WithTop ℕ∞}
    (hH : ContDiffOn ℝ n H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ n K (times ×ˢ (univ : Set (ℝ × ℝ)))) :
    ContDiffOn ℝ n (potential H K) (times ×ˢ (univ : Set ℝ^3)) := by
  have hm : MapsTo (fun w : SpaceTime ↦ profilePoint w.1 w.2)
      (times ×ˢ (univ : Set ℝ^3)) (times ×ˢ (univ : Set (ℝ × ℝ))) := by
    intro w hw
    exact ⟨hw.1, mem_univ _⟩
  have h0 : ContDiffOn ℝ n (fun w : SpaceTime ↦ w.2 0) (times ×ˢ univ) :=
    ((projection 0).contDiff.comp contDiff_snd).contDiffOn
  have h1 : ContDiffOn ℝ n (fun w : SpaceTime ↦ w.2 1) (times ×ˢ univ) :=
    ((projection 1).contDiff.comp contDiff_snd).contDiffOn
  have hHv := hH.comp contDiff_profilePoint.contDiffOn hm
  have hKv := hK.comp contDiff_profilePoint.contDiffOn hm
  exact (((contDiffOn_const.mul (h1.mul hHv)).smul contDiffOn_const).add
    ((contDiffOn_const.mul (h0.mul hHv)).smul contDiffOn_const)).add
    (hKv.smul contDiffOn_const)

/-- The velocity is `C^m` on a time slab when the profiles are `C^n` there with `m + 1 ≤ n`. -/
theorem contDiffOn_velocity {H K : Profile} {times : Set ℝ} {m n : WithTop ℕ∞}
    (hH : ContDiffOn ℝ n H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ n K (times ×ˢ (univ : Set (ℝ × ℝ)))) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (velocity H K) (times ×ˢ (univ : Set ℝ^3)) :=
  SpatialCurl.contDiffOn_spatialCurl (contDiffOn_potential hH hK) hmn

/-- The velocity of profiles that are `C²` on a time slab is divergence free on that slab. -/
theorem divergence_velocity_on {H K : Profile} {times : Set ℝ}
    (hH : ContDiffOn ℝ 2 H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ 2 K (times ×ˢ (univ : Set (ℝ × ℝ))))
    {t : ℝ} (ht : t ∈ times) (x : ℝ^3) : spatialDivergence (velocity H K) t x = 0 :=
  SpatialCurl.spatialDivergence_spatialCurl_on (contDiffOn_potential hH hK) ht x

/-- On the axis the field is purely axial with value `H(t,0,z)`, with no
limit or removable-singularity argument required. -/
theorem velocity_on_axis (H K : Profile) (t : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    velocity H K (t, x) = H (t, (0, x 2)) • coordinateVector 2 := by
  ext i
  fin_cases i
  · change velocity H K (t, x) 0 = (H (t, (0, x 2)) • coordinateVector 2) 0
    rw [velocity_zero H K t x hH hK]
    simp [hx0, hx1, coordinateVector]
  · change velocity H K (t, x) 1 = (H (t, (0, x 2)) • coordinateVector 2) 1
    rw [velocity_one H K t x hH hK]
    simp [hx0, hx1, coordinateVector]
  · change velocity H K (t, x) 2 = (H (t, (0, x 2)) • coordinateVector 2) 2
    rw [velocity_two H K t x hH hK]
    simp [profilePoint, radialEnergy, hx0, hx1, coordinateVector]

/-- The Cartesian cylinder cut out by bounds on `s` and `z` is compact. -/
theorem isCompact_cylinder (R Z : ℝ) :
    IsCompact {x : ℝ^3 | radialEnergy x ≤ R ∧ |x 2| ≤ Z} := by
  have hc : IsClosed {x : ℝ^3 | radialEnergy x ≤ R ∧ |x 2| ≤ Z} :=
    (isClosed_le (contDiff_radialEnergy (n := 0)).continuous continuous_const).inter
      (isClosed_le (projection 2).continuous.abs continuous_const)
  apply (isCompact_closedBall (0 : ℝ^3) (Real.sqrt (2 * R + Z ^ 2))).of_isClosed_subset hc
  intro x hx
  have hz : (x 2) ^ 2 ≤ Z ^ 2 := by
    have hZ : 0 ≤ Z := (abs_nonneg (x 2)).trans hx.2
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 2)) hZ).2 hx.2
  have hs : (∑ i : Fin 3, (x i) ^ 2) ≤ 2 * R + Z ^ 2 := by
    rw [Fin.sum_univ_three]
    have hr := hx.1
    dsimp [radialEnergy] at hr
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simpa only [Real.norm_eq_abs, sq_abs] using hs

end NavierStokes.AxisymmetricFields
