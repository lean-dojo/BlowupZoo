/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.SupportTransport
public import PDE.Analysis.Calculus.SmoothFamily
public import PDE.Hyperbolic.Transport.QuadrantFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Particle fields of the rescaled system

## Motivation

The energy estimates follow the solution along characteristics. The rescaled velocity of the
cylinder is defined slice by slice and has a coefficient that is singular on the axis of the
cylinder. Which velocity field, regular in space and time, has the same characteristics where
the solution lives? (step 4 of the Euler outline, Part I, Sections 6.4-6.5; questions
`bb-steps` and `bb-euler`)

## The idea

The rescaled class `IsRescaledSolutionOn` gives the stream function slice by slice, with no
regularity in time, and the raw rescaled velocity has the totalized coefficient `C_l / r`, which
is not continuous across the axis `r = 0`. The transport equations of the stability argument
(Chen and Hou, Part I, Sections 6.4-6.5) are solved along the characteristics of `c_l x + u_tot`,
and differentiating the temperature equation in space needs `∇u_tot` jointly continuous in space
and time. Both are statements about a particle field: a field that is a smooth family of order
two, Lipschitz in space on compact time intervals, tangent to the wall `y = 0` and to the line
`x = 0`, and equal to the transport field `c_l x + u_tot` on the closed upper half-plane inside the
disc of radius `1 / (8 C_l)`, which contains the support of the solution under the support
assumption of the bootstrap.

## Main results

* `IsRescaledParticleField sol scale cl T v` (definition): the particle field on the life span
  `[0, T)`.
* `IsRescaledParticleField.exists_isTangentLipschitzField`: the particle field is a tangent
  Lipschitz field on the closed quadrant over every compact interval of the life span, so it has
  backward characteristics that stay in the open quadrant (all particle fields).
* `IsRescaledParticleField.partialDeriv_rescaledVelocity_zero_zero`,
  `IsRescaledParticleField.continuousOn_vorticityRate`: the strain `∂ₓu_tot,0(0)` of the rescaled
  velocity at the origin is a derivative of the particle field, so the rate
  `c_ω = c_l / 2 + ∂ₓu_tot,0(0)` of the normalization is continuous when `c_l` is (all particle
  fields).
* `rescaledVelocity_apply_zero_eq_zero`: the first component of the rescaled velocity of a stream
  function odd in `x` vanishes on the line `x = 0`;
  `differentiableAt_rescaledVelocity_apply_zero`, `differentiableAt_rescaledVelocity_apply`: the
  components are differentiable where `r ≠ 0` (all `C²` stream functions).

## Relations

The transport field `transportField` and the support control of the rescaled system are in
`SupportTransport.lean`. Smooth families and tangent Lipschitz fields with their backward
characteristics are those of PDEAtlas.

`IsWallNormalizationSetting.isRescaledParticleField` (`WallHistory.lean`) builds a particle
field for the normalized rescaling of a solution near the wall, so the definition has an
instance for every such solution. Twelve modules use the particle field: the characteristics
(`InnerCharacteristics.lean`, `FarFieldCharacteristics.lean`), the equations along them
(`StateEvolution.lean`, `RemainderTendency.lean`, `HolderComponents.lean`,
`StrainForcingIdentity.lean`), the jets at the wall point (`OriginJetEvolution.lean`) and the
axis (`TemperatureAxis.lean`). `differentiableAt_rescaledVelocity_apply` is used in twelve
modules of the comparisons.

## What stays open

Nothing in this module. The existence of a particle field is not proved here; see
`WallHistory.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.13), (6.69) and Sections
  6.4-6.5.
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis PDE.Analysis.ODE
  PDE.Hyperbolic.Transport
open Boussinesq.HalfPlane (lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

/-- **A particle field of the rescaled system** on the life span `[0, T)`: on every `[0, t₁]` of
the life span it is jointly continuous and uniformly Lipschitz in space and a smooth family of
order two; it is tangent to the wall `y = 0` and, on the closed upper half-plane, to the line
`x = 0`; and on the closed upper half-plane inside the disc of radius `1 / (8 C_l)` it is the
transport field `c_l x + u_tot` of the rescaled equations. -/
structure IsRescaledParticleField (sol : VorticityStreamFields) (scale cl : ℝ → ℝ) (T : ℝ≥0∞)
    (v : ℝ → ℝ^2 → ℝ^2) : Prop where
  /-- Joint continuity and a uniform Lipschitz bound on compact intervals of the life span. -/
  lipschitz : ∀ t₁ ∈ lifeSpan T, ∃ K : ℝ≥0, IsLipschitzFieldOn v 0 t₁ K
  /-- The spatial derivatives of orders at most two are jointly continuous. -/
  smooth : ∀ t₁ ∈ lifeSpan T, IsSmoothFamilyOn 2 v (Icc 0 t₁)
  /-- Tangency to the wall. -/
  tangent_wall : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, x 1 = 0 → v t x 1 = 0
  /-- Tangency to the line `x = 0` on the closed upper half-plane. -/
  tangent_axis : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 → x 0 = 0 → v t x 0 = 0
  /-- The particle field is the transport field near the support. -/
  eq_transportField : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ < 1 / (8 * scale t) →
    v t x = transportField sol scale cl t x

/-- **Tangency to the line `x = 0`**: if the stream function is odd in `x` on the closed upper
half-plane and differentiable at a point of the line `x = 0` with `y ≥ 0`, the first component
`u = -φ_y + (C_l / r) φ` of the rescaled velocity vanishes there: `φ = 0` on the half-line, so
`φ = 0` and `φ_y = 0` at the point. -/
theorem rescaledVelocity_apply_zero_eq_zero {c : ℝ} {φ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd φ)
    {x : ℝ^2} (hd : DifferentiableAt ℝ φ x) (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) :
    rescaledVelocity c φ x 0 = 0 := by
  have hσ : ∀ y : ℝ^2, y 0 = 0 → coordinateReflection (0 : Fin 2) y = y := fun y hy ↦ by
    ext i
    fin_cases i
    · simp [coordinateReflection_apply_same, hy]
    · simp
  have hzero : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → φ y = 0 := fun y hy0 hy1 ↦ by
    have := hodd y hy1
    rw [hσ y hy0] at this
    linarith
  set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he
  have hline : HasDerivWithinAt (fun τ : ℝ ↦ φ (x + τ • e)) (fderiv ℝ φ x e) (Ici 0) 0 :=
    (HasFDerivAt.hasLineDerivAt (DifferentiableAt.hasFDerivAt hd) e).hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun τ : ℝ ↦ φ (x + τ • e)) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr (fun τ hτ ↦ ?_) ?_
    · refine hzero _ (by simp [e, hx0]) ?_
      have : (0 : ℝ) ≤ τ := hτ
      simp [e]
      linarith
    · simp [hzero x hx0 hx1]
  have h1 : fderiv ℝ φ x e = 0 := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hline hconst
  have h1' : (∂[(1 : Fin 2)] φ) x = 0 := h1
  simp [rescaledVelocity, h1', hzero x hx0 hx1]

/-- The first component `u = -φ_y + (C_l / r) φ` of the rescaled velocity of a `C²` stream
function is differentiable where the radius `r = 1 - C_l y` does not vanish. -/
theorem differentiableAt_rescaledVelocity_apply_zero {c : ℝ} {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : radius c x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ rescaledVelocity c φ y 0) x := by
  have hφ1 : Differentiable ℝ (fun y ↦ (∂[(1 : Fin 2)] φ) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) hφ).differentiable one_ne_zero
  have hr : DifferentiableAt ℝ (radius c) x :=
    (differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const c).mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
  have heq : (fun y ↦ rescaledVelocity c φ y 0) =
      fun y ↦ -(∂[(1 : Fin 2)] φ) y + c / radius c y * φ y := by
    funext y
    simp [rescaledVelocity]
  rw [heq]
  have hinv : DifferentiableAt ℝ (fun y ↦ c / radius c y) x := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const c).mul (hr.inv hx)
  exact (hφ1 x).neg.add (hinv.mul ((hφ.differentiable (by norm_num)) x))

/-- The two components of the rescaled velocity of a `C²` stream function are differentiable where
the radius `r = 1 - C_l y` does not vanish. -/
theorem differentiableAt_rescaledVelocity_apply {c : ℝ} {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : radius c x ≠ 0) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ rescaledVelocity c φ y j) x := by
  fin_cases j
  · exact differentiableAt_rescaledVelocity_apply_zero hφ hx
  · have e : (fun y ↦ rescaledVelocity c φ y 1) = ∂[(0 : Fin 2)] φ := by
      funext y; simp [rescaledVelocity]
    simp only [Fin.mk_one]
    rw [e]
    exact (hφ.partialDeriv 0 (k := 1)).differentiable (by norm_num) x

namespace IsRescaledParticleField

variable {sol : VorticityStreamFields} {scale cl : ℝ → ℝ} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}

/-- **The particle field is a tangent Lipschitz field** on the closed quadrant over every interval
`[a, b]` with `0 ≤ a` and `b` in the life span. -/
theorem exists_isTangentLipschitzField (h : IsRescaledParticleField sol scale cl T v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ∈ lifeSpan T) :
    ∃ K : ℝ≥0, IsTangentLipschitzField univ v a b K := by
  obtain ⟨K, hK⟩ := h.lipschitz b hb
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hlife : ∀ t ∈ Icc a b, t ∈ lifeSpan T := fun t ht ↦
    Boussinesq.HalfPlane.Icc_subset_lifeSpan hb (hsub ht)
  refine ⟨K, ⟨fun x _ ↦ ?_, fun t ht ↦ (hK.lipschitzWith t (hsub ht)).lipschitzOnWith,
    fun t ht x hx j _ hxj ↦ ?_⟩⟩
  · exact (hK.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨hsub ht, mem_univ _⟩).mono subset_rfl
  · have hx1 : 0 ≤ x 1 := hx 1 (mem_univ _)
    fin_cases j
    · exact h.tangent_axis t (hlife t ht) x hx1 hxj
    · exact h.tangent_wall t (hlife t ht) x hxj

/-- **The strain of the rescaled velocity at the origin is a derivative of the particle field**:
`∂ₓu_tot,0(0) = ∂ₓv₀(t, 0) - c_l(t)`. -/
theorem partialDeriv_rescaledVelocity_zero_zero (h : IsRescaledParticleField sol scale cl T v)
    {t : ℝ} (ht : t ∈ lifeSpan T) (hpos : 0 < scale t)
    (hφ : ContDiff ℝ 2 (fun q ↦ sol.streamFunction q t)) (hv : DifferentiableAt ℝ (v t) 0) :
    (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) y 0))
        0 = fderiv ℝ (v t) 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 - cl t := by
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set g₁ : ℝ^2 → ℝ := fun y ↦ rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) y 0
  set g₂ : ℝ^2 → ℝ := fun y ↦ v t y 0 - cl t * y 0
  have hd₁ : DifferentiableAt ℝ g₁ 0 :=
    differentiableAt_rescaledVelocity_apply_zero hφ (by simp [radius])
  have hp : HasFDerivAt (fun y : ℝ^2 ↦ y 0) (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt
  have hv₀ : HasFDerivAt (fun y ↦ v t y 0)
      ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).comp (fderiv ℝ (v t) 0)) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.comp 0 hv.hasFDerivAt
  have hd₂ : HasFDerivAt g₂ ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).comp
      (fderiv ℝ (v t) 0) - cl t • (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ)) 0 :=
    hv₀.sub (hp.const_mul (cl t))
  -- the two functions agree on the wall near the origin
  have hr : 0 < 1 / (8 * scale t) := by positivity
  have heq : (fun s : ℝ ↦ g₁ (0 + s • e)) =ᶠ[𝓝 0] fun s ↦ g₂ (0 + s • e) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    have hx1 : (0 + s • e) 1 = 0 := by simp [e]
    have hxn : ‖(0 : ℝ^2) + s • e‖ < 1 / (8 * scale t) := by
      rw [zero_add, norm_smul, PiLp.norm_single, norm_one, mul_one]
      simpa [Real.dist_eq] using hs
    have hvx := h.eq_transportField t ht _ hx1.ge hxn
    simp only [g₁, g₂, hvx, transportField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h₁ : HasLineDerivAt ℝ g₁ (fderiv ℝ g₁ 0 e) 0 e :=
    HasFDerivAt.hasLineDerivAt (DifferentiableAt.hasFDerivAt hd₁) e
  have h₂ := HasFDerivAt.hasLineDerivAt hd₂ e
  have huniq := (HasDerivAt.congr_of_eventuallyEq h₂ heq).unique h₁
  change fderiv ℝ g₁ 0 e = _
  rw [← huniq]
  simp [e]

/-- **The vorticity rate is continuous** on `[0, t₁]` when the spatial rate is: by the
normalization `c_ω = c_l / 2 + ∂ₓu_tot,0(0)` and `partialDeriv_rescaledVelocity_zero_zero`. -/
theorem continuousOn_vorticityRate (h : IsRescaledParticleField sol scale cl T v)
    {cω cθ : ℝ → ℝ} (hsol : IsRescaledSolutionOn sol scale cl cω cθ (lifeSpan T)) {t₁ : ℝ}
    (ht₁ : t₁ ∈ lifeSpan T) (hcl : ContinuousOn cl (Icc 0 t₁)) : ContinuousOn cω (Icc 0 t₁) := by
  have hsub := Boussinesq.HalfPlane.Icc_subset_lifeSpan ht₁
  have hs := h.smooth t₁ ht₁
  have hD : ContinuousOn (fun q : ℝ × ℝ^2 ↦ fderiv ℝ (v q.1) q.2) (Icc 0 t₁ ×ˢ univ) :=
    isSmoothFamilyOn_zero_iff.mp (isSmoothFamilyOn_succ_iff.mp (hs.mono (n := 1) (by norm_num))).2.2
  have hD0 : ContinuousOn (fun t ↦ fderiv ℝ (v t) 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
      (Icc 0 t₁) := by
    have hc := hD.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht ↦ ⟨ht, mem_univ (0 : ℝ^2)⟩)
    exact ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.comp_continuousOn
      (hc.clm_apply continuousOn_const))
  refine ((hcl.div_const 2).add (hD0.sub hcl)).congr fun t ht ↦ ?_
  have htL := hsub ht
  have hφ := hsol.regularity.streamFunction_spatial_contDiff htL
  have hv : DifferentiableAt ℝ (v t) 0 := (hs.contDiff ht).differentiable (by norm_num) 0
  rw [(hsol.normalization t htL).2.2.1,
    h.partialDeriv_rescaledVelocity_zero_zero htL (hsol.scale_pos t htL) hφ hv]
  simp only [Pi.add_apply, Pi.sub_apply]

end IsRescaledParticleField

end Euler.BoundaryBlowup
