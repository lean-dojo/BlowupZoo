/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyConcreteOperators.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.CoordinateDirection
public import Euler.Torus.Hierarchy.SmoothProfiles

/-!
# The operators of the expansion on smooth profiles

Smooth profiles `f(t, a, s)` on the slab `[0, T] × ℝ³ × ℝ` are differentiated within the slab, in
directions that are themselves profiles.
`TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators` collects the operators for a coframe
`G`, a matrix `M` and a wave vector `κ`: `∂ₜ + M`, the label gradient `d`, the phase gradient
`κ ∂ₛ`, the two advections and the phase mean. `Euler.Torus.Hierarchy.PeriodicProfiles` and
`Euler.Torus.Hierarchy.TwistedProfiles` restrict them to the profiles of period one and to those
invariant under the lattice shifts.

## Motivation

What are, concretely, the operators of the finite expansion? The algebra of Proposition 5.4 of
the paper is proved for abstract linear operators (`Euler.Torus.Hierarchy.Cancellation`). This
module defines the actual ones on the smooth profiles `f(t, a, s)` on the slab
`[0, T] × ℝ³ × ℝ`: the material derivative `∂ₜ + M`, the coframe derivatives, that is the label
gradient `d = (D_a X)⁻ᵀ ∇_a` and the label advection `(Z·d)`, the phase gradient `κ ∂ₛ`, the phase
advection `(Z·κ) ∂ₛ` and the phase mean. These are the operators of Sections 3.1, 5.4 and 5.5.
With them the residual identity (5.29) is an identity between smooth functions, the one that
makes each stage of the construction of Theorem 1.1 an approximate solution.

## The idea

Each operator is a derivative of the profile within the closed slab, in a direction that is
itself a smooth profile, followed by a pointwise linear operation. For the time derivative the
direction is `(1, 0, 0)`. For a label derivative it is `(0, G e, 0)`: the coframe `G` stands for
the Jacobian `(D_a X)⁻¹` of the inverse label map, so that a derivative in the Eulerian direction
`e` is the label derivative in the direction `G e`. For the phase the direction is `(0, 0, 1)`,
and the result is multiplied by the wave vector `κ` in the gradient and by `κ·Z` in the
advection. Derivatives are taken within the slab, so the time derivative is one-sided at the two
ends of `[0, T]`. The phase mean of a profile is the integral over one period,
`∫₀¹ f(t, a, s) ds`, as a profile that is constant in the phase.

## Main results

* **definition** `TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators`: the six
  operators for a coframe profile `G`, a matrix profile `M` and a wave vector profile `κ`, as a
  `TorusEuler.HierarchyOperators`: `material = ∂ₜ + M`, `labelGrad = d`, `phaseGrad = κ ∂ₛ`,
  `labelAdv (Z, f) = (Z·d) f`, `phaseAdv (Z, f) = (Z·κ) ∂ₛf`, `average` the phase mean.
* **definition** `TorusEuler.HierarchySmoothProfile.labelGradient`: the label gradient `d q` of a
  scalar profile, with components the derivatives of `q` in the label directions `G e_i`.
* **definition** `TorusEuler.HierarchySmoothProfile.phaseGradient`: the phase gradient
  `(∂ₛq) κ` of a scalar profile.
* **definition** `TorusEuler.HierarchySmoothProfile.labelDirections`: the direction `(0, G Z, 0)`
  of the label advection by `Z`.
* **definition** `TorusEuler.HierarchySmoothProfile.phaseDirections`: the direction
  `(0, 0, κ·Z)` of the phase advection by `Z`.
* **definition** `TorusEuler.HierarchySmoothProfile.profilePhaseAverage`: the phase mean as a
  linear map on smooth profiles.
* **lemma** `TorusEuler.HierarchySmoothProfile.profilePhaseAverage_eq_self_of_independent`: a
  smooth profile that is constant in the phase on the slab equals its phase mean.
* **lemma** `TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators_material_apply`: at a
  point `x` of the slab, `material u` is the derivative of `u` within the slab in the direction
  `(1, 0, 0)` plus `M(x) u(x)`.

## Relations

The profile space, the derivative within the slab and the maps
`TorusEuler.HierarchySmoothProfile.derivativeAlong`, `TorusEuler.HierarchySmoothProfile.advect`
and `TorusEuler.HierarchySmoothProfile.applyField` come from `Euler.Torus.Hierarchy.SmoothProfiles`,
and the phase mean `TorusEuler.phaseMean` from `Euler.Torus.Phase.Calculus`.
`Euler.Torus.Hierarchy.PeriodicProfiles` and `Euler.Torus.Hierarchy.TwistedProfiles` restrict
these operators to the profiles of period one and to the profiles that are invariant under the
lattice shifts (`TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators`).
`Euler.Torus.Hierarchy.ConcreteTransverse` and `Euler.Torus.Hierarchy.ConcreteMean` read the two
equations of a level with them, and `Euler.Torus.Hierarchy.PhysicalGraph` shows that on the
transported graph they are the Eulerian operators of the paper.

## What stays open

The coframe `G`, the matrix `M` and the wave vector `κ` are arbitrary smooth profiles here.
Nothing relates them to a flow. The geometry of a parent supplies `G = (D_a X)⁻¹`,
`M = (∇U)∘X` and `κ = (D_a X)⁻ᵀ k` (`Euler.Torus.Hierarchy.ParentGeometry`). No estimate is proved
in this module.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

namespace HierarchySmoothProfile

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "SP" => HierarchySmoothProfile T ℝ
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)
local notation "Directions" => HierarchySmoothProfile T HierarchyProfilePoint

/-- The inclusion `d ↦ (0, d, 0)` of the label directions into the directions of a profile
point. -/
def labelInclusion : Vec3 →L[ℝ] HierarchyProfilePoint :=
  (inr ℝ ℝ (Vec3 × ℝ)).comp (inl ℝ Vec3 ℝ)

/-- The inclusion `c ↦ (0, 0, c)` of the phase direction into the directions of a profile
point. -/
def phaseInclusion : ℝ →L[ℝ] HierarchyProfilePoint :=
  (inr ℝ ℝ (Vec3 × ℝ)).comp (inr ℝ Vec3 ℝ)

/-- The coframe sends an Eulerian direction into the label component
of a profile derivative.

For a coframe profile `G` and a vector profile `u`, this is the profile of directions
`(0, G u, 0)`. A derivative of a profile in this direction is the label advection `(u·d)` of the
paper when `G` is the Jacobian of the inverse label map. -/
def labelDirections (G : VPmap) : VP →ₗ[ℝ] Directions :=
  (map labelInclusion).comp (applyField G)

/-- At a point `x` of the slab, the label direction of `u` is `(0, G(x) u(x), 0)`. -/
theorem labelDirections_apply (G : VPmap) (u : VP) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) :
    (labelDirections G u).val x = (0, G.val x (u.val x), 0) := by
  simp only [labelDirections, LinearMap.comp_apply, map_apply _ _ hx, applyField_eval _ _ hx]
  rfl

/-- The fast direction is the contraction of the advecting field with
the transported covector.

For a wave vector profile `κ` and a vector profile `u`, this is the profile of directions
`(0, 0, κ·u)`. A derivative of a profile in this direction is the phase advection
`(u·κ) ∂ₛ` of the paper. It vanishes when `u` is perpendicular to `κ`. -/
def phaseDirections (κ : VP) : VP →ₗ[ℝ] Directions :=
  (map phaseInclusion).comp (applyField (map (innerSL ℝ) κ))

/-- At a point `x` of the slab, the phase direction of `u` is `(0, 0, κ(x)·u(x))`. -/
theorem phaseDirections_apply (κ u : VP) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) :
    (phaseDirections κ u).val x = (0, 0, ⟪κ.val x, u.val x⟫_ℝ) := by
  simp only [phaseDirections, LinearMap.comp_apply, map_apply _ _ hx, applyField_eval _ _ hx]
  rfl

/-- The three scalar coframe derivatives form the Eulerian label gradient.

For a scalar profile `q` this is the vector profile `d q` whose component `i` is the derivative
of `q` in the label direction `G e_i`. With `G = (D_a X)⁻¹` it is `(D_a X)⁻ᵀ ∇_a q`, the operator
`d` of Section 3.1 (`labelGradient_eq_adjoint_gradient`). It is the pressure term `d q̄` of the
mean equation and the term `d𝗽` of the sources. -/
def labelGradient (hT : 0 < T) (G : VPmap) : SP →ₗ[ℝ] VP :=
  ∑ i : Fin 3, (map (toSpanSingleton ℝ (coordinateDirection i))).comp
    (derivativeAlong hT (labelDirections G (constant (coordinateDirection i))))

/-- At a point `x` of the slab, the label gradient of `q` is the vector whose component `i` is the
derivative of `q` within the slab in the label direction `G(x) e_i`. -/
theorem labelGradient_apply (hT : 0 < T) (G : VPmap) (q : SP)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (labelGradient hT G q).val x = ∑ i : Fin 3,
      fderivWithin ℝ q.val (hierarchyProfileSlab T) x (0, G.val x (coordinateDirection i), 0) •
        coordinateDirection i := by
  simp only [labelGradient, LinearMap.sum_apply]
  change (∑ i : Fin 3, (map (toSpanSingleton ℝ (coordinateDirection i))
    (derivativeAlong hT (labelDirections G (constant (coordinateDirection i))) q)).val) x = _
  simp only [Finset.sum_apply, map_apply _ _ hx, derivativeAlong_apply _ _ _ hx,
    labelDirections_apply _ _ hx, constant_apply _ hx, toSpanSingleton_apply]

/-- The fast scalar derivative of the pressure multiplies the transported covector.

For a scalar profile `q` this is the vector profile `(∂ₛq) κ`, the term `κ ∂ₛ𝗽` of the transverse
equation (5.15). -/
def phaseGradient (hT : 0 < T) (κ : VP) : SP →ₗ[ℝ] VP :=
  (applyField (map (smulRightL ℝ ℝ ℝ ℝ Vec3 (ContinuousLinearMap.id ℝ ℝ)) κ)).comp
    (derivativeAlong hT (constant (0, 0, 1)))

/-- At a point `x` of the slab, the phase gradient of `q` is the phase derivative of `q` times
the wave vector `κ(x)`. -/
theorem phaseGradient_apply (hT : 0 < T) (κ : VP) (q : SP)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (phaseGradient hT κ q).val x =
      fderivWithin ℝ q.val (hierarchyProfileSlab T) x (0, 0, 1) • κ.val x := by
  simp only [phaseGradient, LinearMap.comp_apply, applyField_eval _ _ hx, map_apply _ _ hx,
    derivativeAlong_apply _ _ _ hx, constant_apply _ hx]
  rfl

/-- The phase mean of a smooth profile, as a function of the point `(t, a, s)` that does not
depend on `s`, is smooth on the slab. -/
theorem contDiffOn_profilePhaseAverage (hT : 0 < T) (f : VP) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint => phaseMean (fun s => f.val (x.1, x.2.1, s)))
      (hierarchyProfileSlab T) := by
  let S : Set (ℝ × Vec3) := Icc 0 T ×ˢ univ
  let F (p : ℝ × Vec3) (s : ℝ) := f.val (p.1, p.2, s)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (S ×ˢ (univ : Set ℝ)) :=
    (smooth f).comp (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd))
      (fun z hz => ⟨hz.1.1, mem_univ _⟩)
  exact (contDiffOn_phaseMean ((convex_Icc 0 T).prod convex_univ)
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hF).comp
      (f := fun x : HierarchyProfilePoint => (x.1, x.2.1))
      (contDiffOn_fst.prodMk contDiffOn_snd.fst) (fun z hz => ⟨hz.1, mem_univ _⟩)

private theorem continuous_profilePhase (f : VP) {t : ℝ} {a : Vec3} (ht : t ∈ Icc 0 T) :
    Continuous (fun s => f.val (t, a, s)) :=
  (smooth f).continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ => ⟨ht, mem_univ _⟩)

/-- Averaging the actual unit-period phase yields a smooth phase-independent profile.

For a smooth profile `f` this is the profile `(t, a, s) ↦ ∫₀¹ f(t, a, σ) dσ`, linear in `f`. It is
the average `⟨f⟩` of the paper, which splits each source of the expansion into the source of the
mean equation and the source of the transverse equation. -/
def profilePhaseAverage (hT : 0 < T) : VP →ₗ[ℝ] VP where
  toFun f := ofSmooth _ (contDiffOn_profilePhaseAverage hT f)
  map_add' f g := by
    apply ext
    intro x hx
    simp only [ofSmooth_apply _ hx, Submodule.coe_add, Pi.add_apply]
    exact phaseMean_add (continuous_profilePhase f hx.1) (continuous_profilePhase g hx.1)
  map_smul' c f := by
    apply ext
    intro x hx
    simp only [ofSmooth_apply _ hx, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    exact phaseMean_const_smul _ _

/-- At a point `(t, a, s)` of the slab, the phase average of `f` is `∫₀¹ f(t, a, σ) dσ`. -/
theorem profilePhaseAverage_apply (hT : 0 < T) (f : VP) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) :
    (profilePhaseAverage hT f).val x = phaseMean (fun s => f.val (x.1, x.2.1, s)) :=
  ofSmooth_apply (contDiffOn_profilePhaseAverage hT f) hx

/-- A smooth profile that is constant in the phase at every time of the slab and every label
equals its phase average. This is the property `average B = B` of the means of the expansion; the
modules that build mean outputs use it. The proof is the mean of a constant. -/
theorem profilePhaseAverage_eq_self_of_independent (hT : 0 < T) (f : VP)
    (h : ∀ x ∈ hierarchyProfileSlab T, ∀ s : ℝ, f.val (x.1, x.2.1, s) = f.val x) :
    profilePhaseAverage hT f = f := by
  apply ext
  intro x hx
  rw [profilePhaseAverage_apply hT f hx, show (fun s => f.val (x.1, x.2.1, s)) =
    (fun _ : ℝ => f.val x) from funext (h x hx), phaseMean_const]

/-- The actual profile operators in (5.20) and (5.25) on a closed time slab.

For smooth profiles `G` (coframe), `M` (matrix) and `κ` (wave vector), the fields are
`material = ∂ₜ + M`, `labelGrad = d`, `phaseGrad = κ ∂ₛ`, `labelAdv (Z, f) = (Z·d) f`,
`phaseAdv (Z, f) = (Z·κ) ∂ₛf` and `average`, the phase mean. In the numbering of the frozen
manuscript these are the operators of the mean equation (5.11), of the transverse equation (5.15)
and of the terms `H_p` in (5.25) and (5.26). The identity of Proposition 5.4, proved for abstract
operators, is applied to these. -/
def hierarchyConcreteOperators (hT : 0 < T) (G M : VPmap) (κ : VP) :
    HierarchyOperators VP SP where
  material := derivativeAlong hT (constant (1, 0, 0)) + applyField M
  labelGrad := labelGradient hT G
  phaseGrad := phaseGradient hT κ
  labelAdv := advect hT (labelDirections G)
  phaseAdv := advect hT (phaseDirections κ)
  average := profilePhaseAverage hT

/-- At a point `x` of the slab, the material operator of the hierarchy applied to `u` is the
derivative of `u` within the slab in the time direction `(1, 0, 0)` plus `M(x) u(x)`: this is
`(∂ₜ + M) u`. The modules that check the transverse and the mean equation pointwise use this
formula. It holds by unfolding the definition. -/
theorem hierarchyConcreteOperators_material_apply (hT : 0 < T) (G M : VPmap) (κ u : VP)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    ((hierarchyConcreteOperators hT G M κ).material u).val x =
      fderivWithin ℝ u.val (hierarchyProfileSlab T) x (1, 0, 0) + M.val x (u.val x) := by
  simp only [hierarchyConcreteOperators, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    derivativeAlong_apply _ _ _ hx, constant_apply _ hx, applyField_eval _ _ hx]

end HierarchySmoothProfile

end

end TorusEuler
