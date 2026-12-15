/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.FDeriv.Operators
public import PDE.FDeriv.PartialDeriv.Within
public import PDE.Fluid.Boussinesq.VorticityStream.Model
public import BoussinesqBlowup.Boundary.Interfaces.Perturbation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import PDE.FDeriv.Calculus
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# Velocities and their finite-rank approximations

## Motivation

Which stream function, and so which velocity, belongs to a vorticity on the half-plane? And what
is a finite-rank approximation of the velocity, in terms of which the hypotheses on the
velocity are stated? (question `bb-assumed`)

## The idea

The half-plane velocity of a vorticity `ω` odd in `x₁` is `u = ∇^⊥ψ = (-ψ_y, ψ_x)` for the
stream function `ψ` with `-Δψ = ω` on the upper half-plane and `ψ = 0` on its boundary. Those two
conditions do not determine `ψ`: the harmonic function `x₁ x₂` vanishes on the boundary.
`IsHalfPlaneStream ω ψ` adds that `ψ` is odd in `x₁` and grows more slowly than `|x|²` on the
closed upper half-plane. Two such stream functions differ by a harmonic function that vanishes on
the boundary; its odd reflection in `x₂` is an entire harmonic function of growth `o(|x|²)`,
hence linear, hence `c x₂`, and oddness in `x₁` forces `c = 0`. The class contains the stream
functions of the paper: the profile stream grows like `r^{2 + ᾱ₁}` with
`ᾱ₁ ∈ [-0.343, -0.342]`, and a vorticity with `‖ω φ_{g,1}‖ < ∞` is `O(|x|^(-1/16))`.

Chen and Hou approximate five velocity quantities separately by finite-rank operators
(Part I, Section 4.3 and (4.13)): `u, v, u_x, u_y, v_x` with the linear part removed,
`ũ = u - u_x(0) x₁`, `ṽ = v + u_x(0) x₂` (Part I (4.8)); `v_y = -u_x` needs no approximation.
These quantities are derivatives of `ψ` within the closed upper half-plane
(`PDE.partialDerivWithin`), so they depend only on the values of `ψ` there, which are the values
that `IsHalfPlaneStream` determines, including on the boundary. Ordinary partial derivatives at a
boundary point would depend on `ψ` below the boundary: adding `x₁ x₂` to `ψ` below the boundary
keeps every condition of `IsHalfPlaneStream` but destroys the ambient differentiability of `ψ` at
the boundary points with `x₁ ≠ 0`, where the ambient derivative is then zero by convention.
`streamVelocity ψ` lists the five quantities of `∇^⊥ψ` itself, and `velocityTerm U c G` is the
bilinear operator `B_op(U, G)` of Part I (5.97)-(5.98) through which a velocity field acts on a
perturbation state.

`VelocityApproximation` is the data of such an approximation: linear functionals `aᵢ` of the
vorticity and, for every component, the fields multiplying them. The choice of the paper
(Part I, Section 4.3 and Appendix C.2) is one instance, whose fields
`Interfaces/VelocityModes.lean` defines, with the kernels of its functionals, from stored points,
widths and radii. The stability argument
uses the bounds on the remainder (Part II, Lemma 2.3) and the kernels `pᵢ` of the functionals
with bounds of their weighted integrals (Part I (5.66)), which are hypotheses
(`VelocityEstimates`), and the approximate space-time solutions of the modes.

## Main results

* `IsTangentiallyOdd`, `IsTangentiallyEven`: parity in `x₁` on the closed upper half-plane
  (definitions).
* `IsHalfPlaneStream`: the half-plane stream function of a vorticity (definition; fields
  `contDiffOn`, `poisson`, `boundary`, `odd`, `growth`).
* `VelocityComponent`, `streamStrain`, `strainFreeVelocity`, `streamVelocity`: the five velocity
  quantities, the strain `u_x(0)` and the quantities with and without the linear part removed
  (definitions).
* `transportTerm`, `velocityTerm`: the transport term `U·∇f` and the operator `B_op(U, G)`
  (definitions).
* `streamStrain_congr`, `strainFreeVelocity_congr`: the strain depends only on `ψ` on the open
  upper half-plane, and the velocity quantities only on `ψ` on the closed one (all pairs of
  stream functions that agree there).
* `streamStrain_eq_neg_partialDerivWithin`: for `ψ` of class `C²` on the closed half-plane the
  strain is minus the mixed derivative within the closed half-plane at the origin.
* `streamStrain_sum_smul`, `strainFreeVelocity_sum_smul`: the strain and the velocity quantities
  are linear on finite combinations of stream functions that are `C²` on the closed half-plane.
* `VelocityApproximation`, `VelocityApproximation.approx`, `VelocityApproximation.remainder`: the
  data of a finite-rank approximation, the approximation `∑ᵢ aᵢ(ω) mode i f` and the remainder
  `f_A` of Part I (4.56a) (definitions).

## Relations

The module uses `Interfaces/Perturbation.lean` and the derivatives within a set of PDEAtlas.
`Stream/HalfPlaneStream.lean` proves the uniqueness described above (`IsHalfPlaneStream.eqOn`)
and the existence for compactly supported vorticities; `Stream/DecayingStream.lean` treats
decaying vorticities. `Interfaces/FiniteRank.lean` builds the linearized operator and the ranges
of the modes from `strainFreeVelocity` and `VelocityApproximation`; `Interfaces/Certificates.lean`
states the bounds of the remainder (`VelocityCertificates`). Almost every module of the library
uses `IsHalfPlaneStream` or `VelocityComponent`.

## What stays open

This module has definitions, the congruence lemmas and linearity. The fields of the
approximation of the authors and the kernels of its functionals are defined in
`Interfaces/VelocityModes.lean`; the values of its parameters and its functionals are data of an
instance, and none is built.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open IncompressibleFlow PDE.Common Filter Topology Set
open PDE (laplacian partialDerivWithin partialDerivWithin_congr partialDerivWithin_eqOn
  partialDerivWithin_of_mem_nhds partialDerivWithin_sum_smul)

set_option linter.missingDocs true

/-- `f` is odd in `x₁` on the closed upper half-plane. -/
def IsTangentiallyOdd (f : ℝ^2 → ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → f (coordinateReflection (0 : Fin 2) x) = -f x

/-- `f` is even in `x₁` on the closed upper half-plane. -/
def IsTangentiallyEven (f : ℝ^2 → ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → f (coordinateReflection (0 : Fin 2) x) = f x

/-- `ψ` is the half-plane stream function of the vorticity `ω`: it is `C²` on the closed upper
half-plane, solves `-Δψ = ω` on the open upper half-plane, vanishes on the boundary, is odd in
`x₁` and is `o(|x|²)` at infinity on the closed upper half-plane; its values below the boundary are
not constrained. These conditions
determine `ψ` on the closed upper half-plane (see the module docstring), so `∇^⊥ψ` is the
Biot-Savart velocity of the odd extension of `ω`. -/
structure IsHalfPlaneStream (ω ψ : ℝ^2 → ℝ) : Prop where
  /-- The stream function is `C²` on the closed upper half-plane. -/
  contDiffOn : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1}
  /-- Poisson equation on the open upper half-plane. -/
  poisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = ω x
  /-- Dirichlet condition on the boundary. -/
  boundary : ∀ x₁ : ℝ, ψ (horizontalBoundaryPoint x₁) = 0
  /-- Oddness in `x₁` on the closed upper half-plane. -/
  odd : IsTangentiallyOdd ψ
  /-- Growth slower than `|x|²` on the closed upper half-plane. -/
  growth : ψ =o[Filter.cocompact (ℝ^2) ⊓ Filter.principal {x | 0 ≤ x 1}] (fun x ↦ ‖x‖ ^ 2)

/-- The five velocity quantities that Part I, Section 4.3 approximates separately:
`u`, `v`, `u_x`, `u_y` and `v_x`. -/
inductive VelocityComponent
  /-- The horizontal velocity `u`. -/
  | u
  /-- The vertical velocity `v`. -/
  | v
  /-- The derivative `u_x`. -/
  | ux
  /-- The derivative `u_y`. -/
  | uy
  /-- The derivative `v_x`. -/
  | vx
  deriving DecidableEq

/-- The strain `u_x(0) = -ψ_xy(0)` of the velocity `∇^⊥ψ` at the origin, with the jet taken from the
upper half-plane. For a half-plane stream function of an integrable enough `ω` it equals
`strainAtOrigin ω` (Part I (5.67)). -/
def streamStrain (ψ : ℝ^2 → ℝ) : ℝ :=
  -mixedDerivAtOrigin ψ

/-- The velocity quantities of the stream function `ψ` with the linear part removed, Part I
(4.8) and (4.55c): `ũ = -ψ_y - u_x(0) x₁`, `ṽ = ψ_x + u_x(0) x₂`, `ũ_x = -ψ_xy - u_x(0)`,
`ũ_y = -ψ_yy` and `ṽ_x = ψ_xx`, where `u_x(0) = streamStrain ψ`. The derivatives are taken
within the closed upper half-plane, so that the boundary values do not depend on `ψ` below the
boundary. -/
def strainFreeVelocity (ψ : ℝ^2 → ℝ) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ -partialDerivWithin 1 ψ {y | 0 ≤ y 1} x - streamStrain ψ * x 0
  | .v => fun x ↦ partialDerivWithin 0 ψ {y | 0 ≤ y 1} x + streamStrain ψ * x 1
  | .ux => fun x ↦
      -partialDerivWithin 0 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x -
        streamStrain ψ
  | .uy => fun x ↦
      -partialDerivWithin 1 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x
  | .vx => fun x ↦
      partialDerivWithin 0 (partialDerivWithin 0 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x

/-- The five velocity quantities `(u, v, u_x, u_y, v_x)` of `∇^⊥ψ = (-ψ_y, ψ_x)`, with the
derivatives within the closed upper half-plane; `v_y = -u_x` is not listed. -/
def streamVelocity (ψ : ℝ^2 → ℝ) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ -partialDerivWithin 1 ψ {y | 0 ≤ y 1} x
  | .v => fun x ↦ partialDerivWithin 0 ψ {y | 0 ≤ y 1} x
  | .ux => fun x ↦ -partialDerivWithin 0 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x
  | .uy => fun x ↦ -partialDerivWithin 1 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x
  | .vx => fun x ↦ partialDerivWithin 0 (partialDerivWithin 0 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x

/-- The transport term `U·∇f = Uᵤ ∂ₓf + U_v ∂ᵧf` of a field `f` by a velocity field given by its
two components, with the derivatives of `f` within the closed upper half-plane. -/
def transportTerm (Uu Uv : ℝ^2 → ℝ) (f : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  Uu x * partialDerivWithin 0 f {y | 0 ≤ y 1} x + Uv x * partialDerivWithin 1 f {y | 0 ≤ y 1} x

/-- The terms `B_op(U, G)` of Part I (5.97)-(5.98) that a velocity field `U = (u, v, u_x, u_y, v_x)`
with strain `c` at the origin contributes to the equations of `G = (G₁, G₂, G₃)`:
`(-U·∇G₁ + c G₁, -U·∇G₂ + 2c G₂ - u_x G₂ - v_x G₃, -U·∇G₃ + 2c G₃ - u_y G₂ + u_x G₃)`, the
transport, the stretching of `(θ_x, θ_y)` by `∇U` with `v_y = -u_x`, and the amplitude rates
`c` and `2c` of the normalization. The strain enters as a number, so that the operator also
applies to velocity remainders whose strain at the origin vanishes. -/
def velocityTerm (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (G : PerturbationState) :
    PerturbationState where
  omega x := -transportTerm (U .u) (U .v) G.omega x + c * G.omega x
  eta x := -transportTerm (U .u) (U .v) G.eta x + 2 * c * G.eta x - U .ux x * G.eta x -
    U .vx x * G.xi x
  xi x := -transportTerm (U .u) (U .v) G.xi x + 2 * c * G.xi x - U .uy x * G.eta x +
    U .ux x * G.xi x

/-! ### Dependence on the closed half-plane and linearity -/

/-- The strain depends only on the stream function on the open upper half-plane. Proof: the strain
is a limit from the open half-plane of a second derivative, and a derivative at an interior point
depends only on the values near it. -/
theorem streamStrain_congr {ψ₁ ψ₂ : ℝ^2 → ℝ} (h : EqOn ψ₁ ψ₂ upperHalfPlane) :
    streamStrain ψ₁ = streamStrain ψ₂ := by
  unfold streamStrain mixedDerivAtOrigin originLimit
  have hev : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ₁)) =ᶠ[𝓝[upperHalfPlane] 0]
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ₂)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hloc : ψ₁ =ᶠ[𝓝 x] ψ₂ := eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) h
    exact ((hloc.partialDeriv 1).partialDeriv 0).eq_of_nhds
  unfold limUnder
  rw [Filter.map_congr hev]

/-- The velocity quantities depend only on the stream function on the closed upper
half-plane. Proof: derivatives within the closed half-plane depend only on the values there; the
strain is treated by `streamStrain_congr`. -/
theorem strainFreeVelocity_congr {ψ₁ ψ₂ : ℝ^2 → ℝ} (h : EqOn ψ₁ ψ₂ {x | 0 ≤ x 1})
    (k : VelocityComponent) :
    EqOn (strainFreeVelocity ψ₁ k) (strainFreeVelocity ψ₂ k) {x | 0 ≤ x 1} := by
  intro x hx
  have hs : streamStrain ψ₁ = streamStrain ψ₂ :=
    streamStrain_congr fun y (hy : 0 < y 1) ↦ h (le_of_lt hy : 0 ≤ y 1)
  have h1 := fun i : Fin 2 ↦ partialDerivWithin_eqOn i h
  cases k <;> simp only [strainFreeVelocity, hs]
  · rw [partialDerivWithin_congr 1 h hx]
  · rw [partialDerivWithin_congr 0 h hx]
  · rw [partialDerivWithin_congr 0 (h1 1) hx]
  · rw [partialDerivWithin_congr 1 (h1 1) hx]
  · rw [partialDerivWithin_congr 0 (h1 0) hx]

/-- For a stream function `C²` on the closed upper half-plane, the interior trace
`streamStrain ψ` is minus the mixed derivative within the closed half-plane at the origin. Proof:
that mixed derivative is continuous on the closed half-plane and is the ordinary one in the
interior, so the limit from the interior is its value at the origin. -/
theorem streamStrain_eq_neg_partialDerivWithin {ψ : ℝ^2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1}) :
    streamStrain ψ =
      -partialDerivWithin 0 (partialDerivWithin 1 ψ {x | 0 ≤ x 1}) {x | 0 ≤ x 1} 0 := by
  set H : Set (ℝ^2) := {x | 0 ≤ x 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hcont : ContinuousOn (partialDerivWithin 0 (partialDerivWithin 1 ψ H) H) H :=
    ((hψ.partialDerivWithin (m := 1) 1 hU (by norm_num)).partialDerivWithin (m := 0) 0 hU
      (by norm_num)).continuousOn
  have hsub : upperHalfPlane ⊆ H := fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1)
  have hnhds : ∀ y ∈ upperHalfPlane, H ∈ 𝓝 y := fun y hy ↦
    mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) hsub
  have hev : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) =ᶠ[𝓝[upperHalfPlane] 0]
      partialDerivWithin 0 (partialDerivWithin 1 ψ H) H := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [partialDerivWithin_of_mem_nhds 0 (hnhds y hy)]
    have hloc : partialDerivWithin 1 ψ H =ᶠ[𝓝 y] ∂[(1 : Fin 2)] ψ := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz
      exact partialDerivWithin_of_mem_nhds 1 (hnhds z hz)
    exact (hloc.partialDeriv 0).eq_of_nhds.symm
  have hne : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_upperHalfPlane]
    simp
  have h0 : (0 : ℝ^2) ∈ H := by simp [H]
  have ht : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) (𝓝[upperHalfPlane] 0)
      (𝓝 (partialDerivWithin 0 (partialDerivWithin 1 ψ H) H 0)) :=
    ((hcont 0 h0).mono hsub).tendsto.congr' hev.symm
  unfold streamStrain mixedDerivAtOrigin originLimit
  rw [ht.limUnder_eq]


section Linearity

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ)

private theorem contDiffOn_sum_smul (Ψ : ι → ℝ^2 → ℝ)
    (hΨ : ∀ k ∈ s, ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1}) :
    ContDiffOn ℝ 2 (∑ k ∈ s, c k • Ψ k) {x | 0 ≤ x 1} := by
  have h : (∑ k ∈ s, c k • Ψ k) = fun x ↦ ∑ k ∈ s, c k • Ψ k x := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact ContDiffOn.sum fun k hk ↦ (hΨ k hk).const_smul (c k)

/-- **Linearity of the strain** on stream functions `C²` on the closed upper half-plane. Proof:
`streamStrain_eq_neg_partialDerivWithin` and the linearity of derivatives within the closed
half-plane. -/
theorem streamStrain_sum_smul (Ψ : ι → ℝ^2 → ℝ)
    (hΨ : ∀ k ∈ s, ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1}) :
    streamStrain (∑ k ∈ s, c k • Ψ k) = ∑ k ∈ s, c k * streamStrain (Ψ k) := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hHc : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hHu : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h1 : partialDerivWithin 1 (∑ k ∈ s, c k • Ψ k) H =
      ∑ k ∈ s, c k • partialDerivWithin 1 (Ψ k) H := funext fun y ↦ by
    rw [partialDerivWithin_sum_smul s c Ψ 1 hHc hHu
      (fun k hk ↦ (hΨ k hk).differentiableOn (by norm_num)) y, Finset.sum_apply]
    rfl
  have hr : ∑ k ∈ s, c k * streamStrain (Ψ k) =
      ∑ k ∈ s, c k * -partialDerivWithin 0 (partialDerivWithin 1 (Ψ k) H) H 0 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [streamStrain_eq_neg_partialDerivWithin (hΨ k hk)]
  rw [hr, streamStrain_eq_neg_partialDerivWithin (contDiffOn_sum_smul s c Ψ hΨ), h1,
    partialDerivWithin_sum_smul s c _ 0 hHc hHu (fun k hk ↦
      ((hΨ k hk).partialDerivWithin (m := 1) 1 hHu (by norm_num)).differentiableOn one_ne_zero) 0]
  simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

/-- **Linearity of the velocity quantities** on stream functions `C²` on the closed upper
half-plane, at every point. Proof: the linearity of the first and second derivatives within the
closed half-plane, and `streamStrain_sum_smul`. -/
theorem strainFreeVelocity_sum_smul (Ψ : ι → ℝ^2 → ℝ)
    (hΨ : ∀ k ∈ s, ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1}) (f : VelocityComponent) (x : ℝ^2) :
    strainFreeVelocity (∑ k ∈ s, c k • Ψ k) f x =
      ∑ k ∈ s, c k * strainFreeVelocity (Ψ k) f x := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hHc : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hHu : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hd : ∀ k ∈ s, DifferentiableOn ℝ (Ψ k) H := fun k hk ↦
    (hΨ k hk).differentiableOn (by norm_num)
  have hd' : ∀ k ∈ s, ∀ i : Fin 2, DifferentiableOn ℝ (partialDerivWithin i (Ψ k) H) H :=
    fun k hk i ↦ (((hΨ k hk).partialDerivWithin (m := 1) i hHu
      (by norm_num))).differentiableOn one_ne_zero
  have h1 : ∀ i : Fin 2, partialDerivWithin i (∑ k ∈ s, c k • Ψ k) H =
      ∑ k ∈ s, c k • partialDerivWithin i (Ψ k) H := fun i ↦ funext fun y ↦ by
    rw [partialDerivWithin_sum_smul s c Ψ i hHc hHu hd y, Finset.sum_apply]
    rfl
  have h2 : ∀ i i' : Fin 2, partialDerivWithin i' (∑ k ∈ s, c k • partialDerivWithin i (Ψ k) H) H =
      ∑ k ∈ s, c k • partialDerivWithin i' (partialDerivWithin i (Ψ k) H) H := fun i i' ↦
    funext fun y ↦ by
      rw [partialDerivWithin_sum_smul s c _ i' hHc hHu (fun k hk ↦ hd' k hk i) y,
        Finset.sum_apply]
      rfl
  have hss := streamStrain_sum_smul s c Ψ hΨ
  cases f <;>
    simp only [strainFreeVelocity, h1, h2, hss, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, H] <;>
    exact Finset.sum_congr rfl fun k _ ↦ by ring

end Linearity

/-- A finite-rank approximation of the velocity, Part I Section 4.3: `rank` linear functionals
`aᵢ` of the vorticity and, for each functional and each velocity quantity, the field it
multiplies. The approximation of a quantity `f` is `f̂(ω) = ∑ᵢ aᵢ(ω) mode i f`. -/
structure VelocityApproximation where
  /-- The number of functionals. -/
  rank : ℕ
  /-- The linear functionals `aᵢ` of the vorticity. -/
  functional : Fin rank → (ℝ^2 → ℝ) →ₗ[ℝ] ℝ
  /-- The kernel `pᵢ` of each functional on the quadrant: for a vorticity odd in `x₁`,
  `aᵢ(ω) = ∫_{ℝ²₊₊} ω pᵢ`, Part I (5.66). -/
  kernel : Fin rank → ℝ^2 → ℝ
  /-- The field multiplying `aᵢ` in the approximation of each velocity quantity. -/
  mode : Fin rank → VelocityComponent → ℝ^2 → ℝ

namespace VelocityApproximation

variable (A : VelocityApproximation)

/-- The approximation `f̂(ω) = ∑ᵢ aᵢ(ω) mode i f` of the velocity quantity `f`. -/
def approx (ω : ℝ^2 → ℝ) (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  ∑ i, A.functional i ω * A.mode i f x

/-- The remainder `f_A = f̃(ψ) - f̂(ω)` of Part I (4.56a), for a stream function `ψ` of `ω`. -/
def remainder (ω ψ : ℝ^2 → ℝ) (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  strainFreeVelocity ψ f x - A.approx ω f x

end VelocityApproximation

end Boussinesq.BoundaryBlowup
