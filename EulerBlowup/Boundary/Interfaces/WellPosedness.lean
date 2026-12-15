/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.Symmetry
public import BoussinesqBlowup.Boundary.Interfaces.WellPosedness
public import PDE.Fluid.Boussinesq.HalfPlane.LifeSpan
public import PDE.Analysis.ODE.Flow.Basic
public import PDE.Analysis.Calculus.SmoothFamily
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.OpenSet

/-!
# The well-posedness statement in wall coordinates

## Motivation

For the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with
a solid wall, which axial reflection class and continuation criterion does the proof use? This is
the exact statement (question `bb-assumed`; it is proved in the folder `LocalTheory`, so it is not a
hypothesis of the theorems).

## The idea

Chen and Hou, Part I, Section 6, use local well-posedness of the axisymmetric Euler equations
with swirl in the cylinder for data supported near the wall point `(r, z) = (1, 0)` without a
proof (Section 6.5 follows the argument of [chen2019finite2], and footnote 99 obtains the local
theory of the `W₁` equation by following Section 4.4.3). This module states it for
the physical system in the wall coordinates `x = z`, `y = 1 - r` of Part I (6.7): the unknowns
are `θ = (r u^θ)²` and `ω = ω^θ / r`, without a sign condition on `θ`: the local theory does not
use a square root of `θ₀`, and the angular momentum `a = r u^θ` is transported separately. This
is the rescaled system (6.13) at the constant scale `C_l = 1` with zero rates
(`IsWallSolutionOn`). As in `IsRescaledStream`, the vorticity is the compactly supported
representative on one period: the equations are imposed on the central cell `|x| < 1`,
`0 < y < 1`, and the stream function is the periodic stream function of the periodic extension.

The local theory lives in the half-disk of radius `1/16` at the wall point, away from the axis
and from the period seams. `WallWellPosedness` asserts, for data `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`
(`k ≥ 2`) in the reflection class (6.14) supported in a half-disk of radius `ρ₀ < 1/16`:

* existence of a solution on a life span `[0, T)` whose slices stay in `C^{k,α} × C^{k+1,α}`
  with supports in a half-disk of radius `< 1/16` on every `[0, t₀]`, together with a particle
  field (a tangent, jointly continuous, uniformly Lipschitz extension of the velocity from the
  half-disk of radius `1/4`, whose spatial derivatives of orders `≤ 2` are jointly continuous),
  joint continuity in space and time of the spatial derivatives of orders `≤ k`
  of `ω` and `≤ k + 1` of `θ` (the regularity behind the origin jets of the normalization), and
  the continuation alternative: if `T < ∞`, either
  `∫₀ᵀ (sup_{|x| < 1/4} |∇u| + sup |∇θ|) = ∞` or the supports reach the radius `1/16`;
* uniqueness on the closed upper half-plane in this class.

Half of the reflection class is part of the class of solutions: the stream function of the cell
is odd in `x` (`IsRescaledStream.odd`), so its elliptic equation makes `ω` odd on the cell. The
evenness of `θ` is not assumed; it is preserved by uniqueness, since the class and the equations
are invariant under `x ↦ -x` (`IsWallSolutionOn.reflect`,
`WallWellPosedness.isTangentiallyOdd_and_isTangentiallyEven`). The particle field is what the
support control `scale_mul_one_add_supportSize_le` (`Normalization/ParticleField.lean`) needs
after the dynamic rescaling; its derivatives of orders `≤ 2` give the time derivatives of the
origin jets of the normalization.

## Main results

* `IsWallSupportedAt`, `IsWallSolutionOn`, `IsWallSlice`, `IsWallData`, `HasWallSlicesOn`
  (definitions): the support condition, the physical system near the wall, the classes of the
  slices and of the data, and the slices on a life span.
* `wallContinuationIntegral`, `IsWallParticleField` (definitions): the continuation quantity and
  the class of particle fields.
* `WallWellPosedness` (definition): the statement of local well-posedness, for **all** data of
  the class.
* `rescaledVelocity_reflect`: the velocity of the reflected stream function.
* `IsRescaledStream.reflect`, `IsWallSolutionOn.reflect`, `HasWallSlicesOn.reflect`,
  `hasInitialData_reflect`: invariance under the reflection `x ↦ -x` (all solutions and slices
  of the classes).
* `WallWellPosedness.isTangentiallyOdd_and_isTangentiallyEven`: under `WallWellPosedness`, every
  solution of the class with data `ω₀` odd and `θ₀` even stays in the reflection class.

## Relations

The rescaled velocity, the cell `rescaledDomain` and the class `IsRescaledStream` are in
`Interfaces/Statements.lean`; the Hölder classes and `HasInitialData` are those of the Boussinesq
statements; `reflect` is defined in `Symmetry.lean`. The Boussinesq counterpart of the statement
is in `BoussinesqBlowup/Boundary/Interfaces/WellPosedness.lean`.

`wallWellPosedness` (`LocalTheory/WellPosedness.lean`) proves `WallWellPosedness`. The classes
of this module are used by the normalization (`Normalization/Existence.lean`,
`Normalization/Rescaling.lean`, `Normalization/Swirl.lean`), by the closing argument
(`Stability/Closing.lean`, `Stability/Continuity.lean`) and by the lift to the cylinder
(`Blowup/LiftSolution.lean`).

## What stays open

Nothing in this module. `WallWellPosedness` is a statement here and a theorem in
`LocalTheory/WellPosedness.lean`. The life span `T` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.7), (6.13), (6.14).
* J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with
  C^{1,α} velocity and boundary*, Comm. Math. Phys. 383 (2021).
-/

@[expose] public noncomputable section

open PDE (laplacian_neg)

namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open PDE (laplacian advectiveDerivative)
open Boussinesq.HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### The physical system near the wall -/

/-- `θ` and `ω` vanish at the time `t` on the closed upper half-plane outside the disk of radius
`ρ` around the wall point. -/
def IsWallSupportedAt (sol : VorticityStreamFields) (ρ t : ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → sol.temperature x t = 0 ∧ sol.vorticity x t = 0

/-- **The physical equations in wall coordinates**, Part I (6.7) for the inviscid, unforced 3D
axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall:
classical regularity, `θ_t + u · ∇θ = 0` and `ω_t + u · ∇ω = θ_x / r⁴` on the
central cell, with `r = 1 - y` and `u = (-φ_y + φ / r, φ_x)`, and `φ` the stream function of the
cell at the scale `1`. This is the rescaled system (6.13) at the constant scale `1` with zero
rates. -/
structure IsWallSolutionOn (sol : VorticityStreamFields) (times : Set ℝ) : Prop where
  /-- Classical regularity of the fields. -/
  regularity : HasClassicalVorticityStreamRegularityOn sol times
  /-- The temperature equation on the central cell. -/
  temperature_equation : ∀ t ∈ times, ∀ x ∈ rescaledDomain 1,
    deriv (fun s ↦ sol.temperature x s) t +
        advectiveDerivative (rescaledVelocity 1 (fun q ↦ sol.streamFunction q t))
          (fun y ↦ sol.temperature y t) x = 0
  /-- The vorticity equation on the central cell. -/
  vorticity_equation : ∀ t ∈ times, ∀ x ∈ rescaledDomain 1,
    deriv (fun s ↦ sol.vorticity x s) t +
        advectiveDerivative (rescaledVelocity 1 (fun q ↦ sol.streamFunction q t))
          (fun y ↦ sol.vorticity y t) x =
      (∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t)) x / radius 1 x ^ 4
  /-- The stream function is the stream function of the cell. -/
  stream : ∀ t ∈ times, IsRescaledStream 1 (fun x ↦ sol.vorticity x t)
    (fun x ↦ sol.streamFunction x t)

/-- Slices of the local theory: `ω ∈ C^{k,α}`, `θ ∈ C^{k+1,α}`, vanishing on the closed upper
half-plane outside the disk of radius `ρ`. -/
structure IsWallSlice (k : ℕ) (α : ℝ≥0) (ρ : ℝ) (ω θ : ℝ^2 → ℝ) : Prop where
  /-- `ω ∈ C^{k,α}`. -/
  vorticity_holder : IsHolderClass k α ω
  /-- `θ ∈ C^{k+1,α}`. -/
  temperature_holder : IsHolderClass (k + 1) α θ
  /-- The support. -/
  support : ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → ω x = 0 ∧ θ x = 0

/-- Data of the local theory: slices in the reflection class (6.14), `ω₀` odd and `θ₀` even in
`x`. -/
structure IsWallData (k : ℕ) (α : ℝ≥0) (ρ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop
    extends IsWallSlice k α ρ ω₀ θ₀ where
  /-- `ω₀` is odd in `x`. -/
  vorticity_odd : IsTangentiallyOdd ω₀
  /-- `θ₀` is even in `x`. -/
  temperature_even : IsTangentiallyEven θ₀

/-- On every `[0, t₀] ⊂ [0, T)` the slices of `sol` are in `IsWallSlice k α ρ` for one radius
`ρ < 1/16`. -/
def HasWallSlicesOn (k : ℕ) (α : ℝ≥0) (sol : VorticityStreamFields) (T : ℝ≥0∞) : Prop :=
  ∀ t₀ ∈ lifeSpan T, ∃ ρ < (1 / 16 : ℝ), ∀ t ∈ Icc 0 t₀,
    IsWallSlice k α ρ (fun x ↦ sol.vorticity x t) (fun x ↦ sol.temperature x t)

/-- The continuation quantity `∫₀ᵀ (sup |∇u| + sup |∇θ|) dt`, with the velocity gradient taken
on the open half-disk of radius `1/4` (where the velocity is regular; the totalized coefficient
`1 / r` of the raw formula is not continuous at the axis) and the temperature gradient on the open
upper half-plane. -/
def wallContinuationIntegral (sol : VorticityStreamFields) (T : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in lifeSpan T,
    (⨆ x ∈ upperHalfPlane ∩ Metric.ball (0 : ℝ^2) (1 / 4),
        ‖fderiv ℝ (rescaledVelocity 1 (fun q ↦ sol.streamFunction q t)) x‖ₑ) +
      ⨆ x ∈ upperHalfPlane, ‖fderiv ℝ (fun y ↦ sol.temperature y t) x‖ₑ

/-- A particle field of `sol` on `[0, T)`: jointly continuous and uniformly Lipschitz in space on
every `[0, t₁]`, with spatial derivatives of orders at most two jointly continuous in space and
time on every `[0, t₁]`, tangent to the wall, and equal to the velocity on the closed upper
half-plane in the open disk of radius `1/4`. -/
structure IsWallParticleField (sol : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (T : ℝ≥0∞) :
    Prop where
  /-- Joint continuity and uniform Lipschitz bounds on compact time intervals. -/
  lipschitz : ∀ t₁ ∈ lifeSpan T, ∃ K : ℝ≥0, PDE.Analysis.ODE.IsLipschitzFieldOn v 0 t₁ K
  /-- The spatial derivatives of orders at most two are jointly continuous on compact time
  intervals. -/
  smooth : ∀ t₁ ∈ lifeSpan T, PDE.Analysis.IsSmoothFamilyOn 2 v (Icc 0 t₁)
  /-- Tangency to the wall. -/
  tangent : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, x 1 = 0 → v t x 1 = 0
  /-- The particle field is the velocity near the support. -/
  eq_velocity : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ < 1 / 4 →
    v t x = rescaledVelocity 1 (fun q ↦ sol.streamFunction q t) x

/-- **Local existence, uniqueness and continuation in the wall reflection class.**

* Existence: data `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`, `k ≥ 2`, `α ∈ (0, 1)`, in the reflection class
  and supported in the half-disk of radius `ρ₀ < 1/16`, have a solution on a life span
  `T ∈ (0, ∞]` whose slices stay in the class with supports in a radius `< 1/16` on every `[0, t₀]`,
  with a particle field, with the spatial derivatives of orders `≤ k` of `ω` and `≤ k + 1` of `θ`
  jointly continuous in space and time, and if `T < ∞` either the continuation integral is infinite
  or the supports are not contained in any half-disk of radius `< 1/16`.
* Uniqueness: two solutions from the same data whose slices are in the class agree on the closed
  upper half-plane at every common time. -/
structure WallWellPosedness : Prop where
  /-- Existence with the continuation alternative. -/
  exists_solution : ∀ (k : ℕ) (α : ℝ≥0) (ρ₀ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ), 2 ≤ k → 0 < α → α < 1 →
    ρ₀ < 1 / 16 → IsWallData k α ρ₀ ω₀ θ₀ →
    ∃ (T : ℝ≥0∞) (sol : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2), 0 < T ∧
      IsWallSolutionOn sol (lifeSpan T) ∧ HasInitialData sol ω₀ θ₀ ∧
      HasWallSlicesOn k α sol T ∧ IsWallParticleField sol v T ∧
      (∀ j ≤ k, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ sol.vorticity y p.2) p.1)
        (univ ×ˢ lifeSpan T)) ∧
      (∀ j ≤ k + 1, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ sol.temperature y p.2) p.1)
        (univ ×ˢ lifeSpan T)) ∧
      (T ≠ ⊤ → wallContinuationIntegral sol T = ⊤ ∨
        ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan T, ¬ IsWallSupportedAt sol ρ t)
  /-- Uniqueness in the class. -/
  unique : ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T T' : ℝ≥0∞)
    (sol sol' : VorticityStreamFields), 2 ≤ k → 0 < α → α < 1 →
    IsWallSolutionOn sol (lifeSpan T) → HasInitialData sol ω₀ θ₀ → HasWallSlicesOn k α sol T →
    IsWallSolutionOn sol' (lifeSpan T') → HasInitialData sol' ω₀ θ₀ →
    HasWallSlicesOn k α sol' T' →
    ∀ t ∈ lifeSpan (min T T'), ∀ x : ℝ^2, 0 ≤ x 1 →
      sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t

/-! ### Invariance under the reflection `x ↦ -x` -/

section Reflection

/-- The radius `1 - C_l y` does not see the reflection `x ↦ -x`. -/
theorem radius_coordinateReflection (c : ℝ) (x : ℝ^2) :
    radius c (coordinateReflection (0 : Fin 2) x) = radius c x := by
  simp [radius]

/-- The central cell is invariant under the reflection. -/
theorem coordinateReflection_mem_rescaledDomain {c : ℝ} {x : ℝ^2}
    (hx : x ∈ rescaledDomain c) : coordinateReflection (0 : Fin 2) x ∈ rescaledDomain c := by
  simp only [rescaledDomain, mem_ofPred_eq, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), abs_neg] at hx ⊢
  exact hx

private theorem fderiv_comp_reflection {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : DifferentiableAt ℝ f (coordinateReflection (0 : Fin 2) x)) (v : ℝ^2) :
    fderiv ℝ (fun y ↦ f (coordinateReflection (0 : Fin 2) y)) x v =
      fderiv ℝ f (coordinateReflection (0 : Fin 2) x) (coordinateReflection (0 : Fin 2) v) := by
  have hσ : HasFDerivAt (coordinateReflection (0 : Fin 2) : ℝ^2 → ℝ^2)
      ((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).toContinuousLinearEquiv :
        ℝ^2 →L[ℝ] ℝ^2) x :=
    (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).toContinuousLinearEquiv.hasFDerivAt
  change fderiv ℝ (f ∘ coordinateReflection (0 : Fin 2)) x v = _
  rw [(hf.hasFDerivAt.comp x hσ).fderiv]
  rfl

/-- The velocity of the reflected stream function `-φ ∘ σ` at `x` is the reflection of the
velocity of `φ` at `σ x`. -/
theorem rescaledVelocity_reflect {c : ℝ} {φ : ℝ^2 → ℝ} {x : ℝ^2}
    (hφ : DifferentiableAt ℝ φ (coordinateReflection (0 : Fin 2) x)) :
    rescaledVelocity c (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y)) x =
      coordinateReflection (0 : Fin 2)
        (rescaledVelocity c φ (coordinateReflection (0 : Fin 2) x)) := by
  have h1 : (∂[(1 : Fin 2)] (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y))) x =
      -(∂[(1 : Fin 2)] φ) (coordinateReflection (0 : Fin 2) x) := by
    simp only [PDE.partialDeriv_neg_fun]
    rw [partialDeriv_comp_coordinateReflection_of_ne (0 : Fin 2) 1 (by decide) φ x hφ]
  have h0 : (∂[(0 : Fin 2)] (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y))) x =
      (∂[(0 : Fin 2)] φ) (coordinateReflection (0 : Fin 2) x) := by
    simp only [PDE.partialDeriv_neg_fun]
    rw [partialDeriv_comp_coordinateReflection_same (0 : Fin 2) φ x hφ, neg_neg]
  ext i
  fin_cases i
  · simp only [rescaledVelocity, Fin.zero_eta, Fin.isValue, coordinateReflection_apply_same,
      Matrix.cons_val_zero, h1, radius_coordinateReflection]
    ring
  · simp only [rescaledVelocity, Fin.mk_one, Fin.isValue,
      coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), Matrix.cons_val_one, h0]

/-- Transport along a reflected field: `(u' · ∇)(f ∘ σ)(x) = (u · ∇) f (σ x)` when
`u'(x) = σ (u (σ x))`. -/
theorem advectiveDerivative_comp_reflection {u u' : ℝ^2 → ℝ^2} {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : DifferentiableAt ℝ f (coordinateReflection (0 : Fin 2) x))
    (hu : u' x = coordinateReflection (0 : Fin 2) (u (coordinateReflection (0 : Fin 2) x))) :
    advectiveDerivative u' (fun y ↦ f (coordinateReflection (0 : Fin 2) y)) x =
      advectiveDerivative u f (coordinateReflection (0 : Fin 2) x) := by
  simp only [PDE.advectiveDerivative]
  rw [fderiv_comp_reflection hf, hu, coordinateReflection_involutive]

/-- The stream function of the cell is invariant under the reflection, with `ω ↦ -ω ∘ σ`. -/
theorem IsRescaledStream.reflect {c : ℝ} {ω φ : ℝ^2 → ℝ} (h : IsRescaledStream c ω φ) :
    IsRescaledStream c (fun x ↦ -ω (coordinateReflection (0 : Fin 2) x))
      (fun x ↦ -φ (coordinateReflection (0 : Fin 2) x)) where
  contDiff := (h.contDiff.comp (contDiff_coordinateReflection (0 : Fin 2) 2)).neg
  equation := by
    intro x hx
    have hσ := coordinateReflection_mem_rescaledDomain hx
    have he := h.equation _ hσ
    have hlap : laplacian (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y)) x =
        -laplacian φ (coordinateReflection (0 : Fin 2) x) := by
      rw [show (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y)) =
        -(fun y ↦ φ (coordinateReflection (0 : Fin 2) y)) from rfl, laplacian_neg,
        laplacian_comp_coordinateReflection (0 : Fin 2) φ x h.contDiff]
    have hd : (∂[(1 : Fin 2)] (fun y ↦ -φ (coordinateReflection (0 : Fin 2) y))) x =
        -(∂[(1 : Fin 2)] φ) (coordinateReflection (0 : Fin 2) x) := by
      simp only [PDE.partialDeriv_neg_fun]
      rw [partialDeriv_comp_coordinateReflection_of_ne
        (0 : Fin 2) 1 (by decide) φ x (h.contDiff.differentiable (by norm_num) _)]
    rw [hlap, hd, ← radius_coordinateReflection c x]
    linarith
  boundary := by
    intro x hx
    have : φ (coordinateReflection (0 : Fin 2) x) = 0 := h.boundary _ (by
      simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hx)
    simp [this]
  odd := by
    intro x hx
    change -φ (coordinateReflection (0 : Fin 2) (coordinateReflection (0 : Fin 2) x)) =
      -(-φ (coordinateReflection (0 : Fin 2) x))
    rw [coordinateReflection_involutive, h.odd x hx, neg_neg]
  periodic := by
    intro x
    have hσ : coordinateReflection (0 : Fin 2) (x + EuclideanSpace.single 0 (2 / c)) =
        coordinateReflection (0 : Fin 2) x - EuclideanSpace.single 0 (2 / c) := by
      ext i
      fin_cases i <;> simp [coordinateReflection_apply_same]; ring
    rw [hσ]
    have := h.periodic (coordinateReflection (0 : Fin 2) x - EuclideanSpace.single 0 (2 / c))
    rw [sub_add_cancel] at this
    rw [this]

/-- The Hölder classes are invariant under the reflection. -/
theorem isHolderClass_comp_reflection {k : ℕ} {α : ℝ≥0} {f : ℝ^2 → ℝ}
    (h : IsHolderClass k α f) :
    IsHolderClass k α (fun x ↦ f (coordinateReflection (0 : Fin 2) x)) := by
  obtain ⟨hf, C, hC⟩ := h
  set σL : ℝ^2 →L[ℝ] ℝ^2 :=
    ((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).toContinuousLinearEquiv :
      ℝ^2 →L[ℝ] ℝ^2)
  have hσ : (fun x ↦ f (coordinateReflection (0 : Fin 2) x)) = f ∘ σL := rfl
  refine ⟨hσ ▸ hf.comp σL.contDiff, C, fun x y ↦ ?_⟩
  have hD (z : ℝ^2) : iteratedFDeriv ℝ k (fun x ↦ f (coordinateReflection (0 : Fin 2) x)) z =
      (iteratedFDeriv ℝ k f (σL z)).compContinuousLinearMap fun _ ↦ σL := by
    rw [hσ]
    exact σL.iteratedFDeriv_comp_right hf z le_rfl
  rw [hD, hD]
  have hsub : (iteratedFDeriv ℝ k f (σL x)).compContinuousLinearMap (fun _ ↦ σL) -
      (iteratedFDeriv ℝ k f (σL y)).compContinuousLinearMap (fun _ ↦ σL) =
      (iteratedFDeriv ℝ k f (σL x) - iteratedFDeriv ℝ k f (σL y)).compContinuousLinearMap
        (fun _ ↦ σL) := by
    ext v
    simp
  have hnorm : ‖(iteratedFDeriv ℝ k f (σL x) - iteratedFDeriv ℝ k f (σL y)).compContinuousLinearMap
      (fun _ ↦ σL)‖ = ‖iteratedFDeriv ℝ k f (σL x) - iteratedFDeriv ℝ k f (σL y)‖ :=
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv _
      (fun _ ↦ coordinateReflectionLinearIsometryEquiv (0 : Fin 2))
  have hxy : edist (σL x) (σL y) = edist x y :=
    (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).isometry.edist_eq x y
  have hdist : dist ((iteratedFDeriv ℝ k f (σL x)).compContinuousLinearMap fun _ ↦ σL)
      ((iteratedFDeriv ℝ k f (σL y)).compContinuousLinearMap fun _ ↦ σL) =
      dist (iteratedFDeriv ℝ k f (σL x)) (iteratedFDeriv ℝ k f (σL y)) := by
    rw [dist_eq_norm, dist_eq_norm, hsub, hnorm]
  rw [edist_dist, hdist, ← edist_dist, ← hxy]
  exact hC _ _

/-- The Hölder classes are invariant under negation. -/
theorem isHolderClass_neg {k : ℕ} {α : ℝ≥0} {f : ℝ^2 → ℝ} (h : IsHolderClass k α f) :
    IsHolderClass k α (fun x ↦ -f x) := by
  obtain ⟨hf, C, hC⟩ := h
  refine ⟨hf.neg, C, fun x y ↦ ?_⟩
  have hD : iteratedFDeriv ℝ k (fun x ↦ -f x) = -iteratedFDeriv ℝ k f := iteratedFDeriv_neg
  rw [hD, Pi.neg_apply, Pi.neg_apply, edist_neg_neg]
  exact hC x y

/-- The reflected fields of a solution of the physical system solve it. -/
theorem IsWallSolutionOn.reflect {sol : VorticityStreamFields} {times : Set ℝ}
    (h : IsWallSolutionOn sol times) : IsWallSolutionOn (reflect sol) times := by
  set σ := coordinateReflection (0 : Fin 2) with hσdef
  set M : ℝ^2 × ℝ →L[ℝ] ℝ^2 × ℝ :=
    (((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).toContinuousLinearEquiv :
      ℝ^2 →L[ℝ] ℝ^2)).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hM : MapsTo M (univ ×ˢ times) (univ ×ˢ times) := fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hreg := h.regularity
  have hφd : ∀ t ∈ times, ∀ x : ℝ^2,
      DifferentiableAt ℝ (fun y ↦ sol.streamFunction y t) (σ x) := fun t ht x ↦
    (hreg.streamFunction_spatial_contDiff ht).differentiable (by norm_num) _
  have hθs : ∀ t ∈ times, ContDiff ℝ 1 (fun y ↦ sol.temperature y t) := fun t ht ↦
    contDiffOn_univ.1 (hreg.temperature_contDiffOn.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, ht⟩)
  have hωs : ∀ t ∈ times, ContDiff ℝ 1 (fun y ↦ sol.vorticity y t) := fun t ht ↦
    contDiffOn_univ.1 (hreg.vorticity_contDiffOn.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, ht⟩)
  have hvel : ∀ t ∈ times, ∀ x : ℝ^2,
      rescaledVelocity 1 (fun q ↦ (BoundaryBlowup.reflect sol).streamFunction q t) x =
        σ (rescaledVelocity 1 (fun q ↦ sol.streamFunction q t) (σ x)) := fun t ht x ↦
    rescaledVelocity_reflect (hφd t ht x)
  -- the regularity passes through the reflection `σ`; the two equations at `x` are the equations
  -- of `sol` at `σ x`; the stream function is covered by `IsRescaledStream.reflect`
  refine ⟨⟨?_, ?_, fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩, fun t ht x hx ↦ ?_,
    fun t ht x hx ↦ ?_, fun t ht ↦ ?_⟩
  · have := (hreg.vorticity_contDiffOn.comp M.contDiff.contDiffOn hM).neg
    exact this
  · exact hreg.temperature_contDiffOn.comp M.contDiff.contDiffOn hM
  · exact (hreg.vorticity_differentiableAt_time ht).neg
  · exact hreg.temperature_differentiableAt_time ht
  · exact ((hreg.streamFunction_spatial_contDiff ht).comp
      (contDiff_coordinateReflection (0 : Fin 2) 2)).neg
  -- the temperature equation: `θ ∘ σ` is transported by the reflected velocity
  · have he := h.temperature_equation t ht (σ x) (coordinateReflection_mem_rescaledDomain hx)
    have ha := advectiveDerivative_comp_reflection (u := rescaledVelocity 1
      (fun q ↦ sol.streamFunction q t)) (x := x)
      (((hθs t ht).differentiable one_ne_zero) (σ x)) (hvel t ht x)
    simp only [BoundaryBlowup.reflect] at ha ⊢
    rw [ha]
    exact he
  -- the vorticity equation: both sides change sign, because the vorticity is `-ω ∘ σ` and
  -- `∂_x(θ ∘ σ) = -(∂_x θ) ∘ σ`, while `r` does not see the reflection
  · have he := h.vorticity_equation t ht (σ x) (coordinateReflection_mem_rescaledDomain hx)
    have ha := advectiveDerivative_comp_reflection (u := rescaledVelocity 1
      (fun q ↦ sol.streamFunction q t)) (x := x)
      (((hωs t ht).differentiable one_ne_zero) (σ x)) (hvel t ht x)
    have hneg : advectiveDerivative
        (rescaledVelocity 1 (fun q ↦ (BoundaryBlowup.reflect sol).streamFunction q t))
        (fun y ↦ (BoundaryBlowup.reflect sol).vorticity y t) x =
        -advectiveDerivative (rescaledVelocity 1 (fun q ↦ sol.streamFunction q t))
          (fun y ↦ sol.vorticity y t) (σ x) := by
      rw [← ha]
      simp only [BoundaryBlowup.reflect, PDE.advectiveDerivative]
      rw [show (fun y ↦ -sol.vorticity (coordinateReflection 0 y) t) =
        -(fun y ↦ sol.vorticity (coordinateReflection 0 y) t) from rfl, fderiv_neg]
      rfl
    have hsrc : (∂[(0 : Fin 2)] (fun y ↦ (BoundaryBlowup.reflect sol).temperature y t)) x =
        -(∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t)) (σ x) :=
      partialDeriv_comp_coordinateReflection_same (0 : Fin 2) _ x
        (((hθs t ht).differentiable one_ne_zero) (σ x))
    have hdt : deriv (fun s ↦ (BoundaryBlowup.reflect sol).vorticity x s) t =
        -deriv (fun s ↦ sol.vorticity (σ x) s) t := by
      simp only [BoundaryBlowup.reflect]
      exact deriv.neg
    rw [hneg, hsrc, hdt, ← radius_coordinateReflection 1 x, neg_div]
    linarith
  · exact (h.stream t ht).reflect

/-- The slice classes are invariant under the reflection. -/
theorem IsWallSlice.reflect {k : ℕ} {α : ℝ≥0} {ρ : ℝ} {ω θ : ℝ^2 → ℝ}
    (h : IsWallSlice k α ρ ω θ) :
    IsWallSlice k α ρ (fun x ↦ -ω (coordinateReflection (0 : Fin 2) x))
      (fun x ↦ θ (coordinateReflection (0 : Fin 2) x)) where
  vorticity_holder := isHolderClass_neg (isHolderClass_comp_reflection h.vorticity_holder)
  temperature_holder := isHolderClass_comp_reflection h.temperature_holder
  support := by
    intro x hx hρ
    have h1 : 0 ≤ (coordinateReflection (0 : Fin 2) x) 1 := by
      simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hx
    have h2 : ρ ≤ ‖coordinateReflection (0 : Fin 2) x‖ := by
      rwa [norm_coordinateReflection]
    obtain ⟨hω, hθ⟩ := h.support _ h1 h2
    exact ⟨by simp [hω], hθ⟩

/-- The slice classes of the reflected solution. -/
theorem HasWallSlicesOn.reflect {k : ℕ} {α : ℝ≥0} {sol : VorticityStreamFields} {T : ℝ≥0∞}
    (h : HasWallSlicesOn k α sol T) : HasWallSlicesOn k α (reflect sol) T := by
  intro t₀ ht₀
  obtain ⟨ρ, hρ, hs⟩ := h t₀ ht₀
  exact ⟨ρ, hρ, fun t ht ↦ (hs t ht).reflect⟩

/-- Data in the reflection class are the data of the reflected solution. -/
theorem hasInitialData_reflect {sol : VorticityStreamFields} {ω₀ θ₀ : ℝ^2 → ℝ}
    (h : HasInitialData sol ω₀ θ₀) (hω₀ : IsTangentiallyOdd ω₀) (hθ₀ : IsTangentiallyEven θ₀) :
    HasInitialData (reflect sol) ω₀ θ₀ := by
  intro x hx
  have hσx : 0 ≤ (coordinateReflection (0 : Fin 2) x) 1 := by
    simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hx
  obtain ⟨hω, hθ⟩ := h _ hσx
  refine ⟨?_, ?_⟩
  · change -sol.vorticity (coordinateReflection (0 : Fin 2) x) 0 = ω₀ x
    rw [hω, hω₀ x hx, neg_neg]
  · change sol.temperature (coordinateReflection (0 : Fin 2) x) 0 = θ₀ x
    rw [hθ, hθ₀ x hx]

/-- **Preservation of the reflection class.** Under `WallWellPosedness`, a solution in the class
of the local theory with data `ω₀` odd and `θ₀` even in `x` stays in the class (6.14): at every
time of its life span `ω` is odd and `θ` is even in `x` on the closed upper half-plane. The
reflected fields solve the same problem with the same data, and uniqueness identifies them. -/
theorem WallWellPosedness.isTangentiallyOdd_and_isTangentiallyEven (hwp : WallWellPosedness)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {sol : VorticityStreamFields}
    (hk : 2 ≤ k) (hα : 0 < α) (hα1 : α < 1) (hsol : IsWallSolutionOn sol (lifeSpan T))
    (hdata : HasInitialData sol ω₀ θ₀) (hslices : HasWallSlicesOn k α sol T)
    (hω₀ : IsTangentiallyOdd ω₀) (hθ₀ : IsTangentiallyEven θ₀) :
    ∀ t ∈ lifeSpan T, IsTangentiallyOdd (fun x ↦ sol.vorticity x t) ∧
      IsTangentiallyEven (fun x ↦ sol.temperature x t) := by
  intro t ht
  have hu := hwp.unique k α ω₀ θ₀ T T sol (reflect sol) hk hα hα1 hsol hdata hslices
    hsol.reflect (hasInitialData_reflect hdata hω₀ hθ₀) hslices.reflect
  rw [min_self] at hu
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hσx : 0 ≤ (coordinateReflection (0 : Fin 2) x) 1 := by
      simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hx
    have h1 := (hu t ht _ hσx).1
    change sol.vorticity (coordinateReflection (0 : Fin 2) x) t =
      -sol.vorticity (coordinateReflection (0 : Fin 2) (coordinateReflection (0 : Fin 2) x)) t
      at h1
    rw [coordinateReflection_involutive] at h1
    exact h1
  · have hσx : 0 ≤ (coordinateReflection (0 : Fin 2) x) 1 := by
      simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hx
    have h1 := (hu t ht _ hσx).2
    change sol.temperature (coordinateReflection (0 : Fin 2) x) t =
      sol.temperature (coordinateReflection (0 : Fin 2) (coordinateReflection (0 : Fin 2) x)) t
      at h1
    rw [coordinateReflection_involutive] at h1
    exact h1

end Reflection

end Euler.BoundaryBlowup
