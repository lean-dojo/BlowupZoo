/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Setting
public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityBound
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.HarmonicPart
public import PDE.Fluid.Incompressible.HalfPlane.StreamSize
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Calculus

/-!
# The localized stream function near the wall

## Motivation

The stream function of the cell solves an elliptic equation with variable coefficients in a
rectangle. How can the estimates of the half-plane Biot-Savart law be used for it near the wall?
This module writes the stream function, weighted and cut off, as a half-plane Green potential
(step 1 of the Euler outline, the local theory near the wall; question `bb-euler`).

## The idea

At the scale `1` (the physical system in wall coordinates), let `φ` be the stream function of
the cell of a vorticity `ω` (`IsRescaledStream 1 ω φ`), `ψ = φ r^{1/2}` the weighted stream
(`weightedStream 1 φ`) and `Ω† = ω r^{3/2}` (`weightedVorticity 1 ω`), so that
`-Δψ = Ω† - (3/4) r⁻² ψ` on the cell, Part I (6.16). For a cutoff `χ` equal to `1` on the disc
of radius `a` and zero outside the disc of radius `b < 1` (`IsWallCutoff χ a b`),

```text
-Δ(ψ χ) = χ Ω† - Z - p,   Z = 2 ∇ψ·∇χ + ψ Δχ,   p = (3/4) r⁻² ψ χ
```

on the open upper half-plane, and `ψ χ` is the half-plane Green potential of its source on the
closed upper half-plane: `ψ χ = G[χ Ω†] - G[Z] - G[p]`. The first term is the planar stream
function of the localized vorticity. The commutator `Z` vanishes on the disc of radius `a`, so
`G[Z]` is harmonic there and its derivatives are controlled by its size. The potential source
`p` is of lower order: it is a smooth multiple of `ψ`.

This is the localization of Part I, Section 6.2, (6.19)-(6.20), with cutoffs of arbitrary radii,
which the regularity of the velocity near the wall uses at several nested radii.

## Main results

* `IsWallCutoff`: a cutoff of the local theory with radii `0 < a < b < 1` (definition).
  `exists_isWallCutoff`: one exists for **all** such radii (a construction from a smooth bump).
* `wallCommutator`, `wallPotential`: the sources `Z` and `p` (definitions), with their support
  (`wallCommutator_eq_zero`, `wallPotential_eq_zero`), regularity (`contDiff_wallCommutator`,
  `contDiff_wallPotential`) and compact support.
* `neg_laplacian_wallStream`: the localized equation on the open upper half-plane, for **all**
  cutoffs and all cell streams at the scale one.
* `wallStream_eqOn_greenPotential`: Part I (6.20) with the cutoff `χ`: on the closed upper
  half-plane `ψ χ` is the Green potential of `χ Ω† - Z - p` (the same scope).
* `wallStream_eqOn_sub`: `ψ χ = G[χ Ω†] - G[Z] - G[p]` for **all** continuous vorticities.

## Relations

The weighted stream and vorticity and their regularity are from `Localized/Setting.lean`; the
identity `laplacian_mul_integratingFactor` (`IntegratingFactor.lean`) gives the equation of
`ψ`. The representation of a compactly supported `C²` function that vanishes on the wall by the
Green potential of its Laplacian is a theorem of the library.

All the estimates of the velocity near the wall start here: `NearWallVelocityStream.lean`
bounds the three potentials and differentiates the representation, and the Kato, Schauder,
log-Lipschitz and higher bounds follow in the files `NearWallVelocityKato.lean`,
`NearWallVelocityHolder.lean`, `NearWallVelocityLogLipschitz.lean` and
`NearWallVelocityHigher.lean`. `CellStreamLowerWeights.lean` extends `IsWallCutoff` to even
cutoffs. The commutator `cutoffCommutator` of `CellStreamLower.lean` is the same expression for
a general function in place of `ψ`.

## What stays open

Nothing in this module. The scale is one; other scales are reached by the change of variables
of `WallRegularity.lean`.
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

open PDE (laplacian_const laplacian_mul partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Cutoffs -/

/-- A cutoff of the local theory: smooth, equal to `1` on the closed disc of radius `a` and zero
outside the open disc of radius `b`, with `0 < a < b < 1`, so that its support lies in the cell,
where `r = 1 - y > 0`. -/
structure IsWallCutoff (χ : ℝ^2 → ℝ) (a b : ℝ) : Prop where
  /-- Smoothness. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) χ
  /-- The inner radius is positive. -/
  pos : 0 < a
  /-- The radii are ordered. -/
  lt : a < b
  /-- The support lies in the cell. -/
  lt_one : b < 1
  /-- The cutoff is `1` on the closed disc of radius `a`. -/
  eq_one : ∀ x : ℝ^2, ‖x‖ ≤ a → χ x = 1
  /-- The cutoff vanishes outside the open disc of radius `b`. -/
  eq_zero : ∀ x : ℝ^2, b ≤ ‖x‖ → χ x = 0
  /-- Values in `[0, 1]`. -/
  mem_Icc : ∀ x : ℝ^2, χ x ∈ Icc (0 : ℝ) 1

/-- Cutoffs of the local theory exist for all radii `0 < a < b < 1`. -/
theorem exists_isWallCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ χ : ℝ^2 → ℝ, IsWallCutoff χ a b := by
  let f : ContDiffBump (0 : ℝ^2) := ⟨a, b, ha, hab⟩
  refine ⟨f, f.contDiff, ha, hab, hb, fun x hx ↦ f.one_of_mem_closedBall (by simpa using hx),
    fun x hx ↦ f.zero_of_le_dist (by simpa using hx), fun x ↦ ⟨f.nonneg, f.le_one⟩⟩

namespace IsWallCutoff

variable {χ : ℝ^2 → ℝ} {a b : ℝ}

/-- The cutoff vanishes near every point outside the closed disc of radius `b`. -/
theorem eventuallyEq_zero (hχ : IsWallCutoff χ a b) {x : ℝ^2} (hx : b < ‖x‖) :
    χ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact hχ.eq_zero y (le_of_lt hy)

/-- The cutoff is `1` near every point of the open disc of radius `a`. -/
theorem eventuallyEq_one (hχ : IsWallCutoff χ a b) {x : ℝ^2} (hx : ‖x‖ < a) :
    χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact hχ.eq_one y (le_of_lt hy)

/-- The cutoff has compact support. -/
theorem hasCompactSupport (hχ : IsWallCutoff χ a b) : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) b) fun x hx ↦
    hχ.eq_zero x (le_of_lt (by simpa using hx))

/-- The derivatives of the cutoff vanish on the open disc of radius `a` and outside the closed
disc of radius `b`. -/
theorem partialDeriv_eq_zero (hχ : IsWallCutoff χ a b) (j : Fin 2) {x : ℝ^2}
    (hx : ‖x‖ < a ∨ b < ‖x‖) : (∂[j] χ) x = 0 := by
  rcases hx with hx | hx
  · rw [partialDeriv_congr_nhds j (hχ.eventuallyEq_one hx)]
    simp [PDE.partialDeriv]
  · rw [partialDeriv_congr_nhds j (hχ.eventuallyEq_zero hx)]
    simp [PDE.partialDeriv]

/-- The Laplacian of the cutoff vanishes on the open disc of radius `a` and outside the closed
disc of radius `b`. -/
theorem laplacian_eq_zero (hχ : IsWallCutoff χ a b) {x : ℝ^2} (hx : ‖x‖ < a ∨ b < ‖x‖) :
    laplacian χ x = 0 := by
  rcases hx with hx | hx
  · rw [EuclideanLaplacian.laplacian_congr_nhds (hχ.eventuallyEq_one hx), laplacian_const]
  · rw [EuclideanLaplacian.laplacian_congr_nhds (hχ.eventuallyEq_zero hx), laplacian_const]

end IsWallCutoff

/-! ### The localized equation -/

/-- The commutator source `Z = 2 ∇ψ·∇χ + ψ Δχ` at the scale `1`. -/
def wallCommutator (χ φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  2 * ∑ j : Fin 2, (∂[j] (weightedStream 1 φ)) x * (∂[j] χ) x +
    weightedStream 1 φ x * laplacian χ x

/-- The potential source `p = (3/4) r⁻² ψ χ` at the scale `1`. -/
def wallPotential (χ φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  3 / 4 / radius 1 x ^ 2 * weightedStream 1 φ x * χ x

variable {χ φ ω : ℝ^2 → ℝ} {a b : ℝ}

/-- The unit disc and the outside of a smaller closed disc cover the plane. -/
theorem ball_one_union_compl_closedBall (hb : b < 1) :
    ball (0 : ℝ^2) (1 / 1) ∪ (closedBall (0 : ℝ^2) b)ᶜ = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hx : ‖x‖ < 1
  · exact Or.inl (by simpa using hx)
  · refine Or.inr ?_
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    linarith [not_lt.mp hx]

/-- The localized stream `ψ χ` is `C²` on the plane. -/
theorem contDiff_wallStream (hχ : IsWallCutoff χ a b) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (fun x ↦ weightedStream 1 φ x * χ x) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union_compl_closedBall hχ.lt_one)
    ((contDiffOn_weightedStream one_pos hφ).mul (hχ.contDiff.of_le (by simp)).contDiffOn) ?_
  intro x hx
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  simp [hχ.eq_zero x (le_of_lt hx)]

/-- The localized stream has compact support. -/
theorem hasCompactSupport_wallStream (hχ : IsWallCutoff χ a b) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (fun x ↦ weightedStream 1 φ x * χ x) :=
  hχ.hasCompactSupport.mul_left

/-- The commutator vanishes on the open disc of radius `a` and outside the closed disc of
radius `b`. -/
theorem wallCommutator_eq_zero (hχ : IsWallCutoff χ a b) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : ‖x‖ < a ∨ b < ‖x‖) : wallCommutator χ φ x = 0 := by
  simp [wallCommutator, hχ.partialDeriv_eq_zero _ hx, hχ.laplacian_eq_zero hx]

/-- The commutator is `C¹`. -/
theorem contDiff_wallCommutator (hχ : IsWallCutoff χ a b) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (wallCommutator χ φ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union_compl_closedBall hχ.lt_one) ?_ ?_
  · have hw := contDiffOn_weightedStream one_pos hφ
    have hχ3 : ContDiff ℝ 3 χ := hχ.contDiff.of_le (by simp)
    unfold wallCommutator
    refine (contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦
      (contDiffOn_partialDeriv_of_contDiffOn isOpen_ball hw j).mul
        (hχ3.partialDeriv j (by norm_num)).contDiffOn)).add
      ((hw.of_le (by norm_num)).mul ?_)
    exact (hχ3.coordinate_laplacian (k := 1) (by norm_num)).contDiffOn
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact wallCommutator_eq_zero hχ φ (Or.inr hx)

/-- The commutator has compact support. -/
theorem hasCompactSupport_wallCommutator (hχ : IsWallCutoff χ a b) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (wallCommutator χ φ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) b) fun x hx ↦
    wallCommutator_eq_zero hχ φ (Or.inr (by simpa using hx))

/-- The potential source vanishes outside the open disc of radius `b`. -/
theorem wallPotential_eq_zero (hχ : IsWallCutoff χ a b) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : b ≤ ‖x‖) : wallPotential χ φ x = 0 := by
  simp [wallPotential, hχ.eq_zero x hx]

/-- The potential source is `C²`. -/
theorem contDiff_wallPotential (hχ : IsWallCutoff χ a b) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (wallPotential χ φ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union_compl_closedBall hχ.lt_one) ?_ ?_
  · have hr := contDiffOn_inv_radius_sq (c := 1) one_pos (k := 2)
    have : EqOn (wallPotential χ φ)
        (fun x ↦ 3 / 4 * (1 ^ 2 / radius 1 x ^ 2) * weightedStream 1 φ x * χ x)
        (ball (0 : ℝ^2) (1 / 1)) := by
      intro x _
      unfold wallPotential
      ring
    refine ContDiffOn.congr ?_ this
    exact ((contDiffOn_const.mul hr).mul (contDiffOn_weightedStream one_pos hφ)).mul
      (hχ.contDiff.of_le (by simp)).contDiffOn
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact wallPotential_eq_zero hχ φ (le_of_lt hx)

/-- The potential source has compact support. -/
theorem hasCompactSupport_wallPotential (hχ : IsWallCutoff χ a b) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (wallPotential χ φ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) b) fun x hx ↦
    wallPotential_eq_zero hχ φ (le_of_lt (by simpa using hx))

/-- The points of the open upper half-plane outside the cell lie outside the disc of radius
`1`. -/
theorem one_le_norm_of_notMem_rescaledDomain {x : ℝ^2} (hx1 : 0 < x 1)
    (hx : x ∉ rescaledDomain 1) : 1 ≤ ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  simp only [rescaledDomain, mem_ofPred_eq, not_and_or, not_lt, div_one] at hx
  rcases hx with hx | hx | hx
  · linarith
  · linarith
  · rw [abs_of_pos hx1] at h1; linarith

/-- **The localized equation.** On the open upper half-plane,
`-Δ(ψ χ) = χ Ω† - Z - p`. It turns the elliptic equation of the cell into a Poisson equation in
the half-plane. Proof: in the cell, the product rule and the equation
`-Δψ = Ω† - (3/4) r⁻² ψ` of the weighted stream; outside the cell the cutoff vanishes. -/
theorem neg_laplacian_wallStream (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 ω φ)
    {x : ℝ^2} (hx : 0 < x 1) :
    -laplacian (fun y ↦ weightedStream 1 φ y * χ y) x =
      χ x * weightedVorticity 1 ω x - wallCommutator χ φ x - wallPotential χ φ x := by
  by_cases hD : x ∈ rescaledDomain 1
  · have hr : 0 < radius 1 x := by
      have := hD.2.2
      unfold radius
      simp only [div_one] at this
      linarith
    have hwx : ContDiffAt ℝ 2 (weightedStream 1 φ) x :=
      hφ.contDiff.contDiffAt.mul (contDiffAt_integratingFactor hr)
    have hχx : ContDiffAt ℝ 2 χ x := (hχ.contDiff.of_le (by simp)).contDiffAt
    rw [laplacian_mul hwx hχx]
    have hdag := laplacian_mul_integratingFactor hφ.contDiff.contDiffAt hr
    have heq := hφ.equation x hD
    have hw : laplacian (weightedStream 1 φ) x =
        laplacian (fun y ↦ φ y * integratingFactor 1 y) x := rfl
    have hL : -laplacian (weightedStream 1 φ) x =
        weightedVorticity 1 ω x - 3 / 4 * (1 ^ 2 / radius 1 x ^ 2) * weightedStream 1 φ x := by
      rw [hw, hdag, heq]
      unfold weightedVorticity weightedStream
      ring
    unfold wallCommutator wallPotential
    have : laplacian (weightedStream 1 φ) x =
        -(weightedVorticity 1 ω x - 3 / 4 * (1 ^ 2 / radius 1 x ^ 2) * weightedStream 1 φ x) := by
      linarith
    rw [this]
    ring
  · have hnorm := one_le_norm_of_notMem_rescaledDomain hx hD
    have hlt : b < ‖x‖ := lt_of_lt_of_le hχ.lt_one hnorm
    have hzero : (fun y ↦ weightedStream 1 φ y * χ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hχ.eventuallyEq_zero hlt] with y hy
      simp [hy]
    rw [EuclideanLaplacian.laplacian_congr_nhds hzero, laplacian_const,
      wallCommutator_eq_zero hχ φ (Or.inr hlt), wallPotential_eq_zero hχ φ hlt.le,
      hχ.eq_zero x hlt.le]
    ring

/-- **The representation (6.20) with the cutoff `χ`.** On the closed upper half-plane the
localized stream `ψ χ` is the Green potential of `χ Ω† - Z - p`. Every estimate of the velocity
near the wall is read off from it. Proof: `ψ χ` is `C²` with compact support and vanishes on the
wall, so it is the Green potential of minus its Laplacian, which the localized equation gives. -/
theorem wallStream_eqOn_greenPotential (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 ω φ) :
    EqOn (fun x ↦ weightedStream 1 φ x * χ x)
      (halfSpaceGreenPotential fun y ↦
        χ y * weightedVorticity 1 ω y - wallCommutator χ φ y - wallPotential χ φ y)
      (closure (HalfSpace.upper 2)) := by
  have hrep := eqOn_halfSpaceGreenPotential_neg_laplacian (contDiff_wallStream hχ hφ.contDiff)
    (hasCompactSupport_wallStream hχ φ) (fun x hx ↦ by
      simp [weightedStream, hφ.boundary x (Or.inl hx)])
  have hcongr : (halfSpaceGreenPotential fun y ↦
      -laplacian (fun z ↦ weightedStream 1 φ z * χ z) y) =
      halfSpaceGreenPotential fun y ↦
        χ y * weightedVorticity 1 ω y - wallCommutator χ φ y - wallPotential χ φ y :=
    halfSpaceGreenPotential_congr fun y hy ↦ neg_laplacian_wallStream hχ hφ hy
  intro x hx
  rw [← hcongr]
  exact (hrep hx).symm

/-- **Linearity**: on the closed upper half-plane, `ψ χ = G[χ Ω†] - G[Z] - G[p]`, for a
continuous vorticity. The three potentials are estimated one by one. Proof: the three sources
are continuous with compact support, so the Green potential of their combination splits. -/
theorem wallStream_eqOn_sub (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 ω φ)
    (hω : Continuous ω) :
    EqOn (fun x ↦ weightedStream 1 φ x * χ x)
      (fun x ↦ halfSpaceGreenPotential (fun y ↦ χ y * weightedVorticity 1 ω y) x -
        halfSpaceGreenPotential (wallCommutator χ φ) x -
        halfSpaceGreenPotential (wallPotential χ φ) x)
      (closure (HalfSpace.upper 2)) := by
  intro x hx
  rw [wallStream_eqOn_greenPotential hχ hφ hx]
  have h1 : HasIntegrableHalfSpaceGreenPotential (fun y ↦ χ y * weightedVorticity 1 ω y) :=
    hasIntegrableHalfSpaceGreenPotential_of_continuous
      (hχ.contDiff.continuous.mul (continuous_weightedVorticity (c := 1) hω))
      hχ.hasCompactSupport.mul_right
  have h2 := hasIntegrableHalfSpaceGreenPotential_of_continuous
    (contDiff_wallCommutator hχ hφ.contDiff).continuous (hasCompactSupport_wallCommutator hχ φ)
  have h3 := hasIntegrableHalfSpaceGreenPotential_of_continuous
    (contDiff_wallPotential hχ hφ.contDiff).continuous (hasCompactSupport_wallPotential hχ φ)
  rw [halfSpaceGreenPotential_sub (h1.sub h2) h3, halfSpaceGreenPotential_sub h1 h2]

end Euler.BoundaryBlowup
