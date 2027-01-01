/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# Unforced inviscid Boussinesq blowup in the upper half-plane

This file states over Mathlib alone the theorem `BoussinesqHalfPlane.unforced_blowup` of
`BoussinesqHalfPlane/Solution.lean`. The statement is equivalent to
`Boussinesq.BoundaryBlowup.FiniteTimeBlowup`, the proposition of
`BoussinesqBlowup/Boundary/Interfaces/Statements.lean`
(`BoussinesqHalfPlane.freestanding_iff`). That proposition is an existence-only form, with compactly
supported data, of Theorem 1 (p. 2) of J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of
the 2D Boussinesq and 3D Euler equations with smooth data I: Analysis*, arXiv:2210.07191v4, for the
system (2.3) (p. 5) with the symmetry (Sym) (p. 6). The zoo's statements follow the authors' version
of 9 December 2026.

The first coordinate has index `0`, the second index `1`, and the half-plane is `x 1 > 0`. The
vorticity is clockwise, `Ω = ∂₂U₁ - ∂₁U₂`. The velocity `U = (-∂₂Ψ, ∂₁Ψ)` is determined by the
stream function `Ψ`, and `U₂ = 0` on the wall follows from `Ψ = 0` there; both are written out for
the reader.

The statement asserts existence for one datum. It has no clause on uniqueness, on the place of the
blowup, on its profile or rate, or on perturbations of the datum. The solution constructed in the
library is the restriction of a doubly reflected solution on the whole plane, and its vorticity
vanishes on the wall; the statement does not say this.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoussinesqHalfPlane

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "basisVec" =>
  fun i : Fin 2 => (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin 2))

/-- **Finite-time blowup for the unforced inviscid 2D Boussinesq equations in the upper
half-plane.** There are smooth compactly supported `ω₀`, `θ₀` such that, on `x₂ ≥ 0`, `ω₀` is odd
and `θ₀` is even in `x₁` and `θ₀ = 0` where `x₁ = 0`, a time `T > 0` and functions `Ω`, `Θ`, `Ψ`,
`U` of space and time such that:

* `Ω = ω₀` and `Θ = θ₀` on `x₂ ≥ 0` at time `0`;
* `Ω` and `Θ` are jointly `C¹` on `ℝ² × [0, T)` and have a two-sided time derivative at every time
  of `[0, T)`; at each such time `Ψ` is `C²` in space, and `Ω`, `Θ` are `C^∞` on `x₂ ≥ 0`;
* `U = (-∂₂Ψ, ∂₁Ψ)`, and on `x₂ > 0` the equations `-ΔΨ = Ω`, `∂ₜΩ + U · ∇Ω = ∂₁Θ` and
  `∂ₜΘ + U · ∇Θ = 0` hold;
* on the wall `x₂ = 0` one has `Ψ = 0` and `U₂ = 0`;
* at every time of `[0, T)`, `|U|²` is integrable and `Ω` is bounded on `x₂ > 0`;
* the supremum of `|Ω|` over `x₂ > 0` tends to infinity as `t` increases to `T`: for every `K`,
  `|Ω|` exceeds `K` somewhere at every time close enough to `T`. -/
theorem unforced_blowup :
  ∃ (ω₀ θ₀ : E → ℝ) (T : ℝ) (Ω Θ Ψ : E → ℝ → ℝ) (U : E → ℝ → E),
    ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport ω₀ ∧ HasCompactSupport θ₀ ∧
    (∀ x y : E, 0 ≤ x 1 → y 0 = -x 0 → y 1 = x 1 → ω₀ y = -ω₀ x ∧ θ₀ y = θ₀ x) ∧
    (∀ x : E, 0 ≤ x 1 → x 0 = 0 → θ₀ x = 0) ∧
    0 < T ∧ (∀ x : E, 0 ≤ x 1 → Ω x 0 = ω₀ x ∧ Θ x 0 = θ₀ x) ∧
    ContDiffOn ℝ 1 (fun z : E × ℝ => Ω z.1 z.2) (univ ×ˢ Ico 0 T) ∧
    ContDiffOn ℝ 1 (fun z : E × ℝ => Θ z.1 z.2) (univ ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, DifferentiableAt ℝ (Ω x) t ∧ DifferentiableAt ℝ (Θ x) t) ∧
    (∀ t ∈ Ico 0 T, ContDiff ℝ 2 (fun x => Ψ x t) ∧
      ContDiffOn ℝ ∞ (fun x => Ω x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x => Θ x t) {x | 0 ≤ x 1}) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E,
      U x t 0 = -fderiv ℝ (fun y => Ψ y t) x (basisVec 1) ∧
      U x t 1 = fderiv ℝ (fun y => Ψ y t) x (basisVec 0)) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, 0 < x 1 →
      -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun z => Ψ z t) y (basisVec i)) x (basisVec i)) =
        Ω x t ∧
      deriv (Ω x) t + fderiv ℝ (fun y => Ω y t) x (U x t) =
        fderiv ℝ (fun y => Θ y t) x (basisVec 0) ∧
      deriv (Θ x) t + fderiv ℝ (fun y => Θ y t) x (U x t) = 0) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, x 1 = 0 → Ψ x t = 0 ∧ U x t 1 = 0) ∧
    (∀ t ∈ Ico 0 T, IntegrableOn (fun x => ‖U x t‖^2) {x | 0 < x 1} ∧
      ∃ K : ℝ, ∀ x : E, 0 < x 1 → |Ω x t| ≤ K) ∧
    ∀ K : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : E, 0 < x 1 ∧ K < |Ω x t| :=
  by sorry

end BoussinesqHalfPlane
