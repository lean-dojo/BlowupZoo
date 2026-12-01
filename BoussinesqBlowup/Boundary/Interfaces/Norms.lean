/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Common.Euclidean
public import PDE.Spaces.Holder.Directional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Norms and functionals of the energy estimates

## Motivation

Over which set are the norms of the energy taken, and what is the strain functional `c_ω`? The
statements of the theorems and of the hypotheses use these definitions (question `bb-assumed`).

## The idea

These are the norms of Chen and Hou, Part I, Section 2.11 and Section 5, on subsets of `ℝ^2`.

* `quadrant`: the open first quadrant `ℝ²₊₊`. The energies are taken over it rather than over
  the closed quadrant because the singular weights are only meaningful off the axes; for the
  continuous functions of the argument the two suprema agree wherever the weighted function
  extends continuously.
* `supNormOn D f`: `sup_{x ∈ D} |f x|` as an extended real.
* The Hölder seminorms are the general ones of PDEAtlas:
  `HolderSpace.weightedSeminorm g D f = [f]_{C_g(D)} = sup_{x, z ∈ D} |f(x) - f(z)| g(x - z)` of
  Part I (2.82), and `HolderSpace.directionalSeminorm j α D f = [f]_{C^α_{x_j}(D)}` of Part I
  (2.81), over pairs that differ only in the coordinate `j`.
* `strainAtOrigin f`: the functional `c_ω(f) = u_x(f)(0) = -(4/π) ∫_{ℝ²₊₊} y₁ y₂ / |y|⁴ f(y) dy`
  of Part I (5.67), the strain at the origin of the velocity of the vorticity `f` odd in `x₁`.
  It is a Bochner integral, so it is meaningful when the integrand is integrable; this holds when
  the growing-weight norm `‖f φ_{g,1}‖` and the decaying-weight norm `‖f φ₁‖` are finite.

## Main results

* `quadrant`: the open first quadrant (definition).
* `supNormOn`: the sup norm on a set, with values in `[0, ∞]` (definition).
* `strainKernel`, `strainAtOrigin`: the kernel `f_*(y) = y₁ y₂ / |y|⁴` and the strain functional
  `c_ω` (definitions).

## Relations

The module uses only PDEAtlas and Mathlib. `Interfaces/Energy.lean` builds the energies from
these norms. `Stream/HalfPlaneStream.lean` and `Stream/DecayingStream.lean` prove that
`strainAtOrigin ω` is the strain at the origin of the velocity of `ω`
(`IsHalfPlaneStream.streamStrain_eq`, `IsHalfPlaneStream.streamStrain_eq_of_decay`), and
`Analysis/EnergyContinuity.lean` gives the first properties of the quadrant and of the kernel
(`isOpen_quadrant`, `abs_strainKernel_le`). Almost every module of the library uses `quadrant`.

## What stays open

This module has definitions only.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory
open scoped ENNReal

set_option linter.missingDocs true

/-- The open first quadrant `ℝ²₊₊ = {x | 0 < x₁, 0 < x₂}`. -/
def quadrant : Set (ℝ^2) :=
  {x | 0 < x 0 ∧ 0 < x 1}

/-- The sup norm `sup_{x ∈ D} |f x|` as an extended real. -/
def supNormOn (D : Set (ℝ^2)) (f : ℝ^2 → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ D, ‖f x‖ₑ

/-- The kernel `f_*(y) = y₁ y₂ / |y|⁴` of the strain functional, Part I (5.67). -/
def strainKernel (y : ℝ^2) : ℝ :=
  y 0 * y 1 / ‖y‖ ^ 4

/-- The strain functional `c_ω(f) = u_x(f)(0) = -(4/π) ⟨f, f_*⟩` of Part I (5.67), where
`⟨·, ·⟩` is the inner product over the first quadrant. For `f` odd in `x₁` it is the strain
`∂₁u(0)` of the half-plane velocity of the vorticity `f`. -/
def strainAtOrigin (f : ℝ^2 → ℝ) : ℝ :=
  -(4 / Real.pi) * ∫ y in quadrant, strainKernel y * f y

end Boussinesq.BoundaryBlowup
