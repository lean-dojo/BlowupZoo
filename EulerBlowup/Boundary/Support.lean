/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.DynamicRescaling
public import PDE.Fluid.Euler.Axisymmetric.CylinderMeridian

/-!
# The rescaled cell and the support size

## Motivation

The Euler system near the wall is close to the Boussinesq system only where `C_l y` is small.
In which quantity is the distance of the support of the rescaled solution from the wall point
measured, so that the bootstrap can assume that the scale times this quantity is small? (the
support size of the bootstrap, step 4 of the Euler outline; question `bb-euler`)

## The idea

For an `L`-periodic flow the rescaled fields (6.10) are `L / C_l`-periodic in `x`, so the
rescaled problem lives on the cell

```text
{(x, y) : |x| ≤ L / (2 C_l), 0 ≤ y ≤ 1 / C_l},
```

which for `L = 2` is the domain `D̃₁` of Chen and Hou, Part I (6.12). Definition 6.2 measures
the support of `(θ, ω)` inside this cell: `S̊(τ)` is the infimum of the radii `ρ` with
`θ = ω = 0` on the cell outside the disk of radius `ρ`, and `S(τ) = max(S̊(τ), S̊(0), 1)`. The
infimum need not be attained, so the fields vanish where `‖x‖ > S(τ)`
(`eq_zero_of_supportSize_lt`). After the change of variables the physical fields vanish
outside the half-disk of radius `C_l S` around `(r, z) = (1, 0)` in the first period, and the
radius is at least `1 - C_l S` on the support. So a bound on `C_l S` keeps the support near the
wall point, away from the axis.

## Main results

* `cell`: the cell `{|x| ≤ L / (2 C_l), 0 ≤ y ≤ 1 / C_l}` (definition).
* `IsSupportedWithin`: `θ` and `ω` vanish at a time on the cell outside the disk of radius `ρ`
  (definition).
* `supportRadius`, `supportSize`: `S̊(t)` and `S(τ) = max(S̊(τ), S̊(0), 1)` of Definition 6.2,
  the second for a time-dependent scale (definitions). `S̊(t)` is `0` if no radius is admissible.
* `one_le_supportSize`: `S(τ) ≥ 1` (**all** fields, periods and scales).
* `eq_zero_of_supportRadius_lt`, `eq_zero_of_supportSize_lt`: the fields vanish on the cell
  where `‖x‖ > S̊(t)`, hence where `‖x‖ > S(τ)` (**all** fields and times at which some radius
  is admissible).

## Relations

The fields are `Boussinesq.VorticityStreamFields` of PDEAtlas; the module uses nothing else.

`SupportTransport.lean` extends the vanishing from the cell to the closed upper half-plane for
solutions of the rescaled system (`IsRescaledSolutionOn.eq_zero_of_supportSize_lt_norm`), and
`SupportControl.lean` bounds `C_l(t) (1 + S(t))` (`scale_mul_one_add_supportSize_le`). The
modules of `Stability` state the bootstrap assumption and the error terms `C_l S` with
`supportSize`; `one_le_supportSize` is used there in more than twenty estimates.
`le_supportRadius_zero` (`Stability/Closing.lean`) bounds the support radius at time zero from
both sides.

## What stays open

No bound of the support size is proved here, and the statement about the physical fields in
the half-disk of radius `C_l S` is not a theorem of this module. The existence of an admissible
radius is a hypothesis of the two vanishing lemmas.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.12) and Definition 6.2.
-/

@[expose] public section

namespace Euler.BoundaryBlowup

open EuclideanSpace
open Boussinesq Euler.Cylinder

set_option linter.missingDocs true

noncomputable section

/-- The rescaled cell `{|x| ≤ L / (2 C_l), 0 ≤ y ≤ 1 / C_l}`, Part I (6.12) for `L = 2`. -/
def cell (L Cl : ℝ) : Set (ℝ^2) :=
  {x | |x 0| ≤ L / (2 * Cl) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / Cl}

/-- `θ` and `ω` vanish at time `t` on the cell outside the disk of radius `ρ`. -/
def IsSupportedWithin (fields : VorticityStreamFields) (L Cl ρ t : ℝ) : Prop :=
  ∀ ⦃x : ℝ^2⦄, x ∈ cell L Cl → ρ ≤ ‖x‖ → fields.temperature x t = 0 ∧ fields.vorticity x t = 0

/-- The support radius `S̊(t)` of Definition 6.2: the infimum of the admissible radii `ρ ≥ 0`,
those outside which `θ` and `ω` vanish on the cell. It is `0` if there is no admissible radius. -/
def supportRadius (fields : VorticityStreamFields) (L Cl t : ℝ) : ℝ :=
  sInf {ρ | 0 ≤ ρ ∧ IsSupportedWithin fields L Cl ρ t}

/-- The support size `S(τ) = max(S̊(τ), S̊(0), 1)` of Definition 6.2, for a time-dependent
scale `C_l`. -/
def supportSize (fields : VorticityStreamFields) (L : ℝ) (Cl : ℝ → ℝ) (τ : ℝ) : ℝ :=
  max (max (supportRadius fields L (Cl τ) τ) (supportRadius fields L (Cl 0) 0)) 1

/-- The support size is at least one. -/
theorem one_le_supportSize (fields : VorticityStreamFields) (L : ℝ) (Cl : ℝ → ℝ) (τ : ℝ) :
    1 ≤ supportSize fields L Cl τ :=
  le_max_right _ _

/-- The fields vanish on the cell outside the closed disk of radius `S̊(t)`, provided some
radius is admissible. -/
theorem eq_zero_of_supportRadius_lt {fields : VorticityStreamFields} {L Cl t : ℝ}
    (hne : ∃ ρ, 0 ≤ ρ ∧ IsSupportedWithin fields L Cl ρ t) {x : ℝ^2} (hx : x ∈ cell L Cl)
    (hlt : supportRadius fields L Cl t < ‖x‖) :
    fields.temperature x t = 0 ∧ fields.vorticity x t = 0 := by
  have hbdd : BddBelow {ρ | 0 ≤ ρ ∧ IsSupportedWithin fields L Cl ρ t} :=
    ⟨0, fun ρ hρ ↦ hρ.1⟩
  obtain ⟨ρ, hρ, hρx⟩ := (csInf_lt_iff hbdd hne).1 hlt
  exact hρ.2 hx hρx.le

/-- The fields vanish on the cell outside the closed disk of radius `S(τ)`, provided some
radius is admissible at time `τ`. -/
theorem eq_zero_of_supportSize_lt {fields : VorticityStreamFields} {L : ℝ} {Cl : ℝ → ℝ} {τ : ℝ}
    (hne : ∃ ρ, 0 ≤ ρ ∧ IsSupportedWithin fields L (Cl τ) ρ τ) {x : ℝ^2}
    (hx : x ∈ cell L (Cl τ)) (hlt : supportSize fields L Cl τ < ‖x‖) :
    fields.temperature x τ = 0 ∧ fields.vorticity x τ = 0 :=
  eq_zero_of_supportRadius_lt hne hx
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlt)

end

end Euler.BoundaryBlowup
