/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import BoussinesqBlowup.Boundary.Interfaces.Weights
public import HolderConstants.Constants
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.StrainTransport
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.StrainVertical
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearHolder
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVertical

/-!
# The numbers of the sharp Hölder estimates

## Motivation

Which numbers of the sharp Hölder estimates of Part I, Section 3 does the blowup rest on, and in
what form (question `bb-assumed`)?

## The idea

The general library proves the estimates of Lemmas 3.1, 3.3, 3.4 and 3.5 of Part I with their
constants as integrals: `strainConstant` (`C₁(b)` of Lemma 3.1), `strainCrossConstant` (`C₂(a)`
of Lemma 3.3), `shearResidualConstant` and `shearConstant` (`C₁(τ)` and `C₂(τ)` of Lemma 3.4),
`shearVerticalResidualConstant` and `shearVerticalConstant` (`C₃(τ)` and `C₄(τ)` of Lemma 3.5).
Part I bounds them by the numbers `2.55`, `4.26/π`, `2.53 π`, `1.55 π`, `2.60 π` and `2.61 π`,
the last four at `τ = 0.582`. `SharpHolderConstantBounds` is the statement that these bounds
hold, with the numbers of `HolderConstants/Constants.lean`, at the parameter
`τ = g₁(1, 0)/g₁(0, 1)` with which Part I applies Lemmas 3.4 and 3.5 (`sharpHolderAnisotropy`,
about `0.58186`). The library `HolderConstants` proves the six bounds, and
`Boussinesq.BoundaryBlowup.sharpHolderConstantBounds` (`BoundarySharpHolder/Bounds.lean`, library
`BoussinesqBoundarySharpHolder`) is the statement built from them.

Part I uses these numbers for the most singular part of the nonlocal terms of its Hölder
estimates, (5.52)-(5.54) in Section 5.4.5, and the estimates of Part II, Section 4 for the more
regular part; together they give the coefficients of (5.54). No inequality of Appendix D of Part I
and no step of its supplement uses them otherwise. In this library the Hölder bounds of the velocity
are the tables of Part II, Lemma 2.3, all of them taken from the hypothesis `VelocityCertificates`,
so no theorem of the library takes `SharpHolderConstantBounds`, and no headline has it as a
hypothesis. Since it is proved, deriving the singular part of these tables from the constants
would add no hypothesis.

## Main results

* `sharpHolderAnisotropy`: the parameter `τ = g₁(1, 0)/g₁(0, 1)` of Part I, Lemmas 3.4 and 3.5
  (definition), with its closed form `sharpHolderAnisotropy_eq` and the bound
  `sharpHolderAnisotropy_le` by the printed `0.582`.
* `SharpHolderConstantBounds`: the bounds of the six constants that Part I uses (proved in
  `BoundarySharpHolder/Bounds.lean`; no theorem of the library takes it).
* `SharpHolderConstantBounds.of_printed`: the bounds as Part I prints them, at `τ = 0.582`,
  imply `SharpHolderConstantBounds`, since the four constants of Lemmas 3.4 and 3.5 are
  nondecreasing in `τ`.

## Relations

The constants are those of `PDE/Fluid/Incompressible/HalfPlane/SharpHolder` in the general
library, which proves the analytic parts of the lemmas; the numbers are `HolderConstants.uxX`,
`uxY`, `vxX`, `uyX`, `vxY` and `uyY` of `HolderConstants/Constants.lean`, and
`sharpHolderPrintedAnisotropy` of `Interfaces/Constants.lean`; the weight `g₁` is `holderGap 0`
of `Interfaces/Weights.lean`. The six bounds are proved in the library `HolderConstants`, and
`sharpHolderConstantBounds` of `BoundarySharpHolder/Bounds.lean` assembles them; that file is not
a module, as the kernel checks of `HolderConstants` are not, so it is not in this library.

## What stays open

The singular part of the Hölder tables of Part II, Lemma 2.3 is not derived from these bounds.

## Reference

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
equations with smooth data I: analysis*, arXiv:2210.07191, Section 3.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

open IncompressibleFlow.SharpHolder
open scoped ENNReal

/-- The parameter `τ = g₁(1, 0)/g₁(0, 1)` of Part I, Lemmas 3.4 and 3.5, at which Part I applies
them ("whose value is about 0.582"): the ratio of the gap weight `g₁` in the two directions. -/
def sharpHolderAnisotropy : ℝ :=
  holderGap 0 (EuclideanSpace.single 0 1) / holderGap 0 (EuclideanSpace.single 1 1)

/-- `τ = (√q₁₁ + q₁₃)/(1 + q₁₃ √q₁₂)`. Proof: `g₁(1, 0) = 1` and
`g₁(0, 1) = (1 + q₁₃ √q₁₂)/(√q₁₁ + q₁₃)`. -/
theorem sharpHolderAnisotropy_eq :
    sharpHolderAnisotropy =
      (√(holderGapCoeff 0 0 : ℝ) + holderGapCoeff 0 2) /
        (1 + holderGapCoeff 0 2 * √(holderGapCoeff 0 1 : ℝ)) := by
  have hq : ∀ j, 0 < (holderGapCoeff 0 j : ℝ) := fun j ↦ by
    fin_cases j <;> norm_num [holderGapCoeff]
  simp only [sharpHolderAnisotropy, holderGap]
  rw [anisotropicWeight_single_zero hq abs_one, anisotropicWeight_single_one, one_div_div]

/-- `τ ≤ 0.582`, the value at which Part I prints the bounds of Lemmas 3.4 and 3.5. Proof:
`√0.12 ≤ 0.34655` and `√0.01 = 0.1`. -/
theorem sharpHolderAnisotropy_le : sharpHolderAnisotropy ≤ (sharpHolderPrintedAnisotropy : ℝ) := by
  have h₀ : (holderGapCoeff 0 0 : ℝ) = 12 / 100 := by norm_num [holderGapCoeff]
  have h₁ : (holderGapCoeff 0 1 : ℝ) = (1 / 10) ^ 2 := by norm_num [holderGapCoeff]
  have h₂ : (holderGapCoeff 0 2 : ℝ) = 1 / 4 := by norm_num [holderGapCoeff]
  have hP : (sharpHolderPrintedAnisotropy : ℝ) = 582 / 1000 := by
    norm_num [sharpHolderPrintedAnisotropy]
  have hs : √(12 / 100 : ℝ) ≤ 34655 / 100000 :=
    calc √(12 / 100 : ℝ) ≤ √((34655 / 100000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 34655 / 100000 := Real.sqrt_sq (by norm_num)
  rw [sharpHolderAnisotropy_eq, h₀, h₁, h₂, Real.sqrt_sq (by norm_num), hP,
    div_le_iff₀ (by norm_num)]
  linarith

/-- `(a + τ b)/c` is nondecreasing in `τ`: the form in which `τ` enters the four constants of
Lemmas 3.4 and 3.5. -/
private theorem monotone_add_ofReal_mul_div (a b c : ℝ≥0∞) :
    Monotone fun τ : ℝ ↦ (a + ENNReal.ofReal τ * b) / c := by
  intro _ _ h
  dsimp only
  gcongr

/-- The bounds of the sharp Hölder constants that Part I uses, at the parameter
`τ = g₁(1, 0)/g₁(0, 1)` of the weight `g₁` (`sharpHolderAnisotropy`): Lemma 3.1 (`C₁(b)`),
Lemma 3.3 (`C₂(a)`), Lemma 3.4 (`C₁(τ)`, `C₂(τ)`) and Lemma 3.5 (`C₃(τ)`, `C₄(τ)`), with the
numbers of `HolderConstants/Constants.lean`. Part I prints the last four at `τ = 0.582`, which
implies these (`SharpHolderConstantBounds.of_printed`). It holds: `sharpHolderConstantBounds`
(`BoundarySharpHolder/Bounds.lean`) builds it from the six theorems of `HolderConstants`. No
theorem of the library takes it: Part I uses the numbers for the most singular part of the
nonlocal Hölder terms (5.52)-(5.54), which here are tables of Part II, Lemma 2.3, the hypothesis
`VelocityCertificates`. -/
structure SharpHolderConstantBounds : Prop where
  /-- Part I, Lemma 3.1: `C₁(b) ≤ 2.55` for every `b` (the estimate of `u_x` in `x`). -/
  strain : ∀ b : ℝ, strainConstant b ≤ ENNReal.ofReal (HolderConstants.uxX : ℝ)
  /-- Part I, Lemma 3.3: `C₂(a) ≤ 4.26/π` for every `a` (the estimate of `u_x` in `y`). -/
  strainCross : ∀ a : ℝ,
    strainCrossConstant a ≤ ENNReal.ofReal ((HolderConstants.uxY : ℝ) / Real.pi)
  /-- Part I, Lemma 3.4: `C₁(τ)/π ≤ 2.53` (the estimate of `v_x` in `x`). -/
  shearResidual : shearResidualConstant sharpHolderAnisotropy / ENNReal.ofReal Real.pi ≤
    ENNReal.ofReal (HolderConstants.vxX : ℝ)
  /-- Part I, Lemma 3.4: `C₂(τ)/π ≤ 1.55` (the estimate of `u_y` in `x`). -/
  shear : shearConstant sharpHolderAnisotropy / ENNReal.ofReal Real.pi ≤
    ENNReal.ofReal (HolderConstants.uyX : ℝ)
  /-- Part I, Lemma 3.5: `C₃(τ)/π ≤ 2.60` (the estimate of `v_x` in `y`). -/
  shearVerticalResidual :
    shearVerticalResidualConstant sharpHolderAnisotropy / ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal (HolderConstants.vxY : ℝ)
  /-- Part I, Lemma 3.5: `C₄(τ)/π ≤ 2.61` (the estimate of `u_y` in `y`). -/
  shearVertical : shearVerticalConstant sharpHolderAnisotropy / ENNReal.ofReal Real.pi ≤
    ENNReal.ofReal (HolderConstants.uyY : ℝ)

/-- The bounds as Part I prints them, those of Lemmas 3.4 and 3.5 at `τ = 0.582`, imply
`SharpHolderConstantBounds`. Proof: `sharpHolderAnisotropy ≤ 0.582`, and the four constants of
Lemmas 3.4 and 3.5 are nondecreasing in `τ`, which enters each of them as `τ` times a
nonnegative term. -/
theorem SharpHolderConstantBounds.of_printed
    (strain : ∀ b : ℝ, strainConstant b ≤ ENNReal.ofReal (HolderConstants.uxX : ℝ))
    (strainCross : ∀ a : ℝ,
      strainCrossConstant a ≤ ENNReal.ofReal ((HolderConstants.uxY : ℝ) / Real.pi))
    (shearResidual : shearResidualConstant (sharpHolderPrintedAnisotropy : ℝ) /
      ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (HolderConstants.vxX : ℝ))
    (shear : shearConstant (sharpHolderPrintedAnisotropy : ℝ) / ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal (HolderConstants.uyX : ℝ))
    (shearVerticalResidual : shearVerticalResidualConstant (sharpHolderPrintedAnisotropy : ℝ) /
      ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (HolderConstants.vxY : ℝ))
    (shearVertical : shearVerticalConstant (sharpHolderPrintedAnisotropy : ℝ) /
      ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (HolderConstants.uyY : ℝ)) :
    SharpHolderConstantBounds where
  strain := strain
  strainCross := strainCross
  shearResidual := (ENNReal.div_le_div_right (iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iSup_mono fun _ ↦ iSup_mono fun _ ↦
      monotone_add_ofReal_mul_div _ _ _ sharpHolderAnisotropy_le) _).trans shearResidual
  shear := (ENNReal.div_le_div_right (iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iSup_mono fun _ ↦ iSup_mono fun _ ↦
      monotone_add_ofReal_mul_div _ _ _ sharpHolderAnisotropy_le) _).trans shear
  shearVerticalResidual := (ENNReal.div_le_div_right
    (monotone_add_ofReal_mul_div _ _ _ sharpHolderAnisotropy_le) _).trans shearVerticalResidual
  shearVertical := (ENNReal.div_le_div_right (iSup_mono fun _ ↦ iSup_mono fun _ ↦
    monotone_add_ofReal_mul_div _ _ _ sharpHolderAnisotropy_le) _).trans shearVertical

end Boussinesq.BoundaryBlowup
