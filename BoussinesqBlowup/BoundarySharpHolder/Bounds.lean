/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import BoussinesqBlowup.Boundary.Interfaces.SharpHolder
import HolderConstants.Strain.Bound
import HolderConstants.Cross.Bound
import HolderConstants.Residual.Bound
import HolderConstants.Shear.Bound
import HolderConstants.Vertical.Bound
import HolderConstants.UyFar.Windows

/-!
# The sharp Hölder constants of Part I, proved

## Motivation

Do the six bounds of the sharp Hölder constants that Part I, Lemmas 3.1, 3.3, 3.4 and 3.5 state,
the hypothesis `SharpHolderConstantBounds` of `Interfaces/SharpHolder.lean`, hold (question
`bb-assumed`)?

## The idea

The library `HolderConstants` proves each of the six bounds from the integrals of PDEAtlas's
`SharpHolder` folder, the last four at the exact parameter `τ = (√q₁₁ + q₁₃)/(1 + q₁₃ √q₁₂)` of
the weight `g₁`. That parameter is `sharpHolderAnisotropy` (`sharpHolderAnisotropy_eq`), and the
six numbers of the structure are those of `HolderConstants/Constants.lean`, so the six theorems
are the six fields.

## Main results

* `sharpHolderAnisotropy_eq_tau`: `sharpHolderAnisotropy` is the parameter `τ` of
  `HolderConstants`.
* `sharpHolderConstantBounds`: `SharpHolderConstantBounds` holds, Part I, Lemmas 3.1, 3.3, 3.4
  and 3.5 with their printed numbers.

## Relations

The six fields are `HolderConstants.strainConstant_le` (Lemma 3.1), `strainCrossConstant_le`
(Lemma 3.3), `residualConstant_le` and `shearConstant_le` (Lemma 3.4),
`verticalResidualConstant_le` and `shearVerticalConstant_div_pi_le` (Lemma 3.5). The file is not a
module, because the kernel checks of `HolderConstants` are not; it is the library
`BoussinesqBoundarySharpHolder`, apart from `BoussinesqBoundaryBlowup`, whose files are modules.

## What stays open

No theorem of `BoussinesqBoundaryBlowup` takes `SharpHolderConstantBounds`: Part I uses these
numbers for the most singular part of the nonlocal Hölder terms (5.52)-(5.54), which the library
takes from the tables of Part II, Lemma 2.3 (`VelocityCertificates`). `singularStrain_horizontal_le`
and `singularStrain_vertical_le` use two of these bounds for rectangular strain integrals. The
identification with the velocity remainder and the assembly of the tables are still open.

## Reference

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
equations with smooth data I: analysis*, arXiv:2210.07191, Section 3.
-/

open IncompressibleFlow.SharpHolder

namespace Boussinesq.BoundaryBlowup

/-- The parameter `τ = g₁(1, 0)/g₁(0, 1)` of Part I, Lemmas 3.4 and 3.5 is the parameter
`HolderConstants.τ` at which the library `HolderConstants` proves them. Proof: both are
`(√q₁₁ + q₁₃)/(1 + q₁₃ √q₁₂)` (`sharpHolderAnisotropy_eq`). -/
theorem sharpHolderAnisotropy_eq_tau : sharpHolderAnisotropy = HolderConstants.τ := by
  rw [sharpHolderAnisotropy_eq]
  norm_num [holderGapCoeff, HolderConstants.τ, HolderConstants.q₁₁, HolderConstants.q₁₂,
    HolderConstants.q₁₃]

/-- **Part I, Lemmas 3.1, 3.3, 3.4 and 3.5**: the six sharp Hölder constants are at most the
printed numbers, `C₁(b) ≤ 2.55`, `C₂(a) ≤ 4.26/π`, `C₁(τ)/π ≤ 2.53`, `C₂(τ)/π ≤ 1.55`,
`C₃(τ)/π ≤ 2.60` and `C₄(τ)/π ≤ 2.61`, at the exact `τ` (the six theorems of
`HolderConstants`). -/
theorem sharpHolderConstantBounds : SharpHolderConstantBounds where
  strain := HolderConstants.strainConstant_le
  strainCross := HolderConstants.strainCrossConstant_le
  shearResidual := sharpHolderAnisotropy_eq_tau ▸ HolderConstants.residualConstant_le
  shear := sharpHolderAnisotropy_eq_tau ▸ HolderConstants.shearConstant_le
  shearVerticalResidual :=
    sharpHolderAnisotropy_eq_tau ▸ HolderConstants.verticalResidualConstant_le
  shearVertical := sharpHolderAnisotropy_eq_tau ▸ HolderConstants.shearVerticalConstant_div_pi_le

end Boussinesq.BoundaryBlowup
