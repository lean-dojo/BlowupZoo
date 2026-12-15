/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Parameters
public import Constants.Web
public import CAS.Numerics.Json
import Mathlib.Tactic.NormNum

/-!
# The numbers of the scalar inequalities in the web of constants

## Motivation

How much room do the scalar inequalities of the boundary blowup leave, which number decides it,
and what changes when one number changes? (question `bb-assumed`)

## The idea

The scalar inequalities of Part I, Appendix D.1 (`ScalarInequalities`,
`Interfaces/Certificates.lean`) and the far-field limits (D.11) compare a few numbers: the threshold
`E_*`, the rates `c̄_l`, `c̄_ω` and `c̄_ω^N` of the profile, two mixed derivatives and two
residual jets of the profile at the origin, the strain budgets, the strain damping `λ̄` and the
stability rate `λ`. This module registers them in the web of constants (`Constants.Web`), with
the rows as relations between them.

`E_*` and the exponent `α_{g,n}` are definitions of `Interfaces/Parameters.lean`, so their values
are theorems. No profile is constructed in Lean, so a number of the profile has a printed value
at best, and every row is a printed relation. The web computes the margins of the rows from the
printed values, and none of it is certified.

* Each row with the margin `λ E_*`, divided by `E_*`, says that the stability rate `λ` stays below
  a limit `L` that the numbers of the profile give. The constant `bb.rate.‹row›` is a lower bound
  of that limit, and its printed derivation evaluates `L` at the values of the numbers. The
  bootstrap needs one `λ > 0` that every row allows, that is `L > 0` for every row: the
  condition `bb.bootstrap.‹row›` of each row. A row whose numbers have no value has no margin.
* The other rows are conditions. The row of a nonlinear mode, for the first one
  `μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < γ₀ E_*`, is registered with the coefficient `γ₀ = 400 E_*` of
  Part I (5.84), for which the row is the right-hand comparison of (5.84), repeated in Appendix
  D.1.3 (`nonlinearModes_iff_printed`); the analysis
  in Lean holds for every `γ_k` that meets the hypotheses, and a larger `γ_k` such as the `5 μ₆`
  of (5.83) only weakens the row (`nonlinearModes_of_printed`).
* Where Lean has the absolute value of a number of the profile, the constant is that absolute
  value, or the relation takes it (`|x| = √(x²)` in the row `bb.strainMode`).
* The scales `μ₅₁, μ₅₂, μ₆, μ₆₂, μ₇, μ₈ = 61.6, 15, 61, 35.88, 9.5, 4.5` and `μ₅ = 76` of
  `scalarScale` and `vorticityStrainScale` enter the rows as numerals: they define the energy
  `E₄` itself, so they are not inputs that a better estimate changes.
* The paper prints `c̄_l`, `c̄_ω`, `ū_x(0)`, `c_ω(F̂_{1,1}(0))`, `E_*` and `α_{g,n}`. For the
  numbers that it does not print, the consistency check `scalarWitness` and `scalarWitnessBudget`
  (`Interfaces/ScalarConsistency.lean`) chooses values for which Lean proves all ten rows at
  `λ = 1/100` and the strain damping `-1`. They are recorded as chosen values: no value of a
  profile, so no best value and no margin uses them. The web takes the damping
  `λ̄ = c_ω(F̂_{1,1}(0)) + c̄_ω` of the paper, and takes `c̄_ω^N` equal to `c̄_ω`, a choice of
  the consistency check and not a value of Part I (a printed derivation of this module). The
  strain `|u_x(ε̄)(0)|` of the Poisson error has no value, so the far-field limits have none
  either.

## Main results

* `energyThreshold_le`, `growExponent_le`: the proved values `E_* ≤ 5 · 10⁻⁶` and
  `α_{g,n} ≤ 1/3 + 10⁻⁸` of `bb.Estar` and `bb.alpha` (for the definitions).
* The constants `bb.cl`, `bb.cw`, `bb.cwN`, `bb.ux`, `bb.cF`, `bb.damp`, `bb.s` (rates, strains
  and the damping), `bb.jetOmega`, `bb.jetTheta`, `bb.resOmega`, `bb.resEta` (jets at
  the origin), `bb.strain0` to `bb.strain3`, `bb.Node` (budgets) and the
  eight limits `bb.rate.‹row›` of the stability rate, with their sources; and the printed
  derivations of `bb.cwN`, `bb.ux`, `bb.damp` and of the limits.
* The conditions `bb.finiteTime` (the margin that keeps the rate negative under the bound
  `|c_ω(ω)| < 100 E_*` of (5.124)), `bb.mode1` and `bb.mode2` ((5.84) with its right sides
  `400 E_*²` and `800 E_*²`, divided by `E_*`), `bb.strainMode` (the strain mode in
  `N_{Ŵ₂,ode}`) and the eight conditions `bb.bootstrap.‹row›`.
* `sharpHolderPrintedAnisotropy`: the value `0.582` of `τ` at which Part I prints the bounds of
  the sharp Hölder constants of Lemmas 3.4 and 3.5 (a definition, not registered in the web);
  the six bounds themselves are those of `HolderConstants/Constants.lean`.
* `holderCouplingRatio`, `growCoupling`, `growVorticityRatio`: the couplings `μ₁ = 0.668`,
  `τ₂ = 0.23` and `μ₄ = 0.065` of Part I (C.5) (definitions, not registered in the web), and
  `holderScale_eq`, `growScale_eq`: the couplings `μ_h = τ₁⁻¹ (1, μ₁, 2 μ₁)` and
  `μ_g = (τ₂ μ₄, τ₂, τ₂)` of `Interfaces/Parameters.lean` are these combinations.

## Relations

The rows are the fields of `ScalarInequalities` (`Interfaces/Certificates.lean`), the strain-mode
part of `StrainBounds.finiteRank_le` (`Interfaces/StrainBudget.lean`) and the limits (D.11) of the
far-field rows `FarFieldCertificates.decay` and `FarFieldCertificates.grow`
(`Interfaces/FarFieldCertificates.lean`); the citation of each relation names its field. The
chosen values are those of `scalarInequalities_scalarWitness`. In the library only
`Interfaces/SharpHolder.lean` imports this module, for the parameter of the sharp Hölder constants;
the record of the web (`#constants_json`) does too.

## What stays open

Every relation is printed: Lean has no profile, so no number of a profile is proved and no margin
is certified; a certificate for the numbers of a profile would give them proved values. The
fixpoint of the web assumes that a relation is monotone in its inputs in their directions, and
that is not so everywhere here, nor proved: the limits of the rate rows increase in `c̄_l` and
decrease in `c̄_ω`, `c̄_ω^N`, the jets and the budgets, but `E_*` enters a row both through
`61 E_*` and through a budget over `E_*`, the budget `N_{Ŵ₂,ode}` lowers the limit of
`strain_omega` and raises the margin of `bb.strainMode`, and the strain-mode term
`|c̄_ω^N + c_ω(F̂_{1,1}(0)) - λ̄|` is monotone in no direction. `E_*` is fixed by its
definition, and the budgets are chosen, so the web uses no worse value of either. The far-field
limits (D.11) decrease in `c̄_l`. The far-field rows with their budgets, the weighted
inequalities (D.4)-(D.16), the space-time budgets and the Euler bounds are not registered.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (2.9), (2.14), (5.84),
  (5.122), (5.124), Section 5.6.2 and Appendix D.1.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The numbers that Lean fixes -/

register_constant bb.Estar "the bootstrap threshold E_* of the energy E₄" upper
  := (energyThreshold : ℝ)
constant_source bb.Estar "Chen–Hou, Part I, (5.122)" printed := 5 / 1000000

/-- The value `E_* = 5 · 10⁻⁶` of the definition `energyThreshold`, as a value of `bb.Estar`. -/
@[bounds bb.Estar] theorem energyThreshold_le : (energyThreshold : ℝ) ≤ 5 / 1000000 := by
  norm_num [energyThreshold]

register_constant bb.alpha "the top exponent α_{g,n} of the growing weights φ_{g,2} and φ_{g,3}"
  upper := (growExponent : ℝ)
constant_source bb.alpha "Chen–Hou, Part I, (C.4)" printed := 1 / 3 + 1 / 100000000

/-- The value `α_{g,n} = 1/3 + 10⁻⁸` of the definition `growExponent`, as a value of
`bb.alpha`. -/
@[bounds bb.alpha] theorem growExponent_le : (growExponent : ℝ) ≤ 1 / 3 + 1 / 100000000 := by
  norm_num [growExponent]

/-! ### The rates of the profile and the strain damping -/

register_constant bb.cl "the spatial rate c̄_l = 2 θ̄_xx(0)/ω̄_x(0) of the profile" lower
constant_source bb.cl "Chen–Hou, Part I, (2.14)" printed := 3.00649798

register_constant bb.cw "the vorticity rate c̄_ω of the profile, with the exact velocity" upper
constant_source bb.cw "Chen–Hou, Part I, (2.14)" printed := -1.02942517

register_constant bb.cwN "the vorticity rate c̄_ω^N of the profile, with the numerical velocity"
  upper
constant_source bb.cwN "Chen–Hou, Part I, (5.94), (D.11) and (D.17); no value printed"
printed_derivation bb.cwN "this module, as the consistency check `scalarWitness`: c̄_ω^N taken \
    equal to c̄_ω, a choice and not a value of Part I" (w : bb.cw) := w

register_constant bb.ux "the strain ū_x(0) of the profile velocity at the origin" upper
constant_source bb.ux "Chen–Hou, Part I, (2.14)" printed := -2.532674
printed_derivation bb.ux "Chen–Hou, Part I, (2.9): c̄_ω = c̄_l/2 + ū_x(0) \
    (`FrozenProfile.vorticityRate`)" (w : bb.cw) (l : bb.cl) := w - l / 2

register_constant bb.cF "the strain c_ω(F̂_{1,1}(0)) of the strain mode at time 0" upper
constant_source bb.cF "Chen–Hou, Part I, Section 5.6.2 (about -2.5)" printed := -2.5

register_constant bb.damp "the strain damping λ̄_{c_ω} of the ODE for c_ω(ω)" upper
printed_derivation bb.damp "Chen–Hou, Part I, Section 5.6.2, (5.78): \
    λ̄ = c_ω(F̂_{1,1}(0)) + c̄_ω" (f : bb.cF) (w : bb.cw) := f + w

register_constant bb.s "the strain |u_x(ε̄)(0)| of the velocity of the Poisson error" upper
constant_source bb.s "Chen–Hou, Part I, (5.113) and (D.11); no value printed"

/-! ### The jets of the profile at the origin -/

register_constant bb.jetOmega "|ω̄_xy(0)|, the mixed derivative of the profile vorticity" upper
constant_source bb.jetOmega "Chen–Hou, Part I, Appendix D.1.3; no value printed"
constant_source bb.jetOmega "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 10

register_constant bb.jetTheta "|θ̄_xxy(0)|, the mixed derivative of η̄ = θ̄_x at the origin" upper
constant_source bb.jetTheta "Chen–Hou, Part I, Appendix D.1.3; no value printed"
constant_source bb.jetTheta "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 10

register_constant bb.resOmega "|∂_xy F̄₁(0)|, the jet of the vorticity residual" upper
constant_source bb.resOmega "Chen–Hou, Part I, (5.84); no value printed"
constant_source bb.resOmega "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 1000000000

register_constant bb.resEta "|∂_xy F̄₂(0)|, the jet of the residual of η = θ_x" upper
constant_source bb.resEta "Chen–Hou, Part I, (5.84); no value printed"
constant_source bb.resEta "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 1000000000

/-! ### The budgets -/

register_constant bb.strain0 "the budget Γ₀ + N₀ of the forcing of the ODE for c_ω(ω₁ χ_ode)"
  upper
constant_source bb.strain0 "Chen–Hou, Part I, (D.17), first line; no value printed"
constant_source bb.strain0 "the consistency check `scalarWitnessBudget`, Γ₀ = N₀ = E_*: chosen"
  chosen := 1 / 100000

register_constant bb.strain1 "the budget Γ₁ + N₁ of the forcing of the ODE for c_ω(η₁ χ_ode)"
  upper
constant_source bb.strain1 "Chen–Hou, Part I, (D.17), second line; no value printed"
constant_source bb.strain1 "the consistency check `scalarWitnessBudget`, Γ₁ = N₁ = E_*: chosen"
  chosen := 1 / 100000

register_constant bb.strain2 "the budget Γ₂ + N₂ of the forcing of the ODE for c_ω(η₁)" upper
constant_source bb.strain2 "Chen–Hou, Part I, (D.17), third line; no value printed"
constant_source bb.strain2 "the consistency check `scalarWitnessBudget`, Γ₂ = N₂ = E_*: chosen"
  chosen := 1 / 100000

register_constant bb.strain3 "the budget Γ₃ + N₃ of the forcing of the ODE for c_ω(ω)" upper
constant_source bb.strain3 "Chen–Hou, Part I, Appendix D.1.3, after (D.17); no value printed"
constant_source bb.strain3 "the consistency check `scalarWitnessBudget`, Γ₃ = N₃ = E_*: chosen"
  chosen := 1 / 100000

register_constant bb.Node "the budget N_{Ŵ₂,ode} of the modes in the ODE for c_ω(ω)" upper
constant_source bb.Node "Chen–Hou, Part I, Appendix D.1.3; no value printed"
constant_source bb.Node "the consistency check `scalarWitnessBudget`: chosen"
  chosen := 5 / 1000000

/-! ### The limits of the stability rate

Each row with the margin `λ E_*`, divided by `E_*`, bounds the rates `λ` that it allows. -/

register_constant bb.rate.taylorOmega "a lower bound of the limit that the Taylor ODE for \
  ω_xy(0) puts on the stability rate λ" lower
printed_derivation bb.rate.taylorOmega "Chen–Hou, Part I, Appendix D.1.3, the Taylor ODE for \
    ω_xy(0) (`ScalarInequalities.taylor_omega`)" (l : bb.cl) (w : bb.cw) (j : bb.jetOmega)
    (r : bb.resOmega) (e : bb.Estar) :=
  2 * l - w - (19 / 2 + 61 * j + 61 * (9 / 2) * e + r / e) / (9 / 2)

register_constant bb.rate.taylorTheta "a lower bound of the limit that the Taylor ODE for \
  θ_xxy(0) puts on the stability rate λ" lower
printed_derivation bb.rate.taylorTheta "Chen–Hou, Part I, Appendix D.1.3, the Taylor ODE for \
    θ_xxy(0) (`ScalarInequalities.taylor_theta`)" (l : bb.cl) (w : bb.cw) (j : bb.jetTheta)
    (r : bb.resEta) (e : bb.Estar) :=
  3 * l / 2 - w - (61 * j + 61 * (19 / 2) * e + r / e) / (19 / 2)

register_constant bb.rate.strainOmegaCutoff "a lower bound of the limit that the ODE for \
  c_ω(ω₁ χ_ode) puts on the stability rate λ" lower
printed_derivation bb.rate.strainOmegaCutoff "Chen–Hou, Part I, (D.17), first line \
    (`ScalarInequalities.strain_omega_cutoff`)" (n : bb.cwN) (g : bb.strain0) (e : bb.Estar) :=
  -n - (g / e + 15) / (308 / 5)

register_constant bb.rate.strainEtaCutoff "a lower bound of the limit that the ODE for \
  c_ω(η₁ χ_ode) puts on the stability rate λ" lower
printed_derivation bb.rate.strainEtaCutoff "Chen–Hou, Part I, (D.17), second line \
    (`ScalarInequalities.strain_eta_cutoff`)" (n : bb.cwN) (g : bb.strain1) (e : bb.Estar) :=
  -2 * n - g / (15 * e)

register_constant bb.rate.strainEta "a lower bound of the limit that the ODE for c_ω(η₁) puts on \
  the stability rate λ" lower
printed_derivation bb.rate.strainEta "Chen–Hou, Part I, (D.17), third line \
    (`ScalarInequalities.strain_eta`)" (n : bb.cwN) (g : bb.strain2) (e : bb.Estar) :=
  -2 * n - g / (3588 / 100 * e)

register_constant bb.rate.strainOmega "a lower bound of the limit that the ODE for c_ω(ω) puts on \
  the stability rate λ" lower
printed_derivation bb.rate.strainOmega "Chen–Hou, Part I, Appendix D.1.3, the ODE for c_ω(ω) \
    (`ScalarInequalities.strain_omega`)" (d : bb.damp) (g : bb.strain3) (o : bb.Node)
    (e : bb.Estar) :=
  -d - (g / e + 3588 / 100 + o / e) / 61

register_constant bb.rate.decay "a lower bound of the limit that the far-field limit of (D.4) \
  for φ₂ and φ₃ along the axis puts on the stability rate λ" lower
printed_derivation bb.rate.decay "Chen–Hou, Part I, (D.11), first inequality \
    (`FarFieldCertificates.decay`)" (l : bb.cl) (n : bb.cwN) (s : bb.s) (e : bb.Estar) :=
  -(l / 7 + 2 * n) - 3 * (61 * e + s)

register_constant bb.rate.grow "a lower bound of the limit that the far-field limit of (D.10) \
  for φ_{g,2} and φ_{g,3} along the axis puts on the stability rate λ" lower
printed_derivation bb.rate.grow "Chen–Hou, Part I, (D.11), second inequality \
    (`FarFieldCertificates.grow`)" (l : bb.cl) (a : bb.alpha) (n : bb.cwN) (s : bb.s)
    (e : bb.Estar) :=
  -(l * a + 2 * n) - 3 * (61 * e + s)

/-! ### The conditions -/

register_condition bb.finiteTime "the rate c̄_ω stays negative after the perturbation 100 E_*, \
  so the blowup time is finite"
printed_condition bb.finiteTime "Chen–Hou, Part I, after (5.124): with the printed \
    |c_ω(ω)| < 100 E_* the rate c̄_ω + c_ω(ω) stays negative, as the rescaling argument to the \
    blowup needs; the margin is not printed (`ScalarInequalities.vorticityRate_add_lt`)"
    (w : bb.cw) (e : bb.Estar) :
  w + 100 * e < 0

register_condition bb.mode1 "the coefficient of the first nonlinear mode stays below 400 E_*²"
printed_condition bb.mode1 "Chen–Hou, Part I, the estimate (5.84), first line, divided by E_*: \
    the row with γ₀ = 400 E_*, which implies the bound (5.83) with its γ₀ = 5 μ₆ \
    (`ScalarInequalities.nonlinearMode_omega` and `nonlinearModes_iff_printed`)"
    (r : bb.resOmega) (e : bb.Estar) :
  9 / 2 * 61 * e + r / e < 400 * e

register_condition bb.mode2 "the coefficient of the second nonlinear mode stays below 800 E_*²"
printed_condition bb.mode2 "Chen–Hou, Part I, the estimate (5.84), second line, divided by E_*: \
    the row with γ₁ = 800 E_*, which implies the bound (5.83) with its γ₁ = 10 μ₆ \
    (`ScalarInequalities.nonlinearMode_theta` and `nonlinearModes_iff_printed`)"
    (r : bb.resEta) (e : bb.Estar) :
  19 / 2 * 61 * e + r / e < 800 * e

register_condition bb.strainMode "the strain mode leaves room in N_{Ŵ₂,ode}: \
  μ₅ E_* |c̄_ω^N + c_ω(F̂_{1,1}(0)) - λ̄| ≤ N_{Ŵ₂,ode}"
printed_condition bb.strainMode "Chen–Hou, Part I, Appendix D.1.3, the term of the strain mode, \
    in units of E_* (`StrainBounds.finiteRank_le`); with c̄_ω^N = c̄_ω and \
    λ̄ = c_ω(F̂_{1,1}(0)) + c̄_ω the term vanishes, so the margin measures the budget N_{Ŵ₂,ode} \
    alone" (n : bb.cwN) (f : bb.cF) (d : bb.damp) (o : bb.Node) (e : bb.Estar) :
  76 * Real.sqrt ((n + f - d) ^ 2) ≤ o / e

/-! The bootstrap needs one stability rate `λ > 0` that every row allows
(`ScalarInequalities.rate_pos`, Part I, (D.4)-(D.17)): the limit of every row is positive. -/

register_condition bb.bootstrap.taylorOmega "the Taylor ODE for ω_xy(0) allows a positive \
  stability rate"
printed_condition bb.bootstrap.taylorOmega "Chen–Hou, Part I, Appendix D.1.3, λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.taylorOmega) : 0 < r
register_condition bb.bootstrap.taylorTheta "the Taylor ODE for θ_xxy(0) allows a positive \
  stability rate"
printed_condition bb.bootstrap.taylorTheta "Chen–Hou, Part I, Appendix D.1.3, λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.taylorTheta) : 0 < r
register_condition bb.bootstrap.strainOmegaCutoff "the ODE for c_ω(ω₁ χ_ode) allows a positive \
  stability rate"
printed_condition bb.bootstrap.strainOmegaCutoff "Chen–Hou, Part I, (D.17), λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.strainOmegaCutoff) : 0 < r
register_condition bb.bootstrap.strainEtaCutoff "the ODE for c_ω(η₁ χ_ode) allows a positive \
  stability rate"
printed_condition bb.bootstrap.strainEtaCutoff "Chen–Hou, Part I, (D.17), λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.strainEtaCutoff) : 0 < r
register_condition bb.bootstrap.strainEta "the ODE for c_ω(η₁) allows a positive stability rate"
printed_condition bb.bootstrap.strainEta "Chen–Hou, Part I, (D.17), λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.strainEta) : 0 < r
register_condition bb.bootstrap.strainOmega "the ODE for c_ω(ω) allows a positive stability rate"
printed_condition bb.bootstrap.strainOmega "Chen–Hou, Part I, Appendix D.1.3, λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.strainOmega) : 0 < r
register_condition bb.bootstrap.decay "the far-field limit of (D.4) allows a positive stability \
  rate"
printed_condition bb.bootstrap.decay "Chen–Hou, Part I, (D.11), λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.decay) : 0 < r
register_condition bb.bootstrap.grow "the far-field limit of (D.10) allows a positive stability \
  rate"
printed_condition bb.bootstrap.grow "Chen–Hou, Part I, (D.11), λ > 0 \
    (`ScalarInequalities.rate_pos`)" (r : bb.rate.grow) : 0 < r

/-! ### The printed parameter of the sharp Hölder constants

The six printed bounds of `SharpHolderConstantBounds` (`Interfaces/SharpHolder.lean`), Part I,
Lemmas 3.1, 3.3, 3.4 and 3.5, are `HolderConstants.uxX`, `uxY`, `vxX`, `uyX`, `vxY` and `uyY` of
the library `HolderConstants`, which proves them. Here is the value of `τ` at which Part I prints
the last four. No relation of the web uses it, so it is not registered. -/

/-- The value `0.582` of `τ` at which Part I, Lemmas 3.4 and 3.5 print their bounds; Part I
defines `τ = g₁(1, 0)/g₁(0, 1)` exactly, "whose value is about 0.582" (Section 3.1). -/
def sharpHolderPrintedAnisotropy : ℚ := 582 / 1000

/-! ### The couplings of the energies

The couplings `μ₁`, `τ₂` and `μ₄` of Part I (C.5), from which Part I builds the Hölder couplings
`μ_h` of the energy `E₂` (5.32) and the couplings `μ_g` of the growing-weight norms of the energy
`E₃` (5.59). `Interfaces/Parameters.lean` defines `μ_h` and `μ_g` by their printed values;
`holderScale_eq` and `growScale_eq` prove that these are the combinations of (C.5) and (5.59). No
relation of the web uses the couplings, so they are not registered. -/

/-- The coupling `μ₁ = 0.668` of the Hölder seminorm of `η` in the energy, with `μ₂ = 2 μ₁` that
of `ξ`, Part I (2.70) and (C.5). -/
def holderCouplingRatio : ℚ := 668 / 1000

/-- The coupling `τ₂ = 0.23` of the growing-weight norms in the energy `E₃`, Part I (5.59) and
(C.5). -/
def growCoupling : ℚ := 23 / 100

/-- The coupling `μ₄ = 0.065` of the growing-weight norm of `ω` against those of `η` and `ξ` in
the energy `E₃`, Part I (5.59) and (C.5). -/
def growVorticityRatio : ℚ := 65 / 1000

/-- The Hölder couplings of the energy are `μ_h = τ₁⁻¹ (1, μ₁, μ₂)` with `μ₂ = 2 μ₁`, Part I
(C.5). -/
theorem holderScale_eq : holderScale = ![1 / holderCoupling, holderCouplingRatio / holderCoupling,
    2 * holderCouplingRatio / holderCoupling] := by
  norm_num [holderScale, holderCouplingRatio, holderCoupling]

/-- The couplings of the growing-weight norms are `μ_g = (τ₂ μ₄, τ₂, τ₂)`, Part I (5.59) and
(C.5). -/
theorem growScale_eq :
    growScale = ![growCoupling * growVorticityRatio, growCoupling, growCoupling] := by
  norm_num [growScale, growCoupling, growVorticityRatio]

/-- The binary64 divisors corresponding to (C.5)'s `μ₅₁` (cutoff) and `μ₆₂` (uncut).
These are the exact values of the two machine literals, not a change to `scalarScale`. -/
def binaryStrainDivisor (cutoff : Bool) : ℚ :=
  if cutoff then
    (json_data% (include_str "Constants.json") "cutoffStrainDivisor" : ℚ)
  else (json_data% (include_str "Constants.json") "uncutStrainDivisor" : ℚ)

/-- Directional divisor in the growing global velocity supremum, the binary64 value of 0.02
in the December calculation of (5.60). It does not multiply the growing vorticity supremum. -/
def growingDirectionDivisor : ℚ :=
  (json_data% (include_str "Constants.json") "growingDirectionDivisor" : ℚ)

/-- Sufficient analytic cutoff for comparing the two radial tail masses, not a mesh endpoint. -/
def signedSlopeComparisonRadius : ℚ := 1 / 256

/-- Leading radial exponent in the computed decay weight, binary64 −2.4. -/
def binaryVorticityLead : ℚ := (json_data% (include_str "Constants.json") "binaryVorticityLead" : ℚ)

/-- Terminal radial exponent in the computed decay weight, binary64 −1/6. -/
def binaryVorticityTail : ℚ := (json_data% (include_str "Constants.json") "binaryVorticityTail" : ℚ)

/-- Middle coefficient in the computed decay weight, binary64 0.6. -/
def binaryVorticityMiddleCoeff : ℚ :=
  (json_data% (include_str "Constants.json") "binaryVorticityMiddleCoeff" : ℚ)

/-- Terminal coefficient in the computed decay weight, binary64 0.3. -/
def binaryVorticityTailCoeff : ℚ :=
  (json_data% (include_str "Constants.json") "binaryVorticityTailCoeff" : ℚ)

/-- Compensation for rounding the two elliptic weight coefficients in the source tables. -/
def regionalEllipticFactor : ℚ := 3 / 10 / binaryVorticityTailCoeff

/-- IEEE binary64 word immediately below the exact bootstrap energy `energyThreshold`. -/
def energyThresholdFloorWord : ℕ :=
  (json_data% (include_str "Constants.json") "energyThresholdFloorWord" : ℕ)

/-- The seven intervals before the eighth knot, each split into 48 for the origin residual
estimate (Part II, Appendix C.1; the December origin refinement). -/
def originMomentCells : ℕ := 7 * 48

/-- Product enclosed by interval multiplication of the binary inputs 0.23 and 0.065 in (C.1). -/
def binaryVorticityScale : ℚ :=
  (json_data% (include_str "Constants.json") "binaryGrowCoupling" : ℚ) *
    (json_data% (include_str "Constants.json") "binaryGrowVorticityRatio" : ℚ)

/-- Inflation sufficient for the inverse vorticity-weight comparison. -/
def vorticityWeightInflation : ℚ := 1 + 8 / 2 ^ 53

/-- Binary64 inflation of the saved functional prices: test at 1.002, budget at 1.01. -/
def binaryFunctionalScale (budget : Bool) : ℚ :=
  if budget then
    (json_data% (include_str "Constants.json") "functionalBudgetScale" : ℚ)
  else (json_data% (include_str "Constants.json") "functionalTestScale" : ℚ)

/-- Binary64 terminal coefficient 0.2 in the vorticity Hölder weight of (C.1a). -/
def binaryHolderTailCoeff : ℚ :=
  (json_data% (include_str "Constants.json") "binaryHolderTailCoeff" : ℚ)

/-- Exponent shift from the printed vorticity Hölder tail to its binary64 value. -/
def axisSlopeRoundingShift : ℚ := binaryVorticityTail + 1 / 6

/-- Proved one-sided factors for the signed change of the radial slope, not tabulated margins. -/
def axisSlopeLossFactors : ℚ × ℚ := (2 / 5, 46)

/-- Global domain conversion factors, not local budgets: the supremum uses the ratio bound;
the directional increment pays it once for the field and twice for movement of the ratio. -/
def poissonDomainFactor (directional : Bool) : ℚ :=
  let ratio : ℚ := 2
  if directional then ratio + 2 * ratio else ratio

/-- Binary64 word below the shifted last exponent in the milder vorticity or temperature
weight in the refined product check. -/
def shiftedHolderFloorWord (temperature : Bool) : ℕ :=
  if temperature then
    (json_data% (include_str "Constants.json") "shiftedTemperatureFloorWord" : ℕ)
  else (json_data% (include_str "Constants.json") "shiftedVorticityFloorWord" : ℕ)

/-- Binary64 Hölder weight coefficients in the three (C.1a) rows. The fourth
slot of the first row is unused. The temperature rows coincide. -/
def binaryHolderWeightCoeff (component : Fin 3) : Fin 4 → ℚ :=
  if component = 0 then ![1, 1 / 2, binaryHolderTailCoeff, 0]
  else ![(json_data% (include_str "Constants.json") "temperatureHolderLeadCoeff" : ℚ),
    (json_data% (include_str "Constants.json") "temperatureHolderSecondCoeff" : ℚ),
    binaryVorticityTailCoeff,
    (json_data% (include_str "Constants.json") "temperatureHolderTailCoeff" : ℚ)]

/-- Unshifted powers of the binary temperature weight in `Prep_hol_wgV.m`.
Only the last exponent differs from the corresponding entry in (C.1a). -/
def binaryTemperatureExponent (term : Fin 4) : ℚ :=
  if term = 3 then -binaryVorticityTail else holderWeightExponent 1 term

/-- Outer radius and proved absolute roundoff allowance for the bounded exterior
temperature-weight comparison. Neither number asserts a margin in a stored table. -/
def temperatureCellReserve : ℚ × ℚ := (64, 1 / 10 ^ 14)

/-- Lower binary64 words of the open gaps for the coefficient and the negative power in
the ordinary derivative of the vorticity tail (`WG_radial`, first derivative branch). -/
def holderDerivativeFloorWord (exponent : Bool) : ℕ :=
  if exponent then
    (json_data% (include_str "Constants.json") "derivativeExponentFloorWord" : ℕ)
  else (json_data% (include_str "Constants.json") "derivativeCoefficientFloorWord" : ℕ)

/-- Numerator and reciprocal scale in the unrounded construction of the source energy. -/
def modeArchiveEnergyInput : ℕ × ℕ := (5, 10 ^ 6)

/-- Printed nonlinear-mode multipliers, in the order vorticity then merged temperature. -/
def modeArchiveScale (k : Fin 2) : ℕ := if k = 0 then 400 else 800

/-- Reciprocal tolerance denominators: functional diagnostic, then time accumulation. -/
def modePaddingDenominators : ℕ × ℕ := (500, 100)

/-- Absolute moments of the four derivative coefficients on the centered time slab,
Part II, Section 3.4. Their values are proved by integration in `modeCubic_stopped_price`. -/
def modeSlabMoment : Fin 4 → ℚ := ![3, 9 / 4, 9 / 8, 27 / 64]

/-- Bulk quadrature factor for the origin functional (Part II, §4.1.1):
the fourth-order inverse power has second-derivative factor 120 before the trapezoid divisor. -/
noncomputable def originBulkQuadratureFactor : ℝ := 6 * 4 * (4 + 1) / 12

/-- Common multiplier of the first-gradient decay coefficients in (C.3).
The numerical weight rounds this multiplier before multiplying each unscaled coefficient. -/
def etaDecayMultiplier : ℚ := 917 / 1000

/-- Absolute upper-numerator corrections for (C.3) on the unit disk, in the order of
the two gradients. Derived from the rounded products and exponents, not archive inputs. -/
def gradientCornerAllowance (component : Fin 3) : ℚ :=
  (if component = 1 then 4 else 11) / 2 ^ 57

end Boussinesq.BoundaryBlowup
