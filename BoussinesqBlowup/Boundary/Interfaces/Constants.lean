/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Parameters
public import Constants.Web
import Mathlib.Tactic.NormNum

/-!
# The numbers of the scalar inequalities in the web of constants

## Motivation

How much room do the scalar inequalities of the boundary blowup leave, which number decides it,
and what changes when one number changes? (question `bb-assumed`)

## The idea

The scalar inequalities of Part I, Appendix D.1 (`ScalarInequalities`,
`Interfaces/Certificates.lean`) and the far-field limits (D.11) compare a few numbers: the threshold
`E_*`, the rates `c̄_l`, `c̄_ω` and `c̄_ω^N` of the profile, two mixed derivatives and three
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
* The other rows are conditions. The two rows of a nonlinear mode, for the first one
  `μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < γ₀ E_*` and `γ₀ ≤ 5 μ₆`, are one condition, with `γ_k` at its cap.
* Where Lean has the absolute value of a number of the profile, the constant is that absolute
  value, or the relation takes it (`|c̄_ω| = √(c̄_ω²)` in the coupling rows).
* The scales `μ₅₁, μ₅₂, μ₆, μ₆₂, μ₇, μ₈ = 61, 15, 61, 35.88, 9.5, 4.5` and `μ₅ = 76` of
  `scalarScale` and `vorticityStrainScale` enter the rows as numerals: they define the energy
  `E₄` itself, so they are not inputs that a better estimate changes.
* The paper prints `c̄_l`, `c̄_ω`, `ū_x(0)`, `c_ω(F̂_{1,1}(0))`, `E_*` and `α_{g,n}`. For the
  numbers that it does not print, the consistency check `scalarWitness` and `scalarWitnessBudget`
  (`Interfaces/ScalarConsistency.lean`) chooses values for which Lean proves all thirteen rows at
  `λ = 1/100` and the strain damping `-1`. They are recorded as chosen values: no value of a
  profile, so no best value and no margin uses them. The web takes the damping
  `λ̄ = c_ω(F̂_{1,1}(0)) + c̄_ω` of the paper, and takes `c̄_ω^N` equal to `c̄_ω` (a printed
  derivation of this module). The strain `|u_x(ε̄)(0)|` of the Poisson error has no value, so the
  far-field limits have none either.

## Main results

* `energyThreshold_le`, `growExponent_le`: the proved values `E_* ≤ 5 · 10⁻⁶` and
  `α_{g,n} ≤ 1/3 + 10⁻⁸` of `bb.Estar` and `bb.alpha` (for the definitions).
* The constants `bb.cl`, `bb.cw`, `bb.cwN`, `bb.ux`, `bb.cF`, `bb.damp`, `bb.s` (rates, strains
  and the damping), `bb.jetOmega`, `bb.jetTheta`, `bb.resOmega`, `bb.resEta`, `bb.resXi` (jets at
  the origin), `bb.strain0` to `bb.strain3`, `bb.Node`, `bb.mu511`, `bb.mu521` (budgets) and the
  eight limits `bb.rate.‹row›` of the stability rate, with their sources; and the printed
  derivations of `bb.cwN`, `bb.ux`, `bb.damp` and of the limits.
* The conditions `bb.finiteTime` (5.123), `bb.mode1` to `bb.mode3` (the sharper form of (5.83)
  in Lean), `bb.couplingEta` and `bb.couplingOmega` (5.73a), `bb.strainMode` (the strain mode in
  `N_{Ŵ₂,ode}`) and the eight conditions `bb.bootstrap.‹row›`.

## Relations

The rows are the fields of `ScalarInequalities` (`Interfaces/Certificates.lean`), the strain-mode
part of `StrainBounds.finiteRank_le` (`Interfaces/StrainBudget.lean`) and the limits (D.11) of the
far-field rows `FarFieldCertificates.decay` and `FarFieldCertificates.grow`
(`Interfaces/FarFieldCertificates.lean`); the citation of each relation names its field. The
chosen values are those of `scalarInequalities_scalarWitness`. Nothing in the library imports
this module; the record of the web (`#constants_json`) does.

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
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (2.9), (2.14), (5.73a), (5.83),
  (5.121), (5.123), Section 5.6.2 and Appendix D.1.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The numbers that Lean fixes -/

register_constant bb.Estar "the bootstrap threshold E_* of the energy E₄" upper
  := (energyThreshold : ℝ)
constant_source bb.Estar "Chen–Hou, Part I, (5.121)" printed := 5 / 1000000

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
constant_source bb.cwN "Chen–Hou, Part I, (5.93), (D.11) and (D.17); no value printed"
printed_derivation bb.cwN "this module, as the consistency check `scalarWitness`: c̄_ω^N taken \
    equal to c̄_ω" (w : bb.cw) := w

register_constant bb.ux "the strain ū_x(0) of the profile velocity at the origin" upper
constant_source bb.ux "Chen–Hou, Part I, (2.14)" printed := -2.532674
printed_derivation bb.ux "Chen–Hou, Part I, (2.9): c̄_ω = c̄_l/2 + ū_x(0) \
    (`FrozenProfile.vorticityRate`)" (w : bb.cw) (l : bb.cl) := w - l / 2

register_constant bb.cF "the strain c_ω(F̂_{1,1}(0)) of the strain mode at time 0" upper
constant_source bb.cF "Chen–Hou, Part I, Section 5.6.2 (about -2.5)" printed := -2.5

register_constant bb.damp "the strain damping λ̄_{c_ω} of the ODE for c_ω(ω)" upper
printed_derivation bb.damp "Chen–Hou, Part I, Section 5.6.2, before (5.78): \
    λ̄ = c_ω(F̂_{1,1}(0)) + c̄_ω" (f : bb.cF) (w : bb.cw) := f + w

register_constant bb.s "the strain |u_x(ε̄)(0)| of the velocity of the Poisson error" upper
constant_source bb.s "Chen–Hou, Part I, (5.112) and (D.11); no value printed"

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
constant_source bb.resOmega "Chen–Hou, Part I, (5.83); no value printed"
constant_source bb.resOmega "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 1000000000

register_constant bb.resEta "|∂_xy F̄₂(0)|, the jet of the residual of η = θ_x" upper
constant_source bb.resEta "Chen–Hou, Part I, (5.83); no value printed"
constant_source bb.resEta "the consistency check `scalarWitness`: chosen, not computed"
  chosen := 1 / 1000000000

register_constant bb.resXi "|∂_xx F̄₃(0)|, the jet of the residual of ξ = θ_y" upper
constant_source bb.resXi "Chen–Hou, Part I, Appendix C.2.1; equal to |∂_xy F̄₂(0)| for a \
  profile with `FrozenProfile.Spec` (`FrozenProfile.Spec.xxDerivAtOrigin_residual_xi`)"
constant_source bb.resXi "the consistency check `scalarWitness`: chosen, not computed"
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

register_constant bb.mu511 "the constant μ₅₁,₁ of the coupling (5.72)" upper
constant_source bb.mu511 "Chen–Hou, Part I, (5.72)-(5.73a); no value printed"
constant_source bb.mu511 "the consistency check `scalarWitnessBudget`: chosen" chosen := 47

register_constant bb.mu521 "the constant μ₅₂,₁ of the coupling (5.72)" upper
constant_source bb.mu521 "Chen–Hou, Part I, (5.72)-(5.73a); no value printed"
constant_source bb.mu521 "the consistency check `scalarWitnessBudget`: chosen" chosen := 30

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
  -n - (g / e + 15) / 61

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
printed_condition bb.finiteTime "Chen–Hou, Part I, (5.123) \
    (`ScalarInequalities.vorticityRate_add_lt`)" (w : bb.cw) (e : bb.Estar) :
  w + 100 * e < 0

register_condition bb.mode1 "the coefficient of the first nonlinear mode stays below 5 μ₆ E_*"
printed_condition bb.mode1 "the sharper form of Chen–Hou, Part I, (5.83), first line, in units \
    of E_*, with γ₀ at its cap 5 μ₆ (`ScalarInequalities.nonlinearMode_omega` and \
    `nonlinearMode_le`)" (r : bb.resOmega) (e : bb.Estar) :
  9 / 2 * 61 * e + r / e < 5 * 61

register_condition bb.mode2 "the coefficient of the second nonlinear mode stays below 10 μ₆ E_*"
printed_condition bb.mode2 "the sharper form of Chen–Hou, Part I, (5.83), second line, in units \
    of E_*, with γ₁ at its cap 10 μ₆ (`ScalarInequalities.nonlinearMode_theta` and \
    `nonlinearMode_le`)" (r : bb.resEta) (e : bb.Estar) :
  19 / 2 * 61 * e + r / e < 10 * 61

register_condition bb.mode3 "the coefficient of the third nonlinear mode stays below 10 μ₆ E_*"
printed_condition bb.mode3 "the third nonlinear mode of Chen–Hou, Part I, Appendix C.2.1, in \
    units of E_*, with γ₂ at its cap 10 μ₆ (`ScalarInequalities.nonlinearMode_xi` and \
    `nonlinearMode_le`)" (r : bb.resXi) (e : bb.Estar) :
  19 / 2 * 61 * e + r / e < 10 * 61

register_condition bb.couplingEta "the coupling of the ODE for c_ω(η₁ χ_ode) at the linear level"
printed_condition bb.couplingEta "Chen–Hou, Part I, (5.73a), first part \
    (`ScalarInequalities.coupling`)" (k : bb.mu521) (w : bb.cw) :
  k / 15 < 2 * Real.sqrt (w ^ 2)

register_condition bb.couplingOmega "the coupling of the ODE for c_ω(ω₁ χ_ode) at the linear level"
printed_condition bb.couplingOmega "Chen–Hou, Part I, (5.73a), second part \
    (`ScalarInequalities.coupling`)" (k : bb.mu511) (w : bb.cw) :
  (k + 15) / 61 < Real.sqrt (w ^ 2)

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

end Boussinesq.BoundaryBlowup
