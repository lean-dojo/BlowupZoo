/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.DeGiorgi.Counterexample
import Elliptic.GiustiMiranda
import Constants.Propagate

/-!
# The constants of De Giorgi's example in the web of constants

## Motivation

Which numbers does De Giorgi's counterexample rest on, and how much room do they leave? The map
`x |x|^(-γ)` is unbounded because `γ > 1` and has finite energy because `2γ < n`. This module
registers the exponent, the bound of the coefficients and these two conditions for the lowest
dimension, `n = 3`, in the web of constants of `Constants.Web`.

## The idea

In dimension three the exponent is `γ = (3 / 2)(1 - 1 / √17)`, about `1.136`. The enclosure
`1.1361 < γ < 1.1362` of `Elliptic.DeGiorgi.exponent_three_mem` gives the two starting values. The
lower bound closes the condition `γ > 1` with margin `0.1361`, and the upper bound closes `2γ < 3`
with margin `0.7276`. The coefficients are elliptic with constant `1` and bounded by
`1 + n² (n - 1) = 19`. The web holds numbers, so its instance is one dimension; the theorems that
the relations use are those of the family, for every dimension and every exponent.

## Main results

* The constants (example, `n = 3`): `elliptic.gamma` and `elliptic.gammalow` (bounds of the
  exponent), `elliptic.bound` (the bound `Λ` of the coefficients, with ellipticity constant `1`),
  and `elliptic.gmbound` (the bound of the coefficients of Giusti and Miranda, for every value of
  the map).
* The conditions (example, `n = 3`): `elliptic.unbounded` (the map is unbounded at the origin,
  closed by `γ > 1`) and `elliptic.energy` (the gradient is square integrable on the unit ball,
  closed by `2γ < 3`).
* `propagate_constants` at the end of the module proves the two conditions in
  `Elliptic.DeGiorgi.Example.certified`.

## Relations

`Example.gamma_le` and `Example.le_gamma` are the two ends of
`Elliptic.DeGiorgi.exponent_three_mem`. `Example.unbounded` is `Elliptic.unboundedNear_radial` and
`Example.energy` is `Elliptic.memLp_radialGrad`, each at `n = 3`; `Example.bound_le` is
`Elliptic.DeGiorgi.legendre` at `n = 3`, and `Example.gmbound_le` is
`Elliptic.GiustiMiranda.legendre_comp` at `n = 3`. No module imports this one; the record of the web
(`scripts/ConstantsWeb.lean`) reads its registrations.

## What stays open

The exponent of each dimension is an exact number, so no better value can appear; the enclosure
is there to close the two conditions. The bound `19` is the least one
(`Elliptic.DeGiorgi.le_of_legendre`), so it cannot improve either. The dependence of the exponent
on the dimension is a formula in a natural number, which the web does not read;
`Elliptic.DeGiorgi.one_lt_exponent` and `Elliptic.DeGiorgi.two_mul_exponent_lt` prove the two
conditions for every dimension `n ≥ 3`.
The exponent of the family, as a function of the two numbers of the coefficients, is not
registered: `Elliptic.isWeakSolution_radial` takes it as a root of the characteristic equation.
The ellipticity constant `1` is a lower bound that the sentence of `elliptic.bound` holds fixed
(`Legendre … 1 Λ`), so only `Λ` varies there; the two numbers `n - 2` and `n` of the matrix `b`
are data of the example, in the statement of every theorem. None of the three has a constant of
its own. The sources do not print the two constants of the coefficients; they are computed here.
Of the example of Giusti and Miranda the bound of the coefficients is registered, `28` in
dimension three; it is not shown to be the least one. Its exponent `γ = 1` is exact, and the
discontinuity at `γ = 1` is not a condition with a margin, so neither is registered.
-/

open MeasureTheory Set Metric

namespace Elliptic.DeGiorgi.Example

register_constant elliptic.gamma "the exponent γ of De Giorgi's map x|x|^(-γ) in dimension 3, \
  from above" upper := exponent 3
register_constant elliptic.gammalow "the exponent γ of De Giorgi's map x|x|^(-γ) in dimension 3, \
  from below" lower := exponent 3
register_constant elliptic.bound "the bound Λ of De Giorgi's coefficients in dimension 3, in the \
  Frobenius norm, with ellipticity constant 1" upper
  mono (by
    intro v w hv hvw
    exact hv.mono le_rfl hvw)
  := fun v ↦ Legendre (coeff (n := 3) 1 3) 1 v
register_constant elliptic.gmbound "the bound Λ of the coefficients of Giusti and Miranda in \
  dimension 3, for every value of the map, in the Frobenius norm, with ellipticity constant 1" upper
  mono (by
    intro v w hv hvw u hu
    exact (hv u hu).mono le_rfl hvw)
  := fun v ↦ ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Measurable u →
    Legendre (fun x ↦ GiustiMiranda.coeff 3 (u x)) 1 v
register_condition elliptic.unbounded "the exponent is above 1, so De Giorgi's map is unbounded \
  on every ball around the origin, in dimension 3" :=
  UnboundedNear (radial (n := 3) (exponent 3)) 0
register_condition elliptic.energy "twice the exponent is below the dimension 3, so the gradient \
  of De Giorgi's map is square integrable on the unit ball" :=
  MemLp (radialGrad (n := 3) (exponent 3)) 2 (volume.restrict (ball 0 1))

constant_source elliptic.gamma "E. De Giorgi, Boll. Un. Mat. Ital. (4) 1 (1968), 135–137; the \
  formula γ = (n/2)(1 - 1/√((2n-2)²+1)) as G. Mingione prints it, Appl. Math. 51 (2006), (3.2), \
  p. 368, and P. Podio Guidugli, Quart. Appl. Math. 34 (1977), (3.7), p. 413, at n = 3"
constant_source elliptic.gammalow "E. De Giorgi, Boll. Un. Mat. Ital. (4) 1 (1968), 135–137; the \
  formula γ = (n/2)(1 - 1/√((2n-2)²+1)) as G. Mingione prints it, Appl. Math. 51 (2006), (3.2), \
  p. 368, and P. Podio Guidugli, Quart. Appl. Math. 34 (1977), (3.7), p. 413, at n = 3"

/-- In dimension three the exponent is at most `1.1362`: the upper end of the enclosure
`Elliptic.DeGiorgi.exponent_three_mem`. -/
@[bounds elliptic.gamma] theorem gamma_le : exponent 3 ≤ 1.1362 := exponent_three_mem.2.le

/-- In dimension three the exponent is at least `1.1361`: the lower end of the enclosure
`Elliptic.DeGiorgi.exponent_three_mem`. -/
@[bounds elliptic.gammalow] theorem le_gamma : 1.1361 ≤ exponent 3 := exponent_three_mem.1.le

/-- In dimension three De Giorgi's coefficients are elliptic with constant `1` and bounded by
`19 = 1 + 3² (3 - 1)`. This is `Elliptic.DeGiorgi.legendre` at `n = 3`. No smaller bound holds
(`Elliptic.DeGiorgi.le_of_legendre`), so the value cannot improve. -/
@[bounds elliptic.bound] theorem bound_le : Legendre (coeff (n := 3) 1 3) 1 19 := by
  have h := legendre (n := 3) (by norm_num)
  norm_num at h
  exact h

/-- In dimension three the coefficients of Giusti and Miranda are elliptic with constant `1` and
bounded by `28 = 1 + 3 + 8 + 16`, for every measurable map in their argument. This is
`Elliptic.GiustiMiranda.legendre_comp` at `n = 3`. -/
@[bounds elliptic.gmbound] theorem gmbound_le :
    ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Measurable u →
      Legendre (fun x ↦ GiustiMiranda.coeff 3 (u x)) 1 28 := by
  intro u hu
  have h := GiustiMiranda.legendre_comp (n := 3) (by norm_num) hu
  norm_num at h
  exact h

/-- **The singularity, with its margin.** If `g ≤ γ` and `1 < g`, De Giorgi's map is unbounded on
every ball around the origin in dimension three. The margin of the condition is `g - 1`. This is
`Elliptic.unboundedNear_radial`. -/
@[closes elliptic.unbounded] theorem unbounded (g : ℝ) (hg : g ≤ exponent 3) (h : 1 < g) :
    UnboundedNear (radial (n := 3) (exponent 3)) 0 :=
  unboundedNear_radial (by norm_num) (h.trans_le hg)

/-- **Finite energy, with its margin.** If `γ ≤ g` and `2 g < 3`, the gradient of De Giorgi's map
is square integrable on the unit ball in dimension three. The margin of the condition is
`3 - 2 g`. This is `Elliptic.memLp_radialGrad`. -/
@[closes elliptic.energy] theorem energy (g : ℝ) (hg : exponent 3 ≤ g) (h : 2 * g < 3) :
    MemLp (radialGrad (n := 3) (exponent 3)) 2 (volume.restrict (ball 0 1)) :=
  memLp_radialGrad (by norm_num) (by push_cast; linarith) isBounded_ball

propagate_constants

end Elliptic.DeGiorgi.Example
