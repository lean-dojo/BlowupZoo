/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.Persistence.UnboundedWave
public import PDE.Hyperbolic.NonlinearWave.SmallData.Classical.Lifespan
public import PDE.Analysis.Calculus.PowerPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Wave.Lifespan
import PDE.Analysis.Calculus.PositivePartPower
import PDE.Analysis.Calculus.PowerPotential.Classical
import PDE.Analysis.Integration.Radial.Profile
import PDE.Analysis.Normed.Group.CompactSupport
import PDE.Analysis.SpecialFunctions.Exponential.FlatDerivative
import PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.FinitePower.LocalExistence
import PDE.Hyperbolic.NonlinearWave.NegativeEnergy.CompactData.Lifespan
import PDE.Hyperbolic.NonlinearWave.SmallData.Classical.StraussLifespan
import PDE.Hyperbolic.NonlinearWave.SmallData.Strauss.Exponent
import PDE.Hyperbolic.NonlinearWave.SmallData.Strauss.PowerSource
import CAS.CEGA
import CAS.ExactTactic
import CAS.IntegrationTactic

/-!
# Blowup for nonlinear wave equations

In levels 0 to 2 the blowup comes from a first-order comparison, `η' ≥ η² - λ η` in level 2. A
wave equation is of second order in time, and two other arguments bound the lifespan of its
solutions. This file states each for its classical power nonlinearity, constructs the solutions
in `ℝ³` where the power is `C²`, shows for smooth data and the smooth powers `u³` and `u²` that
the solution is unbounded near the end of its lifespan, and discharges the hypotheses for
explicit data.

* **Large data, any dimension (Levine).** For `u_tt - Δu = |u|^(p-1) u` with `p > 1` the conserved
  energy `E = ∫ ½ (u_t² + |∇u|²) - |u|^(p+1) / (p + 1)` has no sign. `Wave.levine`: compactly
  supported data on `ℝ^n`, `n ≥ 1`, with `E < 0` have no arbitrarily long classical solutions.
  `Wave.lifespan_le_sqrt`: a solution before `T` has
  `T ≤ 4 ∫ g² / ((p - 1) (√((∫ g h)² - 2 E ∫ g²) + ∫ g h))`, with no condition on `∫ g h`: the
  bound of part (A) of Levine's Theorem I, with `β₀ = -2E` and `α = (p - 1) / 4`.
  `Wave.lifespan_le`: when moreover `∫ g h > 0`, the larger bound `T ≤ 2 ∫ g² / ((p - 1) ∫ g h)`,
  which does not see the energy, follows.
* **Small data, three dimensions (John).** For `u_tt - Δu = |u|^p` in `ℝ³` with
  `1 < p < 1 + √2`, `Wave.john`: compactly supported data `g ∈ C³`, `h ∈ C²` with `∫ g ≥ 0` and
  `∫ h > 0` have no arbitrarily long classical solutions, however small they are.
* **The solutions, three dimensions.** In `ℝ³` and for compactly supported data `g ∈ C³`,
  `h ∈ C²`, the hypotheses of either theorem give a maximal classical solution when the power is
  `C²`: for `p > 2` in Levine's equation (`Wave.levine_maximal`) and for `2 ≤ p < 1 + √2` in
  John's (`Wave.john_maximal`). It lives up to a finite time `T`, and no classical solution with
  the same data extends it.
* **Unbounded solutions, smooth data, three dimensions.** For smooth compactly supported data in
  `ℝ³` there is a solution that is smooth on `[0, T)`, `T < ∞`, and unbounded on every strip
  `[a, T) × ℝ³`, `a < T`: for `u_tt - Δu = u³` with `E < 0` (`Wave.levine_unbounded`), and for
  `u_tt - Δu = u²` with `∫ g ≥ 0` and `∫ h > 0` (`Wave.john_unbounded`). For a locally Lipschitz
  reaction, as these two polynomials are, every solution with the same data is a restriction of
  it (`IsUnboundedWave.eqOn`, `IsUnboundedWave.unique`), so none lives longer than `T`. For the
  cubic equation with `E < 0` and `∫ g h > 0`, `T ≤ ∫ g² / ∫ g h`
  (`Wave.levine_unbounded_lifespan_le`).

The solutions of the first three items are LeanPDE's `IsSolutionBefore f g h T u`: `u` is `C²` on
`{t < T}`, solves `u_tt - Δu + f(u) = 0` for `0 ≤ t < T`, and has `u = g`, `u_t = h` at time zero.
LeanPDE writes the reaction on the left, so the focusing powers are `f(z) = -|z|^(p-1) z` and
`f(z) = -|z|^p`. `existenceTimes f g h` is the set of the durations `T` of all such solutions.
`Wave.levine` and `Wave.john` say that it is bounded above, and `Wave.lifespan_le` gives a bound.
`IsMaximalSolutionBefore f g h T u` says that `u` is a solution before `T` and that no solution
before a later time agrees with `u` up to `T`.

The solutions of the last item are LeanPDE's `IsUnboundedWave f g h T u`: `u` is smooth
on `[0, T) × ℝ³`, up to the initial time, solves `u_tt - Δu + f(u) = 0` for `0 < t < T`, has
`u = g` at time zero and the velocity `h` there as a derivative from the right, no solution with
the same data that is `C²` for `0 < t < S` and `C¹` for `0 ≤ t < S` has `S > T`, and for every
`a < T` and every `B` there are `t ∈ [a, T)` and `x` with `|u (t, x)| > B`. For a continuous `f`,
as the powers are, `u` agrees for `t ≥ 0` with a maximal classical solution before `T`
(`IsUnboundedWave.exists_isMaximalSolutionBefore`), and the durations of the classical solutions
with the same data are exactly the times in `(0, T]` (`IsUnboundedWave.existenceTimes_eq`). So
`T` is the lifespan that `Wave.levine`, `Wave.john` and `Wave.lifespan_le` bound.

**Unbounded is a statement about a limit superior.** The supremum of `|u|` over
`[a, T) × ℝ³` is infinite for every `a < T`: there are times `tₖ → T` and points `xₖ` with
`|u (tₖ, xₖ)| → ∞`. This is not the statement that `sup_x |u (t, x)|` tends to infinity as
`t → T`; LeanPDE's module doc of `exists_maximal_smooth_wave` says that Evans states the blowup
(12) of §12.3.2, Theorem 2, as a limit of `‖u(·, t)‖_{L^∞(ℝ³)}`. No theorem here says that a norm
of the solution has a limit at the end of its lifespan. LeanPDE has such a limit for the
`W^{5,2} × W^{4,2}` norm of the trajectory behind `exists_maximal_smooth_wave`
(`PDE.Hyperbolic.NonlinearWave.Cauchy.higherSmooth_maximal_norm_eventually_gt`), but the
statement of `exists_maximal_smooth_wave` does not give that trajectory.

The set of durations may be empty, and `Wave.levine`, `Wave.john` and `Wave.lifespan_le` hold
then too: they bound the lifespan of the solutions that exist. `Wave.levine_maximal` and
`Wave.john_maximal` add a solution, in `ℝ³` and where the power is `C²`: LeanPDE's
`exists_classical_of_compact_data` solves the equation for a short time for every `C²` reaction.
The signed power `|z|^(p-1) z` is `C²` for `p > 2`. The absolute power `|z|^p` is `C²` for
`p ≥ 2`: at `p = 2` it is the polynomial `z²`. This file constructs no solution for `n ≠ 3`, for
`p ≤ 2` in Levine's equation, or for `p < 2` in John's.

The unbounded solutions need a smooth reaction and smooth data. `Wave.levine_unbounded` is for
`p = 3`. The other odd powers `u^(2k+1)`, also with a mass term `m u`, `m ≥ 0`, are
LeanPDE's `exists_isUnboundedWave_oddPower`, and every smooth potential with `V 0 = 0` and the
growth condition is LeanPDE's `exists_isUnboundedWave_of_negative_energy`; this file states the
cubic equation only. In the range of John's theorem `|u|^p` is smooth for `p = 2` only. For
data `g ∈ C³`, `h ∈ C²` that are not smooth, and for the other exponents with a `C²` power, this
file has the maximal solution and no statement on its size. LeanPDE has a statement
with a limit for other data, which this file does not use:
`WaveEquation.SmallData.Classical.NormBlowup.exists_small_data_maximal_classical_norm_blowup`
gives arbitrarily small smooth velocities for `u_tt - Δu = u²`, with zero displacement, whose
solution has an `H⁵ × H⁴` norm that diverges at the supremum of the durations.

The explicit data are multiples of two bumps on `ℝ³`, with support in the ball of radius
`R > 0`: `Wave.bump R x = (1 - |x|² / R²)₊⁴`, and `Wave.smoothBump R x`, which is
`exp (-1 / (1 - |x|² / R²))` for `|x| < R` and zero outside. The fourth power makes a multiple
of the first bump `C³`, which is what the theorems on maximal solutions ask of a displacement;
LeanPDE's `PDE.Analysis.polynomialBallBump` is the cube `(R² - |x|²)₊³`, of class `C²`. The first
bump is not smooth, so the theorems on unbounded solutions take the second. LeanPDE's
`Euler.Cylinder.radialBump` is another smooth bump of this form, with `Real.smoothTransition` in
place of the exponential; its gradient is bounded through `|smoothTransition'| ≤ 36`
(`PDE/Analysis/Calculus/SmoothTransitionGlobalBounds.lean`) and the radial chain rule.

* For the cubic equation `u_tt - Δu = u³` and the data `u = A bump R`, `u_t = B bump R`, the
  energy is `65536 π R / 2078505 · (B² R² + 114/7 A² - 425984/2171085 A⁴ R²)`
  (`Wave.energy_bump`). When it is negative, the durations of all solutions are bounded
  (`Wave.bump_levine`) and there is a maximal solution (`Wave.bump_levine_maximal`); for `B = 0`
  the condition is `(A R)² > 17678835/212992 ≈ 83.0`. When it is negative and `A B > 0`, a
  solution before `T` has `T ≤ A / B` (`Wave.bump_lifespan_le`). The data `u = u_t = 10 bump 1`
  qualify: they have a maximal solution, and its lifespan is at most `1`
  (`Wave.bump_levine_maximal_le_one`).
* For `u_tt - Δu = |u|^p`, `1 < p < 1 + √2`, and the data `u = δ bump R`, `u_t = ε bump R`,
  `Wave.bump_john` excludes arbitrarily long solutions for every `δ ≥ 0`, `ε > 0` and `R > 0`.
  For `2 ≤ p < 1 + √2` there is a maximal solution (`Wave.bump_john_maximal`). The exponent
  `p = 2` is the quadratic equation `u_tt - Δu = u²` (`Wave.bump_john_maximal_sq`).
* For the cubic equation, `R > 0` and the data `u = A smoothBump R`, `u_t = B smoothBump R`, the
  energy is negative when `625 B² R² + 3125 A² < A⁴ R²` (`Wave.energy_smoothBump_neg`). The
  condition is sufficient and not sharp: the energy is not evaluated, it is bounded by three
  bounds of the profile, and `Wave.energy_smoothBump_le` gives the bound for any three such
  bounds. Then the solution is unbounded near a finite time `T`
  (`Wave.smoothBump_levine_unbounded`), and `T ≤ A / B` when `A B > 0`
  (`Wave.smoothBump_lifespan_le`). The data `u = u_t = 100 smoothBump 1` qualify, with `T ≤ 1`
  (`Wave.smoothBump_levine_unbounded_le_one`).
* For the quadratic equation `u_tt - Δu = u²` and the data `u = δ smoothBump R`,
  `u_t = ε smoothBump R`, the solution is unbounded near a finite time for every `δ ≥ 0`,
  `ε > 0` and `R > 0` (`Wave.smoothBump_john_unbounded`).

This file is written as level 2.5 of the blowup ladder, between `Heat.Blowup` and
`Stretching.Blowup`. In level 2 the moment `η = ∫ w u` satisfies a first-order inequality. Here
`I = ½ ∫ u²` satisfies the second-order inequality `I I'' ≥ (1 + (p - 1) / 4) I'²` when the energy
is negative, so `I^(-(p-1)/4)` is positive and concave. Once it decreases, it lies below a line
that reaches zero at a finite time. A positive function cannot stay below that line beyond that
time, so the solution does not live longer. The inequality has the extra term `-(p + 1) E I`,
and with it the same holds for `I + γ (t + τ)²` for `0 ≤ γ ≤ -E`: this gives the smaller bound
of `Wave.lifespan_le_sqrt`. John's theorem has no threshold at all: the mass `∫ u` grows too fast
for a solution that stays in its light cone.

## How it works

LeanPDE proves both arguments. For a `C²` potential `V` with `V 0 = 0` and `z V'(z) ≤ Λ V(z)`,
`Λ > 2`, it has the two statements for compact data in the form used here
(`WaveEquation.NegativeEnergy.bddAbove_existenceTimes_of_compact_negative_energy`,
`WaveEquation.NegativeEnergy.lifespan_le_of_compact_negative_energy`). The bound with the energy
is `WaveEquation.NegativeEnergy.lifespan_le_sqrt_of_compact_negative_energy` of
`Wave/Lifespan.lean`, a candidate for PDEAtlas, which keeps the forcing `-Λ E` of LeanPDE's
concavity inequality, and `Wave.lifespan_le` follows from it. `Wave.potential_spec`
supplies the potential `V(z) = -|z|^(p+1) / (p + 1)` of the focusing power, for which
`z V'(z) = (p + 1) V(z)`, from LeanPDE's `Real.contDiff_two_signedPowerPotential` and
`Real.mul_signedPower_eq_abs_rpow`. John's theorem is LeanPDE's
`WaveEquation.SmallData.Classical.bddAbove_existenceTimes_three_of_lt_strauss`.

The maximal solutions come from LeanPDE's `exists_maximalSolution_of_compact_data` of
`PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.FinitePower`:
a `C²` reaction and compactly supported data `g ∈ C³`, `h ∈ C²` on `ℝ³` whose solutions have
bounded durations have a maximal solution. The power `|z|^(p-1) z` is `C²` for `p > 2`, by
LeanPDE's
`PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.FinitePower.contDiff_two_signedPower`,
and `|z|^p` is `C²` for `p ≥ 2`, by LeanPDE's `WaveEquation.SmallData.contDiff_two_abs_rpow`.

The unbounded solutions come from LeanPDE's module
`PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.Persistence.UnboundedWave`. LeanPDE's
`PDE.Hyperbolic.NonlinearWave.Cauchy.exists_maximal_smooth_wave` solves `u_tt - Δu + f(u) = 0`
for a smooth `f` with `f 0 = 0` and smooth compactly supported data on a maximal interval, and
when that interval is finite the solution is unbounded on every terminal strip.
`exists_global_or_isUnboundedWave` states the two cases, and LeanPDE's forward obstructions
exclude the global one:
`WaveEquation.NegativeEnergy.not_global_forward_semilinearWave_of_compact_negative_energy` for a
smooth potential, here LeanPDE's `PDE.Analysis.Scalar.oddPowerPotential 0 (-1) 1`, which is
`-z⁴ / 4`, and `WaveEquation.SmallData.not_global_forward_solution_three_of_lt_strauss` at
`p = 2`, with LeanPDE's `WaveEquation.SmallData.two_lt_one_add_sqrt_two`. For the bound on `T`,
the time `T` is itself the duration of a classical solution, by LeanPDE's
`exists_isSolutionBefore_of_contDiffOn_forward`, which rests on LeanPDE's extension across the
initial time, `PDE.Analysis.exists_contDiffOn_extension_halfOpenBand`, and
`Wave.lifespan_le` applies to it.

Both bumps are radial profiles `ψ (1 - |x|² / R²)` with `ψ = 0` on `(-∞, 0]`: `ψ(P) = P₊⁴`, and
`ψ = expNegInvGlue`, Mathlib's `exp (-1 / P)` for `P > 0`. LeanPDE's
`PDE.Analysis.Integration.Radial.Profile` has the general facts, in `ℝ^n`. The chain rule gives
`|∇ ψ (1 - |x|² / R²)|² = 4 |x|² / R⁴ · ψ'²`
(`PDE.Analysis.sum_sq_partialDeriv_profile`), with LeanPDE's derivative of a power of the
positive part (`PDE.Analysis.hasDerivAt_posPart_pow`) for the first bump. So every integrand is
a function of `|x| / R` and of `(1 - |x|² / R²)₊`. `PDE.Analysis.integral_profile`, in `ℝ³`
`Wave.integral_profile_three`, turns such an integral into `4 π R³ ∫₀¹ s² Φ(s, 1 - s²) ds`, by
the radial integral and the substitution `r = R s`, and `Wave.energy_profile` is the energy in
this form. For the first bump `cas` evaluates the three polynomial integrals: the mass
`∫ bump`, the square `∫ bump²`, and the energy. For the smooth bump, `ψ(P)² ≤ e⁻² ≤ 3/20` for
`P ≤ 1`, `ψ'(P) ≤ 4 e⁻² ≤ 11/20` for every `P` (LeanPDE's `expNegInvGlue.deriv_le`), so
`ψ'² ≤ 5/16`, and `ψ(P)⁴ ≥ e^(-16/3) ≥ 12/3125` for `P ≥ 3/4`, with the
numerical bounds by `cega`. With `P = 1 - s²`, the integrand is at most a polynomial in `s` for
`0 ≤ s ≤ ½` and for `½ ≤ s ≤ 1`, `cas` evaluates the two polynomial integrals, and the energy is
at most `4 π R³ (B² / 40 + A² / (8 R²) - A⁴ / 25000)`.

## Comparison with the sources

We did not open the texts of Evans, Levine and John. The source column states each clause as
LeanPDE's module docs cite it or as we know it from the literature, and the theorem and equation
numbers are those that LeanPDE's module docs cite. A relation holds for the clause as that
column states it; where it depends on the wording of the text, the note says so and the row has
the less favourable grade. The grades follow `literature/clauses/README.md`.

Levine's theorem, in the form of Evans, §12.5.1, Theorem 1, with `V` for the potential.

| Source | `Wave.levine` | Relation |
| --- | --- | --- |
| `u_tt - Δu + V'(u) = 0` in `ℝ^n` | `f z = -(\|z\| ^ (p - 1) * z)` | Less in Lean (1) |
| (2): `z V'(z) ≤ Λ V(z)`, `Λ > 2` | `hp : 1 < p` | Same, different form (2) |
| `g`, `h` have compact support | `hg`, `hh` | Same |
| `g`, `h` are smooth | `IsSolutionBefore.regular`: `u` is `C²` | Same, different form (3) |
| negative energy | `hE : energy p g h < 0` | Same |
| no smooth global solution | `BddAbove (existenceTimes f g h)` | Same, different form (4) |
| Levine, (II-4): a lower bound for `∫ u²` | `lifespan_le_sqrt`, `lifespan_le` | Less in Lean (5) |

1. One family, the power. The general potential is
   `WaveEquation.NegativeEnergy.bddAbove_existenceTimes_of_compact_negative_energy`.
2. `Wave.potential_spec`: for the power the condition holds with equality and `Λ = p + 1`.
3. `Wave.levine` asks nothing of the regularity of the data. It is about the solutions of
   LeanPDE's class, which are `C²`, and the data of such a solution are `C²` and `C¹`; they need
   not be smooth. A smooth solution from smooth data is in the class after the extension of
   note 4, so the clause of the source is covered.
4. A bound on the durations is equivalent to the absence of a global solution of LeanPDE's
   class, by `WaveEquation.SmallData.Classical.exists_globalSolution_of_unbounded` and
   `WaveEquation.SmallData.Classical.IsGlobalSolution.before`. That class asks for a `C²`
   function on the whole space-time that solves the equation for `t ≥ 0`. A solution on `t ≥ 0`
   only that is `C²` up to `t = 0`, as a smooth one is, extends to such a function by LeanPDE's
   `PDE.Analysis.exists_contDiff_extension_halfSpace`, and the equation at `t = 0` follows by
   continuity. So there is none. On a finite interval this passage is
   LeanPDE's `exists_isSolutionBefore_of_contDiffOn_forward`. LeanPDE also states this
   forward form itself:
   `WaveEquation.NegativeEnergy.not_global_forward_semilinearWave_of_compact_negative_energy`
   and `WaveEquation.SmallData.not_global_forward_solution_three_of_lt_strauss`. Nothing is
   claimed in the other direction.
5. LeanPDE's `NegativeEnergy.Lifespan` describes (II-4) as a lower bound for `F(t) = ∫ u²` that
   becomes infinite at the time `F(0) / (α F'(0))`, with `α = (Λ - 2) / 4`. Here `F(0) = ∫ g²`
   and `F'(0) = 2 ∫ g h`, and `lifespan_le` says that no solution lives beyond that time. It is
   proved for `∫ g h > 0`, and we did not check whether (II-4) has this condition.
   `lifespan_le_sqrt` has no condition on `∫ g h` and the smaller bound
   `4 ∫ g² / ((p - 1) (√((∫ g h)² - 2 E ∫ g²) + ∫ g h))`, the bound `T < T_β₀` of part (A) of
   Levine's Theorem I (p. 5), with `β₀ = -2E`. Neither gives the lower bound nor the divergence of
   `∫ u²`.

John's theorem, in the form of Evans, §12.5.2, Theorem 2.

| Source | `Wave.john` | Relation |
| --- | --- | --- |
| (8): `u_tt - Δu = \|u\|^p` in `ℝ³` | `f z = -\|z\| ^ p`, `g h : ℝ^3 → ℝ` | Same |
| `1 < p < 1 + √2` | `hp`, `hp'` | Same |
| `g`, `h` have compact support | `hgc`, `hhc` | Same |
| `g`, `h` are smooth | `hg : ContDiff ℝ 3 g`, `hh : ContDiff ℝ 2 h` | Same, different form (6) |
| (9): `∫ g > 0`, `∫ h > 0` | `hG : 0 ≤ ∫ g`, `hH : 0 < ∫ h` | Same, different form (7) |
| no smooth global solution | `BddAbove (existenceTimes f g h)` | Same, different form (4) |
| John: every nonzero datum | `hG`, `hH`, `hg`, `hh` | Less in Lean (8) |

6. Smooth data are `C³` and `C²`. Lean assumes less if smooth means `C^∞` in the source, which
   we did not check.
7. Positive means satisfy `hG` and `hH`, and Lean allows `∫ g = 0`. We did not check the text
   of (9).
8. John's own theorem, as we know it, excludes a global solution from every nonzero compactly
   supported datum. Here the two mean conditions, and the regularity of the data beyond that of
   a `C²` solution, are extra hypotheses. The mean conditions are those of the averaging proof
   of Evans that LeanPDE formalizes, and the regularity is what LeanPDE's proof uses.

`Wave.levine_maximal` and `Wave.john_maximal` are not clauses of the two theorems compared
above. They add the solution whose lifespan those theorems bound, in `ℝ³`, for data `g ∈ C³`,
`h ∈ C²`, and for `p > 2` in the first and `2 ≤ p < 1 + √2` in the second.

Theorem 2 of Evans, §12.3.2, parts (i) and (ii), under the standing hypotheses of §12.3.2, as
LeanPDE's module docs of `exists_maximal_smooth_wave`,
`exists_unique_smooth_local_of_smoothCompact` and
`PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.Persistence.MaximalAmplitude` cite
them, together with the two nonexistence theorems above. The Lean column names the hypotheses
of `Wave.levine_unbounded` and `Wave.john_unbounded` and the fields of `IsUnboundedWave`.

| Source | Lean | Relation |
| --- | --- | --- |
| `f` is smooth with `f(0) = 0`, in `ℝ³` | `f z = -z ^ 3`, `f z = -z ^ 2` | Less in Lean (9) |
| `g, h ∈ C_c^∞(ℝ³)` | `hg`, `hh`, `hgc`, `hhc` | Same |
| (i): a smooth local solution | `smooth` to `equation` | Same, different form (10) |
| (i): it is unique | `maximal`, `IsUnboundedWave.eqOn` | Same, different form (11) |
| (ii), (12): the blowup, a limit of `‖u(·, t)‖_{L^∞(ℝ³)}` | `unbounded` | Less in Lean (12) |
| §12.5.1, Theorem 1; §12.5.2, Theorem 2: no global solution | `T : ℝ` | Same, different form (13) |

9. Two equations. In LeanPDE, `exists_global_or_isUnboundedWave` is for every smooth
   `f` with `f 0 = 0`, `exists_isUnboundedWave_of_negative_energy` for every smooth potential
   with `V 0 = 0` and the condition (2), and `exists_isUnboundedWave_oddPower` for the odd powers
   with a mass term.
10. The solution is smooth on `[0, T)` for the maximal time `T`, not only on a local interval.
    The velocity at time zero is a derivative from the right, and the equation is stated for
    `0 < t < T`.
11. `IsUnboundedWave.eqOn`, for a locally Lipschitz `f`, as `-z³` and `-z²` are: every solution
    with the same data that is `C²` for `0 < t < S` and `C¹` for `0 ≤ t < S` has `S ≤ T` and
    agrees with `u` for `0 ≤ t < S`, by LeanPDE's
    `PDE.Hyperbolic.NonlinearWave.Cauchy.eq_on_finite_forward_strip`. LeanPDE's module doc says
    that its uniqueness holds in this larger class of classical competitors.
12. A limit superior in place of a limit: `sup |u|` over `[a, T) × ℝ³` is infinite for every
    `a < T`. LeanPDE's module doc says that this is what step 4 of the proof of the source
    gives.
13. The lifespan is a real number, so it is finite. With `hE`, or with `hG` and `hH`, the first
    case of `exists_global_or_isUnboundedWave` is excluded by the forward form of the
    nonexistence theorem (note 4). The two cases exclude each other
    (`IsUnboundedWave.not_global`).

## Main results

* `Wave.levine`, `Wave.lifespan_le_sqrt`, `Wave.lifespan_le`: Levine's theorem and two bounds on
  the lifespan, the first with the energy, for `u_tt - Δu = |u|^(p-1) u` in `ℝ^n`, `n ≥ 1`,
  `p > 1`.
* `Wave.john`: John's theorem under the mean conditions of Evans, for `u_tt - Δu = |u|^p` in
  `ℝ³`, `1 < p < 1 + √2`.
* `Wave.levine_maximal`, `Wave.john_maximal`: a maximal classical solution under the hypotheses
  of either theorem, in `ℝ³`, for data `g ∈ C³`, `h ∈ C²`, and for `p > 2` in the first and
  `2 ≤ p < 1 + √2` in the second.
* `Wave.levine_unbounded`, `Wave.john_unbounded`: for smooth compactly supported data in `ℝ³`, a
  smooth solution of `u_tt - Δu = u³` with negative energy, and of `u_tt - Δu = u²` with
  `∫ g ≥ 0`, `∫ h > 0`, that is unbounded near a finite time; `Wave.lifespan_le_of_unbounded`,
  `Wave.levine_unbounded_lifespan_le`: the bound on that time, for `u_tt - Δu = |u|^(p-1) u` and
  for the cubic equation.
* `Wave.energy_bump`, `Wave.bump_levine`, `Wave.bump_levine_maximal`, `Wave.bump_lifespan_le`:
  the cubic equation from the data `A bump R`, `B bump R`, `R > 0`;
  `Wave.bump_levine_maximal_le_one`: the data `10 bump 1`, `10 bump 1`.
* `Wave.bump_john`: the data `δ bump R`, `ε bump R` for every `δ ≥ 0`, `ε > 0`, `R > 0` and
  `1 < p < 1 + √2`; `Wave.bump_john_maximal`: their maximal solution, for `2 ≤ p < 1 + √2`;
  `Wave.bump_john_maximal_sq`: the quadratic equation `u_tt - Δu = u²`.
* `Wave.lifespan_le_of_mul_sqrt`, `Wave.bump_lifespan_le_sqrt`: the bound with the energy for the
  data `A φ`, `B φ` and for the bump; `Wave.integral_smoothBump_sq_le` bounds `∫ smoothBump R ²`
  through `ψ(1)`, and `Wave.glue_sq_le`, `Wave.glue_deriv_sq_le`, `Wave.le_glue_pow_four` turn
  bounds of the profile `ψ` into the bounds that `Wave.energy_smoothBump_le` takes.
* `Wave.energy_smoothBump_le`, `Wave.energy_smoothBump_neg`, `Wave.smoothBump_levine_unbounded`,
  `Wave.smoothBump_lifespan_le`: the cubic equation from the smooth data `A smoothBump R`,
  `B smoothBump R`, `R > 0`; `Wave.smoothBump_levine_unbounded_le_one`: the data
  `100 smoothBump 1`, `100 smoothBump 1`.
* `Wave.smoothBump_john_unbounded`: the quadratic equation from the smooth data
  `δ smoothBump R`, `ε smoothBump R`, for every `δ ≥ 0`, `ε > 0`, `R > 0`.

## References

* H. A. Levine, *Instability and nonexistence of global solutions to nonlinear wave equations
  of the form `Pu_tt = -Au + F(u)`*, Trans. Amer. Math. Soc. 192 (1974), 1-21, Theorem I(A) and
  equations (II-2)-(II-4). <https://doi.org/10.1090/S0002-9947-1974-0344697-2>
* F. John, *Blow-up of solutions of nonlinear wave equations in three space dimensions*,
  Manuscripta Math. 28 (1979), 235-268.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §12.3.2, Theorem 2 and (12); §12.5.1, Theorem 1; §12.5.2,
  Theorem 2. <https://doi.org/10.1090/gsm/019>
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open WaveEquation.SmallData.Classical (IsSolutionBefore IsMaximalSolutionBefore existenceTimes)
open WaveEquation.SmallData (contDiff_two_abs_rpow two_lt_one_add_sqrt_two)
open PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.FinitePower
  (exists_maximalSolution_of_compact_data contDiff_two_signedPower)
open PDE.Hyperbolic.NonlinearWave.Cauchy
  (IsUnboundedWave exists_global_or_isUnboundedWave exists_isUnboundedWave_oddPower)
open PDE.Analysis (hasCompactSupport_profile contDiff_profile sum_sq_partialDeriv_profile)
open PDE.Analysis.Scalar (oddPowerPotential oddPowerPolynomial)

namespace Wave

variable {n : ℕ} {p R A B δ ε : ℝ}

/-! ## The two theorems -/

/-- The energy `∫ ½ (h² + |∇g|²) - |g|^(p+1) / (p + 1)` of the Cauchy data `g`, `h` for
`u_tt - Δu = |u|^(p-1) u`. -/
def energy (p : ℝ) (g h : ℝ^n → ℝ) : ℝ :=
  ∫ x, 1 / 2 * ((h x) ^ 2 + ∑ i, ((∂[i] g) x) ^ 2) - |g x| ^ (p + 1) / (p + 1)

/-- The potential `V(z) = -|z|^(p+1) / (p + 1)` of the focusing power, for `p > 1`: it is `C²`,
vanishes at zero, has the derivative `-|z|^(p-1) z`, and satisfies `z V'(z) = (p + 1) V(z)`. -/
theorem potential_spec (hp : 1 < p) :
    ContDiff ℝ 2 (fun z ↦ -signedPowerPotential p z) ∧ -signedPowerPotential p 0 = 0 ∧
      deriv (fun z ↦ -signedPowerPotential p z) = (fun z ↦ -(|z| ^ (p - 1) * z)) ∧
      ∀ z, z * deriv (fun z ↦ -signedPowerPotential p z) z =
        (p + 1) * -signedPowerPotential p z := by
  have hd (z : ℝ) : deriv (fun z ↦ -signedPowerPotential p z) z = -signedPower p z :=
    (hasDerivAt_signedPowerPotential hp.le z).neg.deriv
  have hp1 : p + 1 ≠ 0 := by linarith
  refine ⟨(contDiff_two_signedPowerPotential hp.le).neg,
    by rw [signedPowerPotential_zero hp.le, neg_zero], funext hd, fun z ↦ ?_⟩
  rw [hd, mul_neg, mul_signedPower_eq_abs_rpow hp.le, signedPowerPotential]
  cas

/-- **Levine's theorem.** For `p > 1` and `n ≥ 1`, the durations of all classical solutions of
`u_tt - Δu = |u|^(p-1) u` from compactly supported Cauchy data `g`, `h` on `ℝ^n` with negative
energy `∫ ½ (h² + |∇g|²) - |g|^(p+1) / (p + 1)` have a common bound. -/
theorem levine [Fact (0 < n)] (hp : 1 < p) {g h : ℝ^n → ℝ} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hE : energy p g h < 0) :
    BddAbove (existenceTimes (fun z ↦ -(|z| ^ (p - 1) * z)) g h) := by
  obtain ⟨hV, hV0, hV', hgrowth⟩ := potential_spec hp
  have hb := WaveEquation.NegativeEnergy.bddAbove_existenceTimes_of_compact_negative_energy hV hV0
    (by linarith : (2 : ℝ) < p + 1) (fun z ↦ (hgrowth z).le) hg hh
    (by simpa only [energy, sub_eq_add_neg, signedPowerPotential] using hE)
  rwa [hV'] at hb

/-- **Lifespan, with the energy.** For `p > 1` and `n ≥ 1`, a classical solution before `T` of
`u_tt - Δu = |u|^(p-1) u` from compactly supported data `g`, `h` on `ℝ^n` whose energy is at most
`e < 0` has `T ≤ 4 ∫ g² / ((p - 1) (√((∫ g h)² - 2 e ∫ g²) + ∫ g h))`, whatever the sign of
`∫ g h`. At `e = E`, the energy, this is `α⁻¹ ∫ g² / (√(-2 E ∫ g² + (∫ g h)²) + ∫ g h)` with
`α = (p - 1) / 4`, the bound `T < T_β₀` of part (A) of Levine's Theorem I (p. 5), with
`β₀ = -2E`; `lifespan_le`, for `∫ g h > 0`, follows from it. A larger `e` gives a larger bound, so
an upper bound of the energy is enough, as for data whose energy is bounded and not evaluated.
Proof: `WaveEquation.NegativeEnergy.lifespan_le_sqrt_of_compact_negative_energy` for the
potential of `potential_spec`, with `Λ = p + 1`. -/
theorem lifespan_le_sqrt [Fact (0 < n)] (hp : 1 < p) {g h : ℝ^n → ℝ} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) {e : ℝ} (hE : energy p g h ≤ e) (he : e < 0) {T : ℝ}
    {u : ℝ^(n + 1) → ℝ} (hu : IsSolutionBefore (fun z ↦ -(|z| ^ (p - 1) * z)) g h T u) :
    T ≤ 4 * (∫ x, g x ^ 2) /
      ((p - 1) * (√((∫ x, g x * h x) ^ 2 - 2 * e * ∫ x, g x ^ 2) + ∫ x, g x * h x)) := by
  obtain ⟨hV, hV0, hV', hgrowth⟩ := potential_spec hp
  rw [← hV'] at hu
  have hT := WaveEquation.NegativeEnergy.lifespan_le_sqrt_of_compact_negative_energy hV hV0
    (by linarith : (2 : ℝ) < p + 1) (fun z ↦ (hgrowth z).le) hg hh
    (by simpa only [energy, sub_eq_add_neg, signedPowerPotential] using hE) he hu
  rwa [show p + 1 - 2 = p - 1 by cas] at hT

/-- **Lifespan.** For `p > 1` and `n ≥ 1`, a classical solution before `T` of
`u_tt - Δu = |u|^(p-1) u` from compactly supported data `g`, `h` on `ℝ^n` with negative energy
and `∫ g h > 0` has `T ≤ 2 ∫ g² / ((p - 1) ∫ g h)`. This bound does not depend on the energy;
`lifespan_le_sqrt` gives a smaller one that does. Proof: `lifespan_le_sqrt` at the energy, and
`√((∫ g h)² - 2 E ∫ g²) ≥ ∫ g h`. -/
theorem lifespan_le [Fact (0 < n)] (hp : 1 < p) {g h : ℝ^n → ℝ} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hE : energy p g h < 0) (hP : 0 < ∫ x, g x * h x) {T : ℝ}
    {u : ℝ^(n + 1) → ℝ} (hu : IsSolutionBefore (fun z ↦ -(|z| ^ (p - 1) * z)) g h T u) :
    T ≤ 2 * (∫ x, g x ^ 2) / ((p - 1) * ∫ x, g x * h x) := by
  refine (lifespan_le_sqrt hp hg hh le_rfl hE hu).trans ?_
  have hc : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have hs : ∫ x, g x * h x ≤ √((∫ x, g x * h x) ^ 2 - 2 * energy p g h * ∫ x, g x ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [show 2 * (∫ x, g x ^ 2) / ((p - 1) * ∫ x, g x * h x) =
      4 * (∫ x, g x ^ 2) / ((p - 1) * ((∫ x, g x * h x) + ∫ x, g x * h x)) by
    cas using [hP.ne', (sub_pos.mpr hp).ne']]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- **Proportional data.** For `p > 1` and `n ≥ 1`, let `A φ`, `B φ` be compactly supported
data on `ℝ^n` with `A B > 0`, `∫ φ² > 0` and negative energy. Every classical solution of
`u_tt - Δu = |u|^(p-1) u` from them has a duration `S ≤ 2 A / ((p - 1) B)`: this is the bound
`2 ∫ g² / ((p - 1) ∫ g h)` of `lifespan_le`. -/
theorem lifespan_le_of_mul [Fact (0 < n)] (hp : 1 < p) {φ : ℝ^n → ℝ}
    (hA : HasCompactSupport fun x ↦ A * φ x) (hB : HasCompactSupport fun x ↦ B * φ x)
    (hφ : 0 < ∫ x, φ x ^ 2) (hAB : 0 < A * B)
    (hE : energy p (fun x ↦ A * φ x) (fun x ↦ B * φ x) < 0) :
    ∀ S ∈ existenceTimes (fun z ↦ -(|z| ^ (p - 1) * z)) (fun x ↦ A * φ x) (fun x ↦ B * φ x),
      S ≤ 2 * A / ((p - 1) * B) := by
  obtain ⟨c, hc, hmul⟩ : ∃ c, 0 < c ∧ ∀ a b : ℝ, ∫ x, a * φ x * (b * φ x) = a * b * c :=
    ⟨_, hφ, fun a b ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by cas)⟩
  rintro S ⟨u, hu⟩
  have hS := lifespan_le hp hA hB hE (by rw [hmul]; exact mul_pos hAB hc) hu
  simp only [sq, hmul] at hS
  exact hS.trans_eq (by
    cas using [left_ne_zero_of_mul hAB.ne', right_ne_zero_of_mul hAB.ne', hc.ne',
      (sub_pos.mpr hp).ne'])

/-- **Levine's theorem with its solution.** In `ℝ³` and for `p > 2`, compactly supported Cauchy
data `g ∈ C³`, `h ∈ C²` with negative energy `∫ ½ (h² + |∇g|²) - |g|^(p+1) / (p + 1)` have a
maximal classical solution of `u_tt - Δu = |u|^(p-1) u`: it lives up to a finite time `T`, and no
classical solution with the same data extends it. -/
theorem levine_maximal (hp : 2 < p) {g h : ℝ^3 → ℝ} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h)
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) (hE : energy p g h < 0) :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -(|z| ^ (p - 1) * z)) g h T u :=
  ⟨_, exists_maximalSolution_of_compact_data (contDiff_two_signedPower hp).neg hg hh hgc hhc
    (levine (by linarith) hgc hhc hE)⟩

/-- **John's theorem, under the mean conditions of Evans.** In `ℝ³` and for `1 < p < 1 + √2`,
the durations of all classical solutions of `u_tt - Δu = |u|^p` from compactly supported Cauchy
data `g ∈ C³`, `h ∈ C²` with `∫ g ≥ 0` and `∫ h > 0` have a common bound. -/
theorem john (hp : 1 < p) (hp' : p < 1 + √2) {g h : ℝ^3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hh : ContDiff ℝ 2 h) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h)
    (hG : 0 ≤ ∫ x, g x) (hH : 0 < ∫ x, h x) :
    BddAbove (existenceTimes (fun z ↦ -|z| ^ p) g h) := by
  obtain ⟨R, hR, hg0, hh0⟩ := hgc.exists_common_radius hhc
  exact WaveEquation.SmallData.Classical.bddAbove_existenceTimes_three_of_lt_strauss hg hh hg0 hh0
    hR hp hp' hG hH

/-- **John's theorem with its solution.** In `ℝ³` and for `2 ≤ p < 1 + √2`, compactly supported
Cauchy data `g ∈ C³`, `h ∈ C²` with `∫ g ≥ 0` and `∫ h > 0` have a maximal classical solution of
`u_tt - Δu = |u|^p`: it lives up to a finite time `T`, and no classical solution with the same
data extends it. -/
theorem john_maximal (hp : 2 ≤ p) (hp' : p < 1 + √2) {g h : ℝ^3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hh : ContDiff ℝ 2 h) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h)
    (hG : 0 ≤ ∫ x, g x) (hH : 0 < ∫ x, h x) :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -|z| ^ p) g h T u :=
  ⟨_, exists_maximalSolution_of_compact_data (contDiff_two_abs_rpow hp).neg hg hh hgc hhc
    (john (one_lt_two.trans_le hp) hp' hg hh hgc hhc hG hH)⟩

/-! ## The exponent `p = 3` -/

/-- For `p = 3` the focusing reaction `-|z|^(p-1) z` is `-z³`. -/
theorem focusing_three : (fun z : ℝ ↦ -(|z| ^ ((3 : ℝ) - 1) * z)) = fun z ↦ -z ^ 3 := by
  funext z
  cas

/-- For `p = 3` the potential term `|z|^(p+1) / (p + 1)` of the energy is `z⁴ / 4`. -/
theorem abs_rpow_three_add_one (z : ℝ) : |z| ^ ((3 : ℝ) + 1) / (3 + 1) = z ^ 4 / 4 := by
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, rpow_natCast, Even.pow_abs (by decide),
    Nat.cast_ofNat]

/-! ## Unbounded solutions from smooth data -/

/-- **Levine's theorem with an unbounded solution.** In `ℝ³`, smooth compactly supported Cauchy
data `g`, `h` with negative energy `∫ ½ (h² + |∇g|²) - g⁴ / 4` have a smooth solution of
`u_tt - Δu = u³` on `[0, T)`, `T < ∞`, that is unbounded on every strip `[a, T) × ℝ³`, `a < T`,
and that no classical solution with the same data outlives. This is the case `m = 0`, `c = -1`,
`k = 1` of `exists_isUnboundedWave_oddPower`. -/
theorem levine_unbounded {g h : ℝ^3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h)
    (hE : energy 3 g h < 0) : ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 3) g h T u := by
  have hf : oddPowerPolynomial 0 (-1) 1 = fun z ↦ -z ^ 3 := funext fun z ↦ by
    unfold oddPowerPolynomial
    cas
  have hV (z : ℝ) : oddPowerPotential 0 (-1) 1 z = -(z ^ 4 / 4) := by
    unfold oddPowerPotential
    push_cast
    cas
  rw [← hf]
  exact exists_isUnboundedWave_oddPower le_rfl one_pos hg hh hgc hhc
    (by simpa only [energy, abs_rpow_three_add_one, sub_eq_add_neg, hV] using hE)

/-- **Lifespan of an unbounded solution.** For `p > 1` and `n ≥ 1`, a solution of
`u_tt - Δu = |u|^(p-1) u` that is unbounded near the time `T`, from compactly supported data `g`,
`h` on `ℝ^n` with negative energy and `∫ g h > 0`, has `T ≤ 2 ∫ g² / ((p - 1) ∫ g h)`. The
unbounded solutions that this file constructs for this equation are those of `levine_unbounded`,
with `p = 3` and `n = 3`: see `levine_unbounded_lifespan_le`. -/
theorem lifespan_le_of_unbounded [Fact (0 < n)] (hp : 1 < p) {g h : ℝ^n → ℝ}
    (hg : HasCompactSupport g) (hh : HasCompactSupport h) (hE : energy p g h < 0)
    (hP : 0 < ∫ x, g x * h x) {T : ℝ} {u : ℝ^(n + 1) → ℝ}
    (hu : IsUnboundedWave (fun z ↦ -(|z| ^ (p - 1) * z)) g h T u) :
    T ≤ 2 * (∫ x, g x ^ 2) / ((p - 1) * ∫ x, g x * h x) := by
  refine hu.time_le
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by cas using [hp])).mul continuous_id).neg ?_
  rintro S ⟨U, hU⟩
  exact lifespan_le hp hg hh hE hP hU

/-- **Lifespan of the unbounded solution of the cubic equation.** In `ℝ³`, a solution of
`u_tt - Δu = u³` that is unbounded near the time `T`, from compactly supported data `g`, `h` with
negative energy and `∫ g h > 0`, as `levine_unbounded` gives for smooth data, has
`T ≤ ∫ g² / ∫ g h`. -/
theorem levine_unbounded_lifespan_le {g h : ℝ^3 → ℝ} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hE : energy 3 g h < 0) (hP : 0 < ∫ x, g x * h x) {T : ℝ}
    {u : ℝ^4 → ℝ} (hu : IsUnboundedWave (fun z ↦ -z ^ 3) g h T u) :
    T ≤ (∫ x, g x ^ 2) / ∫ x, g x * h x := by
  rw [← focusing_three] at hu
  exact (lifespan_le_of_unbounded (by norm_num) hg hh hE hP hu).trans_eq (by cas)

/-- **John's theorem with an unbounded solution.** In `ℝ³`, smooth compactly supported Cauchy
data `g`, `h` with `∫ g ≥ 0` and `∫ h > 0` have a smooth solution of `u_tt - Δu = u²` on
`[0, T)`, `T < ∞`, that is unbounded on every strip `[a, T) × ℝ³`, `a < T`, and that no classical
solution with the same data outlives. -/
theorem john_unbounded {g h : ℝ^3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) (hG : 0 ≤ ∫ x, g x)
    (hH : 0 < ∫ x, h x) : ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 2) g h T u := by
  obtain ⟨R, hR, hgR, hhR⟩ := hgc.exists_common_radius hhc
  refine (exists_global_or_isUnboundedWave (f := fun z ↦ -z ^ 2) (by fun_prop) (by simp) hg hh
    hgc hhc).resolve_left ?_
  rintro ⟨u, hu, hpos, hvel, hwave⟩
  exact WaveEquation.SmallData.not_global_forward_solution_three_of_lt_strauss (p := 2)
    (hg.of_le (by simp)) (hh.of_le (by simp)) hgR hhR hR one_lt_two two_lt_one_add_sqrt_two hG hH
    (hu.of_le (by simp))
    (fun t ht x ↦ by
      rw [rpow_two, sq_abs]
      exact (eq_neg_of_add_eq_zero_left (hwave t ht x)).trans (neg_neg _))
    hpos fun x ↦ (hvel x).derivWithin (uniqueDiffWithinAt_Ici 0)

/-! ## Radial profiles in `ℝ³` -/

/-- **Radial integrals of a profile in `ℝ³`.** For `R > 0` and `Φ` with `Φ s 0 = 0`,
`∫ Φ (|x| / R, (1 - |x|² / R²)₊) dx = 4 π R³ ∫₀¹ s² Φ (s, 1 - s²) ds` over `ℝ³`. This is
`PDE.Analysis.integral_profile` for `n = 3`. -/
theorem integral_profile_three (hR : 0 < R) (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ s, Φ s 0 = 0) :
    ∫ x : ℝ^3, Φ (‖x‖ / R) (1 - ‖x‖ ^ 2 / R ^ 2)⁺ =
      4 * π * R ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * Φ s (1 - s ^ 2) := by
  simpa only [PDE.Analysis.unitSphereArea_three, Nat.reduceSub] using
    PDE.Analysis.integral_profile 3 hR Φ hΦ

/-- **The energy of a radial profile.** Let `ψ` have the derivative `ψ'` everywhere, with `ψ`
zero on `(-∞, 0]`. For the cubic equation and `R > 0`, the data `A ψ (1 - |x|² / R²)`,
`B ψ (1 - |x|² / R²)` on `ℝ³` have the energy
`4 π R³ ∫₀¹ s² (½ (B² ψ² + 4 A² s² ψ'² / R²) - A⁴ ψ⁴ / 4) ds`, with `ψ`, `ψ'` taken at
`1 - s²`. -/
theorem energy_profile (hR : 0 < R) {ψ ψ' : ℝ → ℝ} (hψ : ∀ P, HasDerivAt ψ (ψ' P) P)
    (hψ0 : ∀ P ≤ 0, ψ P = 0) (A B : ℝ) :
    energy 3 (fun x : ℝ^3 ↦ A * ψ (1 - ‖x‖ ^ 2 / R ^ 2)) (fun x ↦ B * ψ (1 - ‖x‖ ^ 2 / R ^ 2)) =
      4 * π * R ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * (1 / 2 * ((B * ψ (1 - s ^ 2)) ^ 2 +
        A ^ 2 * (4 / R ^ 2 * s ^ 2 * ψ' (1 - s ^ 2) ^ 2)) - (A * ψ (1 - s ^ 2)) ^ 4 / 4) := by
  -- `ψ'` vanishes on `(-∞, 0]` too: there it is the derivative from the left of zero.
  have hψ'0 (P : ℝ) (hP : P ≤ 0) : ψ' P = 0 :=
    (uniqueDiffWithinAt_Iic P).eq_deriv _ (hψ P).hasDerivWithinAt
      ((hasDerivWithinAt_const P (Iic P) (0 : ℝ)).congr (fun x hx ↦ hψ0 x (hx.trans hP))
        (hψ0 P hP))
  have hpos {χ : ℝ → ℝ} (hχ : ∀ P ≤ 0, χ P = 0) (P : ℝ) : χ P⁺ = χ P := by
    rcases le_or_gt P 0 with hP | hP
    · rw [posPart_eq_zero.mpr hP, hχ 0 le_rfl, hχ P hP]
    · rw [posPart_eq_self.mpr hP.le]
  have hpt (x : ℝ^3) : 1 / 2 * ((B * ψ (1 - ‖x‖ ^ 2 / R ^ 2)) ^ 2 +
      ∑ i, ((∂[i] fun y : ℝ^3 ↦ A * ψ (1 - ‖y‖ ^ 2 / R ^ 2)) x) ^ 2) -
      |A * ψ (1 - ‖x‖ ^ 2 / R ^ 2)| ^ ((3 : ℝ) + 1) / (3 + 1) =
      1 / 2 * ((B * ψ (1 - ‖x‖ ^ 2 / R ^ 2)⁺) ^ 2 +
        A ^ 2 * (4 / R ^ 2 * (‖x‖ / R) ^ 2 * ψ' (1 - ‖x‖ ^ 2 / R ^ 2)⁺ ^ 2)) -
        (A * ψ (1 - ‖x‖ ^ 2 / R ^ 2)⁺) ^ 4 / 4 := by
    rw [sum_sq_partialDeriv_profile ((hψ _).const_mul A), abs_rpow_three_add_one, hpos hψ0,
      hpos hψ'0]
    cas
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  exact integral_profile_three hR (fun s P ↦ 1 / 2 * ((B * ψ P) ^ 2 +
    A ^ 2 * (4 / R ^ 2 * s ^ 2 * ψ' P ^ 2)) - (A * ψ P) ^ 4 / 4) fun s ↦ by
      simp [hψ0 0 le_rfl, hψ'0 0 le_rfl]

/-! ## The bump -/

/-- The bump `(1 - |x|² / R²)₊⁴` on `ℝ³`. For `R = 0` it is the constant `1`, since `x / 0 = 0` in
Lean; the statements about its support and its integrals assume `R > 0`. -/
def bump (R : ℝ) (x : ℝ^3) : ℝ := (1 - ‖x‖ ^ 2 / R ^ 2)⁺ ^ 4

/-- Every multiple of the bump is `C³` on `ℝ³`. -/
theorem contDiff_bump (A R : ℝ) : ContDiff ℝ 3 fun x ↦ A * bump R x :=
  contDiff_profile (by exact_mod_cast PDE.Analysis.contDiff_posPart_pow_succ 3 :
    ContDiff ℝ 3 fun y : ℝ ↦ y⁺ ^ 4) A R

/-- Every multiple of the bump of radius `R > 0` has compact support. -/
theorem hasCompactSupport_bump (hR : 0 < R) (A : ℝ) : HasCompactSupport fun x ↦ A * bump R x :=
  hasCompactSupport_profile (ψ := fun P ↦ P⁺ ^ 4)
    (fun P hP ↦ by simp [posPart_eq_zero.mpr hP]) hR A

/-- The mass of a multiple of the bump, `∫ A bump R = 512 π R³ A / 3465`. -/
theorem integral_bump (hR : 0 < R) (A : ℝ) : ∫ x, A * bump R x = 512 / 3465 * π * R ^ 3 * A :=
  (integral_profile_three hR (fun _ P ↦ A * P ^ 4) fun _ ↦ by simp).trans (by
    rw [show ∫ s in (0 : ℝ)..1, s ^ 2 * (A * (1 - s ^ 2) ^ 4) = 128 / 3465 * A by cas]
    cas)

/-- The square of the bump has the integral `∫ bump² = 131072 π R³ / 2078505`. -/
theorem integral_bump_sq (hR : 0 < R) : ∫ x, bump R x ^ 2 = 131072 / 2078505 * π * R ^ 3 :=
  (integral_profile_three hR (fun _ P ↦ (P ^ 4) ^ 2) fun _ ↦ by simp).trans (by
    rw [show ∫ s in (0 : ℝ)..1, s ^ 2 * ((1 - s ^ 2) ^ 4) ^ 2 = 32768 / 2078505 by cas]
    cas)

/-! ## The cubic equation from the bump -/

/-- **The energy of the bump.** For the cubic equation, the data `A bump R`, `B bump R` have
the energy `65536 π R / 2078505 · (B² R² + 114/7 A² - 425984/2171085 A⁴ R²)`. -/
theorem energy_bump (hR : 0 < R) (A B : ℝ) :
    energy 3 (fun x ↦ A * bump R x) (fun x ↦ B * bump R x) = 65536 * π * R / 2078505 *
      (B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 - 425984 / 2171085 * A ^ 4 * R ^ 2) := by
  have hcas (C : ℝ) : ∫ s in (0 : ℝ)..1, s ^ 2 * (1 / 2 * ((B * (1 - s ^ 2) ^ 4) ^ 2 +
      A ^ 2 * (C * s ^ 2 * (4 * (1 - s ^ 2) ^ 3) ^ 2)) - (A * (1 - s ^ 2) ^ 4) ^ 4 / 4) =
      16384 / 2078505 * B ^ 2 + 8192 / 255255 * A ^ 2 * C - 536870912 / 347123925225 * A ^ 4 := by
    cas
  refine (energy_profile hR (ψ := fun P ↦ P⁺ ^ 4) (ψ' := fun P ↦ 4 * P⁺ ^ 3)
    (fun P ↦ by simpa using PDE.Analysis.hasDerivAt_posPart_pow 2 P)
    (fun P hP ↦ by simp [posPart_eq_zero.mpr hP]) A B).trans ?_
  rw [intervalIntegral.integral_congr (g := fun s ↦ s ^ 2 * (1 / 2 * ((B * (1 - s ^ 2) ^ 4) ^ 2 +
    A ^ 2 * (4 / R ^ 2 * s ^ 2 * (4 * (1 - s ^ 2) ^ 3) ^ 2)) - (A * (1 - s ^ 2) ^ 4) ^ 4 / 4))
    fun s hs ↦ ?_, hcas]
  · cas using [hR.ne']
  · rw [uIcc_of_le zero_le_one] at hs
    simp only [posPart_eq_self.mpr (show 0 ≤ 1 - s ^ 2 by cas)]

/-- The energy of the data `A bump R`, `B bump R` for the cubic equation is negative when
`B² R² + 114/7 A² < 425984/2171085 A⁴ R²`. -/
theorem energy_bump_neg (hR : 0 < R)
    (hE : B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 < 425984 / 2171085 * A ^ 4 * R ^ 2) :
    energy 3 (fun x ↦ A * bump R x) (fun x ↦ B * bump R x) < 0 := by
  rw [energy_bump hR]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Levine's theorem for the bump.** The durations of all classical solutions of
`u_tt - Δu = u³` in `ℝ³` from `u = A bump R`, `u_t = B bump R` have a common bound when
`B² R² + 114/7 A² < 425984/2171085 A⁴ R²`. -/
theorem bump_levine (hR : 0 < R)
    (hE : B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 < 425984 / 2171085 * A ^ 4 * R ^ 2) :
    BddAbove (existenceTimes (fun z ↦ -z ^ 3) (fun x ↦ A * bump R x) fun x ↦ B * bump R x) := by
  rw [← focusing_three]
  exact levine (by norm_num) (hasCompactSupport_bump hR A) (hasCompactSupport_bump hR B)
    (energy_bump_neg hR hE)

/-- **Levine's theorem for the bump, with its solution.** For `R > 0` and
`B² R² + 114/7 A² < 425984/2171085 A⁴ R²` there is a maximal classical solution of
`u_tt - Δu = u³` in `ℝ³` from `u = A bump R`, `u_t = B bump R`: it lives up to a finite time `T`,
and no classical solution with the same data extends it. -/
theorem bump_levine_maximal (hR : 0 < R)
    (hE : B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 < 425984 / 2171085 * A ^ 4 * R ^ 2) :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ A * bump R x)
      (fun x ↦ B * bump R x) T u := by
  rw [← focusing_three]
  exact levine_maximal (by norm_num) (contDiff_bump A R) ((contDiff_bump B R).of_le (by norm_num))
    (hasCompactSupport_bump hR A) (hasCompactSupport_bump hR B) (energy_bump_neg hR hE)

/-- **Lifespan for the bump.** For `R > 0`, `A B > 0` and
`B² R² + 114/7 A² < 425984/2171085 A⁴ R²`, a classical solution before `T` of `u_tt - Δu = u³`
in `ℝ³` from `u = A bump R`, `u_t = B bump R` has `T ≤ A / B`. -/
theorem bump_lifespan_le (hR : 0 < R) (hAB : 0 < A * B)
    (hE : B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 < 425984 / 2171085 * A ^ 4 * R ^ 2) {T : ℝ}
    {u : ℝ^4 → ℝ}
    (hu : IsSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ A * bump R x) (fun x ↦ B * bump R x) T u) :
    T ≤ A / B := by
  rw [← focusing_three] at hu
  exact (lifespan_le_of_mul (by norm_num) (hasCompactSupport_bump hR A)
    (hasCompactSupport_bump hR B) (by rw [integral_bump_sq hR]; positivity) hAB
    (energy_bump_neg hR hE) T ⟨u, hu⟩).trans_eq (by cas)

/-- The cubic equation `u_tt - Δu = u³` in `ℝ³` has a maximal classical solution from
`u = u_t = 10 (1 - |x|²)₊⁴`, and its lifespan is at most `1`. -/
theorem bump_levine_maximal_le_one :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ 10 * bump 1 x)
      (fun x ↦ 10 * bump 1 x) T u ∧ T ≤ 1 := by
  have hE : (10 : ℝ) ^ 2 * 1 ^ 2 + 114 / 7 * 10 ^ 2 < 425984 / 2171085 * 10 ^ 4 * 1 ^ 2 := by cas
  obtain ⟨T, u, hu⟩ := bump_levine_maximal one_pos hE
  exact ⟨T, u, hu, by
    simpa using bump_lifespan_le one_pos (by norm_num) hE hu.toIsSolutionBefore⟩

/-! ## Small data -/

/-- **John's theorem for the bump.** For `1 < p < 1 + √2` and every `δ ≥ 0`, `ε > 0` and
`R > 0`, the durations of all classical solutions of `u_tt - Δu = |u|^p` in `ℝ³` from
`u = δ bump R`, `u_t = ε bump R` have a common bound. -/
theorem bump_john (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε) (hp : 1 < p) (hp' : p < 1 + √2) :
    BddAbove (existenceTimes (fun z ↦ -|z| ^ p) (fun x ↦ δ * bump R x) fun x ↦ ε * bump R x) :=
  john hp hp' (contDiff_bump δ R) ((contDiff_bump ε R).of_le (by norm_num))
    (hasCompactSupport_bump hR δ) (hasCompactSupport_bump hR ε)
    (by rw [integral_bump hR]; positivity) (by rw [integral_bump hR]; positivity)

/-- **John's theorem for the bump, with its solution.** For `2 ≤ p < 1 + √2` and every `δ ≥ 0`,
`ε > 0` and `R > 0` there is a maximal classical solution of `u_tt - Δu = |u|^p` in `ℝ³` from
`u = δ bump R`, `u_t = ε bump R`: it lives up to a finite time `T`, and no classical solution
with the same data extends it. -/
theorem bump_john_maximal (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε) (hp : 2 ≤ p)
    (hp' : p < 1 + √2) :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -|z| ^ p) (fun x ↦ δ * bump R x)
      (fun x ↦ ε * bump R x) T u :=
  john_maximal hp hp' (contDiff_bump δ R) ((contDiff_bump ε R).of_le (by norm_num))
    (hasCompactSupport_bump hR δ) (hasCompactSupport_bump hR ε)
    (by rw [integral_bump hR]; positivity) (by rw [integral_bump hR]; positivity)

/-- **The quadratic equation.** For every `δ ≥ 0`, `ε > 0` and `R > 0` there is a maximal
classical solution of `u_tt - Δu = u²` in `ℝ³` from `u = δ bump R`, `u_t = ε bump R`: it lives up
to a finite time `T`, and no classical solution with the same data extends it. This is
`bump_john_maximal` at `p = 2`. -/
theorem bump_john_maximal_sq (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ T u, IsMaximalSolutionBefore (fun z ↦ -z ^ 2) (fun x ↦ δ * bump R x)
      (fun x ↦ ε * bump R x) T u := by
  rw [show (fun z : ℝ ↦ -z ^ 2) = fun z ↦ -|z| ^ (2 : ℝ) from funext fun z ↦ by cas]
  exact bump_john_maximal hR hδ hε le_rfl two_lt_one_add_sqrt_two

/-! ## The smooth bump -/

/-- The smooth bump on `ℝ³`: `exp (-1 / (1 - |x|² / R²))` for `|x| < R` and `0` for `|x| ≥ R`,
when `R > 0`. For `R = 0` it is the constant `exp (-1)`, since `x / 0 = 0` in Lean; the
statements about its support and its integrals assume `R > 0`. -/
def smoothBump (R : ℝ) (x : ℝ^3) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2 / R ^ 2)

/-- Every multiple of the smooth bump is smooth on `ℝ³`. -/
theorem contDiff_smoothBump (A R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ A * smoothBump R x :=
  contDiff_profile expNegInvGlue.contDiff A R

/-- Every multiple of the smooth bump of radius `R > 0` has compact support. -/
theorem hasCompactSupport_smoothBump (hR : 0 < R) (A : ℝ) :
    HasCompactSupport fun x ↦ A * smoothBump R x :=
  hasCompactSupport_profile (fun _ ↦ expNegInvGlue.zero_of_nonpos) hR A

/-- For `R > 0` and `k ≥ 1`, the power `k` of the smooth bump has a positive integral. -/
theorem integral_smoothBump_pow_pos (hR : 0 < R) {k : ℕ} (hk : k ≠ 0) :
    0 < ∫ x, smoothBump R x ^ k := by
  have hc : Continuous fun x : ℝ^3 ↦ smoothBump R x ^ k :=
    ((contDiff_smoothBump 1 R).continuous.congr fun x ↦ one_mul _).pow k
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_
    (fun x ↦ pow_nonneg (expNegInvGlue.nonneg _) k) ?_
  · simpa only [one_mul, smoothBump] using hasCompactSupport_profile
      (ψ := fun P ↦ expNegInvGlue P ^ k)
      (fun P hP ↦ (congrArg (· ^ k) (expNegInvGlue.zero_of_nonpos hP)).trans (zero_pow hk)) hR 1
  · simp [smoothBump]

/-- **A bound for the energy of the smooth bump.** For the cubic equation, `R > 0` and the data
`A smoothBump R`, `B smoothBump R`, let `ψ = expNegInvGlue` satisfy `ψ(1 - s²)² ≤ c₁` and
`ψ'(1 - s²)² ≤ c₂` for every `s`, and `m ≤ ψ(1 - s²)⁴` for `0 ≤ s ≤ 1/2`. Then the energy is at
most `4 π R³ (c₁ B² / 6 + 2 c₂ A² / (5 R²) - m A⁴ / 96)`. Better bounds of the profile give a
smaller bound; `energy_smoothBump_neg` takes `3/20`, `5/16` and `12/3125`. Proof:
`energy_profile` writes the energy as `4 π R³` times an integral over `[0, 1]`; the integrand is
at most a polynomial in `s` with the three constants on `[0, 1/2]` and with `m = 0` on
`[1/2, 1]`, and `cas` integrates the two polynomials. -/
theorem energy_smoothBump_le (hR : 0 < R) {c₁ c₂ m : ℝ}
    (h₁ : ∀ s : ℝ, expNegInvGlue (1 - s ^ 2) ^ 2 ≤ c₁)
    (h₂ : ∀ s : ℝ, deriv expNegInvGlue (1 - s ^ 2) ^ 2 ≤ c₂)
    (h₃ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), m ≤ expNegInvGlue (1 - s ^ 2) ^ 4) :
    energy 3 (fun x ↦ A * smoothBump R x) (fun x ↦ B * smoothBump R x) ≤
      4 * π * R ^ 3 * (c₁ * B ^ 2 / 6 + 2 * c₂ * A ^ 2 / (5 * R ^ 2) - m * A ^ 4 / 96) := by
  have hc0 : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have hc1 : Continuous (deriv expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_deriv (n := 1) le_rfl
  have hc : Continuous fun s : ℝ ↦ s ^ 2 * (1 / 2 * ((B * expNegInvGlue (1 - s ^ 2)) ^ 2 +
      A ^ 2 * (4 / R ^ 2 * s ^ 2 * deriv expNegInvGlue (1 - s ^ 2) ^ 2)) -
      (A * expNegInvGlue (1 - s ^ 2)) ^ 4 / 4) := by
    fun_prop
  -- The integrand, with `μ` a lower bound of `ψ⁴`.
  have hpt (μ s : ℝ) (hμ : μ ≤ expNegInvGlue (1 - s ^ 2) ^ 4) :
      s ^ 2 * (1 / 2 * ((B * expNegInvGlue (1 - s ^ 2)) ^ 2 +
        A ^ 2 * (4 / R ^ 2 * s ^ 2 * deriv expNegInvGlue (1 - s ^ 2) ^ 2)) -
        (A * expNegInvGlue (1 - s ^ 2)) ^ 4 / 4) ≤
      s ^ 2 * (1 / 2 * (B ^ 2 * c₁ + A ^ 2 * (4 / R ^ 2 * s ^ 2 * c₂)) - A ^ 4 * μ / 4) := by
    have h1 := h₁ s
    have h2 := h₂ s
    rw [mul_pow, mul_pow]
    gcongr
  have hcas₁ (C μ : ℝ) : ∫ s in (0 : ℝ)..(1 / 2), s ^ 2 * (1 / 2 * (B ^ 2 * c₁ +
      A ^ 2 * (C * s ^ 2 * c₂)) - A ^ 4 * μ / 4) =
      B ^ 2 * c₁ / 48 + A ^ 2 * C * c₂ / 320 - A ^ 4 * μ / 96 := by
    cas
  have hcas₂ (C μ : ℝ) : ∫ s in (1 / 2 : ℝ)..1, s ^ 2 * (1 / 2 * (B ^ 2 * c₁ +
      A ^ 2 * (C * s ^ 2 * c₂)) - A ^ 4 * μ / 4) =
      7 * B ^ 2 * c₁ / 48 + 31 * A ^ 2 * C * c₂ / 320 - 7 * A ^ 4 * μ / 96 := by
    cas
  refine (energy_profile hR (ψ := expNegInvGlue) (ψ' := deriv expNegInvGlue)
    (fun P ↦ ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) P).hasDerivAt)
    (fun _ ↦ expNegInvGlue.zero_of_nonpos) A B).trans_le
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1)]
  refine (add_le_add
    (intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun s hs ↦ hpt m s (h₃ s hs))
    (intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun s _ ↦ hpt 0 s (by positivity))).trans_eq ?_
  rw [hcas₁, hcas₂]
  cas using [hR.ne']

/-- **The energy of the smooth bump is negative** for the cubic equation, `R > 0` and the data
`A smoothBump R`, `B smoothBump R`, when `625 B² R² + 3125 A² < A⁴ R²`. The condition is
sufficient, not necessary: it comes from the bounds `ψ² ≤ 3/20` and `ψ'² ≤ 5/16` on `[0, 1]`
and `ψ⁴ ≥ 12/3125` on `[3/4, 1]` for `ψ = expNegInvGlue`, which bound the energy by
`4 π R³ (B² / 40 + A² / (8 R²) - A⁴ / 25000)` (`energy_smoothBump_le`). -/
theorem energy_smoothBump_neg (hR : 0 < R)
    (hE : 625 * B ^ 2 * R ^ 2 + 3125 * A ^ 2 < A ^ 4 * R ^ 2) :
    energy 3 (fun x ↦ A * smoothBump R x) (fun x ↦ B * smoothBump R x) < 0 := by
  have h1 (s : ℝ) : expNegInvGlue (1 - s ^ 2) ^ 2 ≤ 3 / 20 :=
    (pow_le_pow_left₀ (expNegInvGlue.nonneg _)
      (expNegInvGlue.monotone (sub_le_self 1 (sq_nonneg s))) 2).trans (by
        rw [show expNegInvGlue 1 = exp (-1) by simp [expNegInvGlue]]
        cega)
  have h2 (s : ℝ) : deriv expNegInvGlue (1 - s ^ 2) ^ 2 ≤ 5 / 16 := by
    have h0 := expNegInvGlue.deriv_nonneg (1 - s ^ 2)
    have h4 : deriv expNegInvGlue (1 - s ^ 2) ≤ 11 / 20 :=
      (expNegInvGlue.deriv_le _).trans (by cega)
    cega
  have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      12 / 3125 ≤ expNegInvGlue (1 - s ^ 2) ^ 4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (expNegInvGlue.nonneg _)
      (expNegInvGlue.monotone (show 3 / 4 ≤ 1 - s ^ 2 by cega)) 4)
    rw [show expNegInvGlue (3 / 4) = exp (-(4 / 3)) by norm_num [expNegInvGlue]]
    cega
  refine (energy_smoothBump_le hR h1 h2 hm).trans_lt (mul_neg_of_pos_of_neg (by positivity) ?_)
  rw [show 3 / 20 * B ^ 2 / 6 + 2 * (5 / 16) * A ^ 2 / (5 * R ^ 2) - 12 / 3125 * A ^ 4 / 96 =
    (625 * B ^ 2 * R ^ 2 + 3125 * A ^ 2 - A ^ 4 * R ^ 2) / (25000 * R ^ 2) by
      cas using [hR.ne']]
  exact div_neg_of_neg_of_pos (by cas using [hE]) (by positivity)

/-- **Levine's theorem for the smooth bump.** For `R > 0` and `625 B² R² + 3125 A² < A⁴ R²`, the
cubic equation `u_tt - Δu = u³` in `ℝ³` has, from `u = A smoothBump R`, `u_t = B smoothBump R`, a
smooth solution on `[0, T)`, `T < ∞`, that is unbounded on every strip `[a, T) × ℝ³`, `a < T`,
and that no classical solution with the same data outlives. -/
theorem smoothBump_levine_unbounded (hR : 0 < R)
    (hE : 625 * B ^ 2 * R ^ 2 + 3125 * A ^ 2 < A ^ 4 * R ^ 2) :
    ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ A * smoothBump R x)
      (fun x ↦ B * smoothBump R x) T u :=
  levine_unbounded (contDiff_smoothBump A R) (contDiff_smoothBump B R)
    (hasCompactSupport_smoothBump hR A) (hasCompactSupport_smoothBump hR B)
    (energy_smoothBump_neg hR hE)

/-- **Lifespan for the smooth bump.** For `R > 0`, `A B > 0` and
`625 B² R² + 3125 A² < A⁴ R²`, a solution of `u_tt - Δu = u³` in `ℝ³` from `u = A smoothBump R`,
`u_t = B smoothBump R` that is unbounded near the time `T` has `T ≤ A / B`. -/
theorem smoothBump_lifespan_le (hR : 0 < R) (hAB : 0 < A * B)
    (hE : 625 * B ^ 2 * R ^ 2 + 3125 * A ^ 2 < A ^ 4 * R ^ 2) {T : ℝ} {u : ℝ^4 → ℝ}
    (hu : IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ A * smoothBump R x)
      (fun x ↦ B * smoothBump R x) T u) : T ≤ A / B := by
  refine hu.time_le (by fun_prop) fun S hS ↦ ?_
  rw [← focusing_three] at hS
  exact (lifespan_le_of_mul (by norm_num) (hasCompactSupport_smoothBump hR A)
    (hasCompactSupport_smoothBump hR B) (integral_smoothBump_pow_pos hR two_ne_zero) hAB
    (energy_smoothBump_neg hR hE) S hS).trans_eq (by cas)

/-- The cubic equation `u_tt - Δu = u³` in `ℝ³` has, from
`u = u_t = 100 exp (-1 / (1 - |x|²))` for `|x| < 1` and `0` outside, a smooth solution on
`[0, T)` with `T ≤ 1` that is unbounded on every strip `[a, T) × ℝ³`, `a < T`. -/
theorem smoothBump_levine_unbounded_le_one :
    ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ 100 * smoothBump 1 x)
      (fun x ↦ 100 * smoothBump 1 x) T u ∧ T ≤ 1 := by
  have hE : 625 * (100 : ℝ) ^ 2 * 1 ^ 2 + 3125 * 100 ^ 2 < 100 ^ 4 * 1 ^ 2 := by cas
  obtain ⟨T, u, hu⟩ := smoothBump_levine_unbounded one_pos hE
  exact ⟨T, u, hu, by simpa using smoothBump_lifespan_le one_pos (by norm_num) hE hu⟩

/-- **John's theorem for the smooth bump.** For every `δ ≥ 0`, `ε > 0` and `R > 0`, the quadratic
equation `u_tt - Δu = u²` in `ℝ³` has, from `u = δ smoothBump R`, `u_t = ε smoothBump R`, a
smooth solution on `[0, T)`, `T < ∞`, that is unbounded on every strip `[a, T) × ℝ³`, `a < T`,
and that no classical solution with the same data outlives. -/
theorem smoothBump_john_unbounded (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 2) (fun x ↦ δ * smoothBump R x)
      (fun x ↦ ε * smoothBump R x) T u := by
  have hI : 0 < ∫ x, smoothBump R x := by
    simpa only [pow_one] using integral_smoothBump_pow_pos hR one_ne_zero
  exact john_unbounded (contDiff_smoothBump δ R) (contDiff_smoothBump ε R)
    (hasCompactSupport_smoothBump hR δ) (hasCompactSupport_smoothBump hR ε)
    (by rw [integral_const_mul]; exact mul_nonneg hδ hI.le)
    (by rw [integral_const_mul]; exact mul_pos hε hI)

/-! ## The lifespan with the energy, for proportional data and the bumps -/

/-- `ψ(1 - s²)² ≤ t²` for every `s` when `ψ(1) ≤ t`, for `ψ = expNegInvGlue`, which is
nonnegative and increasing. -/
theorem glue_sq_le {t : ℝ} (ht : expNegInvGlue 1 ≤ t) (s : ℝ) :
    expNegInvGlue (1 - s ^ 2) ^ 2 ≤ t ^ 2 :=
  pow_le_pow_left₀ (expNegInvGlue.nonneg _)
    ((expNegInvGlue.monotone (sub_le_self 1 (sq_nonneg s))).trans ht) 2

/-- `ψ'(1 - s²)² ≤ d²` for every `s` when `ψ' ≤ d`, for `ψ = expNegInvGlue`, whose slope is
nonnegative. -/
theorem glue_deriv_sq_le {d : ℝ} (hd : ∀ P, deriv expNegInvGlue P ≤ d) (s : ℝ) :
    deriv expNegInvGlue (1 - s ^ 2) ^ 2 ≤ d ^ 2 :=
  pow_le_pow_left₀ (expNegInvGlue.deriv_nonneg _) (hd _) 2

/-- `q⁴ ≤ ψ(1 - s²)⁴` for `0 ≤ s ≤ 1/2` when `0 ≤ q ≤ ψ(3/4)`, for `ψ = expNegInvGlue`: there
`1 - s² ≥ 3/4`. -/
theorem le_glue_pow_four {q : ℝ} (hq : q ≤ expNegInvGlue (3 / 4)) (hq0 : 0 ≤ q) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : q ^ 4 ≤ expNegInvGlue (1 - s ^ 2) ^ 4 :=
  pow_le_pow_left₀ hq0 (hq.trans (expNegInvGlue.monotone (by nlinarith [hs.1, hs.2]))) 4

/-- **The mass of the smooth bump.** For `R > 0` and `ψ(1) ≤ t`,
`∫ smoothBump R ² ≤ 4 π R³ t² / 3`. Proof: the radial integral `integral_profile_three` and
`ψ(1 - s²)² ≤ t²`. -/
theorem integral_smoothBump_sq_le (hR : 0 < R) {t : ℝ} (ht : expNegInvGlue 1 ≤ t) :
    ∫ x, smoothBump R x ^ 2 ≤ 4 * π * R ^ 3 * t ^ 2 / 3 := by
  have hpos (P : ℝ) : expNegInvGlue P⁺ = expNegInvGlue P := by
    rcases le_or_gt P 0 with hP | hP
    · rw [posPart_eq_zero.mpr hP, expNegInvGlue.zero_of_nonpos le_rfl,
        expNegInvGlue.zero_of_nonpos hP]
    · rw [posPart_eq_self.mpr hP.le]
  have h := integral_profile_three hR (fun _ P ↦ expNegInvGlue P ^ 2)
    fun _ ↦ by simp [expNegInvGlue.zero_of_nonpos le_rfl]
  simp only [hpos] at h
  have hc : Continuous fun s : ℝ ↦ s ^ 2 * expNegInvGlue (1 - s ^ 2) ^ 2 := by
    have := (expNegInvGlue.contDiff (n := 0)).continuous
    fun_prop
  calc ∫ x, smoothBump R x ^ 2
      = 4 * π * R ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * expNegInvGlue (1 - s ^ 2) ^ 2 := h
    _ ≤ 4 * π * R ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun s _ ↦ mul_le_mul_of_nonneg_left (glue_sq_le ht s) (sq_nonneg s)) (by positivity)
    _ = 4 * π * R ^ 3 * t ^ 2 / 3 := by
      rw [show ∫ s in (0 : ℝ)..1, s ^ 2 * t ^ 2 = t ^ 2 / 3 by cas]
      ring

/-- **Levine's bound for proportional data.** For `p > 1` and `n ≥ 1`, let `A φ`, `B φ` be
compactly supported data on `ℝ^n` with `A > 0`, `0 < ∫ φ² ≤ k` and energy at most `e < 0`. A
classical solution before `T` of `u_tt - Δu = |u|^(p-1) u` from them has
`T ≤ 4 A / ((p - 1) (√(B² - 2 e / k) + B))`, for every sign of `B`. Proof: `lifespan_le_sqrt`,
with `∫ (A φ)² = A² ∫ φ²` and `∫ A φ B φ = A B ∫ φ²`; its bound grows with `∫ φ²`. -/
theorem lifespan_le_of_mul_sqrt [Fact (0 < n)] (hp : 1 < p) {φ : ℝ^n → ℝ} {e k : ℝ}
    (hA : HasCompactSupport fun x ↦ A * φ x) (hB : HasCompactSupport fun x ↦ B * φ x)
    (hA0 : 0 < A) (hφ : 0 < ∫ x, φ x ^ 2) (hk : ∫ x, φ x ^ 2 ≤ k)
    (hE : energy p (fun x ↦ A * φ x) (fun x ↦ B * φ x) ≤ e) (he : e < 0) {T : ℝ}
    {u : ℝ^(n + 1) → ℝ} (hu : IsSolutionBefore (fun z ↦ -(|z| ^ (p - 1) * z))
      (fun x ↦ A * φ x) (fun x ↦ B * φ x) T u) :
    T ≤ 4 * A / ((p - 1) * (√(B ^ 2 - 2 * e / k) + B)) := by
  set c := ∫ x, φ x ^ 2 with hc
  have h1 : ∫ x, (A * φ x) ^ 2 = A ^ 2 * c := by
    rw [hc, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have h2 : ∫ x, A * φ x * (B * φ x) = A * B * c := by
    rw [hc, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hT := lifespan_le_sqrt hp hA hB hE he hu
  rw [h1, h2] at hT
  have hk0 : 0 < k := hφ.trans_le hk
  have hp1 : 0 < p - 1 := by linarith
  have hc0 : c ≠ 0 := hφ.ne'
  have hsq : √((A * B * c) ^ 2 - 2 * e * (A ^ 2 * c)) = A * c * √(B ^ 2 - 2 * e / c) := by
    rw [show (A * B * c) ^ 2 - 2 * e * (A ^ 2 * c) = (A * c) ^ 2 * (B ^ 2 - 2 * e / c) by
      field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show (0 : ℝ) ≤ A * c by positivity)]
  rw [hsq] at hT
  -- `√(B² - 2 e / m) > |B| ≥ -B` for `m > 0`, since `e < 0`.
  have hden (m : ℝ) (hm : 0 < m) : 0 < √(B ^ 2 - 2 * e / m) + B := by
    have hneg : 2 * e / m < 0 := div_neg_of_neg_of_pos (by linarith) hm
    have hlt : |B| < √(B ^ 2 - 2 * e / m) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le B]
  have hcT : 4 * (A ^ 2 * c) / ((p - 1) * (A * c * √(B ^ 2 - 2 * e / c) + A * B * c)) =
      4 * A / ((p - 1) * (√(B ^ 2 - 2 * e / c) + B)) := by
    rw [show A * c * √(B ^ 2 - 2 * e / c) + A * B * c = A * c * (√(B ^ 2 - 2 * e / c) + B) by
      ring, div_eq_div_iff (mul_pos hp1 (mul_pos (mul_pos hA0 hφ) (hden c hφ))).ne'
      (mul_pos hp1 (hden c hφ)).ne']
    ring
  have hck : 2 * e / c ≤ 2 * e / k := by
    rw [div_le_div_iff₀ hφ hk0]
    nlinarith
  refine (hT.trans_eq hcT).trans (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hp1 (hden k hk0)) (mul_le_mul_of_nonneg_left ?_ hp1.le))
  linarith [Real.sqrt_le_sqrt (show B ^ 2 - 2 * e / k ≤ B ^ 2 - 2 * e / c by linarith)]

/-- **Levine's bound for the bump.** For `R > 0`, `A > 0` and
`B² R² + 114/7 A² < 425984/2171085 A⁴ R²`, a classical solution before `T` of `u_tt - Δu = u³`
in `ℝ³` from `u = A bump R`, `u_t = B bump R` has
`T ≤ 2 A / (√(425984/2171085 A⁴ - 114 A² / (7 R²)) + B)`, for every sign of `B`. For `B > 0`
this is below the bound `A / B` of `bump_lifespan_le`, and for `B = 0`, data at rest, it is a
bound that `bump_lifespan_le` does not give. Proof: `lifespan_le_of_mul_sqrt` with the exact
energy `energy_bump` and the exact mass `integral_bump_sq`. -/
theorem bump_lifespan_le_sqrt (hR : 0 < R) (hA : 0 < A)
    (hE : B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 < 425984 / 2171085 * A ^ 4 * R ^ 2) {T : ℝ}
    {u : ℝ^4 → ℝ}
    (hu : IsSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ A * bump R x) (fun x ↦ B * bump R x) T u) :
    T ≤ 2 * A / (√(425984 / 2171085 * A ^ 4 - 114 * A ^ 2 / (7 * R ^ 2)) + B) := by
  rw [← focusing_three] at hu
  have hk := integral_bump_sq hR
  have h := lifespan_le_of_mul_sqrt (p := 3) (by norm_num) (hasCompactSupport_bump hR A)
    (hasCompactSupport_bump hR B) hA (by rw [hk]; positivity) hk.le (energy_bump hR A B).le
    (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hu
  rw [show B ^ 2 - 2 * (65536 * π * R / 2078505 * (B ^ 2 * R ^ 2 + 114 / 7 * A ^ 2 -
      425984 / 2171085 * A ^ 4 * R ^ 2)) / (131072 / 2078505 * π * R ^ 3) =
      425984 / 2171085 * A ^ 4 - 114 * A ^ 2 / (7 * R ^ 2) by
    field_simp [hR.ne', Real.pi_ne_zero]
    ring] at h
  rwa [show (4 : ℝ) * A = 2 * (2 * A) by ring, show (3 : ℝ) - 1 = 2 by norm_num,
    mul_div_mul_left _ _ two_ne_zero] at h

end Wave
