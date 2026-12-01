/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/Theorem11.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.LaterActivationJetBounds
public import Euler.Torus.Induction.UniformStageEstimates
public import Euler.Torus.Launch.LaterWavePrimaryPressureBound

/-!
# Theorem 1.1: blowup of a smooth Euler solution on the torus without a force

There is a smooth, periodic, odd, divergence-free velocity `u₀` and a smooth solution of the Euler
equations without a force on the torus that starts from `u₀` and has no smooth continuation beyond a
finite time `T`. That is `TorusEuler.finiteTimeSingularity`, which also says that the velocity stays
bounded and that the vorticity at the origin tends to infinity as `t ↑ T`. The proof applies
`TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts` to the two costs of
`TorusEuler.nonempty_laterPrimaryCosts`. `Euler.Torus.Outline` uses the theorem.

## Motivation

Is there a smooth solution of the Euler equations on the torus, without a force, that blows up in
finite time? This module holds the theorem that there is one, `TorusEuler.finiteTimeSingularity`,
which is Theorem 1.1 of the paper. Questions `euler-blowup` and `euler-singular-time` of the site.

## The idea

The solution is the limit of a sequence of smooth approximate solutions. The first is a
stationary shear. Each next one adds a wave of much higher frequency, localized near the origin,
which the strain of the earlier waves amplifies until it dominates them; a finite hierarchy of
correctors and a cutoff in frequency keep the error of the new approximate solution small. The
frequencies grow so fast that the times at which the waves take over converge to a finite time
`T`, the velocity stays bounded, and the vorticity at the origin grows without bound. The modules
below this one prove that the estimates of one step hold with constants that do not depend on the
step, from finitely many fixed costs (`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`),
and that such uniform estimates give the theorem
(`TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates`). This module supplies the last two
of these costs, for the leading pressure and for the activation of the later waves, and concludes.

## Main results

* **construction** `TorusEuler.finiteTimeSingularity`: `TorusEuler.FiniteTimeSingularity` holds:
  there are a smooth, periodic, odd, divergence-free velocity `u₀`, a time `T > 0` and a smooth
  periodic solution `(u, p)` of the Euler equations without a force on `[0, T)` with `u 0 = u₀` that
  has no smooth continuation, whose velocity stays bounded, whose vorticity at the origin tends to
  infinity as `t ↑ T`, for which the time integrals of the sup norms of `∇u` and of `curl u` are
  infinite, and such that `u` and `∂ₜu` converge with all spatial derivatives on compact sets away
  from the lattice. It is an existence statement: the proof constructs one datum.
* **construction** `TorusEuler.nonempty_laterPrimaryCosts`: the two fixed costs of the later
  waves exist: a bound from above for the Hessian of the leading pressure and a bound for the
  jets of the activation term, each a constant times a power of the parent frequency.

## Relations

`finiteTimeSingularity` is `TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts`
(`Euler.Torus.Induction`) applied to the costs of `nonempty_laterPrimaryCosts`, which come from
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leading_pressure_hessian_bound` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_activationPrimary_phaseJetBound`.
`Euler.Torus.Outline` derives the statement about the datum alone (`TorusEuler.breakdown`) and
shows that the auxiliary theorem `TorusEuler.auxiliaryTerminalSmoothness` implies this one.
`ComparatorChallenges/EulerTorus.json` names this module as the solution of the challenge.

## What stays open

No rate of blowup is stated. The datum is the one that the construction produces; nothing is
said about other data, about `ℝ³`, or about solutions that are not smooth.
-/

@[expose] public section

namespace TorusEuler

/-- The fixed costs of the later waves exist: constants, chosen before the schedule of
frequencies, that bound the Hessian of the leading pressure from above and the jets of the
activation term, for every later wave whose radius exponent is above a fixed floor. The floor is
the larger of the floors of the two estimates. -/
theorem nonempty_laterPrimaryCosts : Nonempty LaterPrimaryCosts := by
  obtain ⟨Apressure, Cpressure, _, hCpressure, hPressure⟩ :=
    InductiveEulerTip.SelectedLaterInput.exists_leading_pressure_hessian_bound
  obtain ⟨Aactivation, Cactivation, _, hCactivation, hActivation⟩ :=
    InductiveEulerTip.SelectedLaterInput.exists_activationPrimary_phaseJetBound
  exact ⟨
    { radiusFloor := max Apressure Aactivation
      pressureCost := Cpressure
      pressurePower := fun a => 2 * a + 74
      activationCost := Cactivation
      pressure_nonneg := hCpressure
      activation_nonneg := hCactivation
      pressure := fun d ha => hPressure d ((le_max_left _ _).trans ha)
      activation := fun d ha => hActivation d ((le_max_right _ _).trans ha) }⟩

/-- Theorem 1.1 of the paper: there is a smooth, odd, divergence-free periodic velocity whose smooth
solution of the Euler equations without a force on the torus blows up at a finite time `T`: the
solution cannot be continued, the vorticity at the origin tends to infinity, the time integrals of
the sup norms of the gradient and of the vorticity are infinite, the velocity stays bounded, and
away from the lattice the velocity and its time derivative converge with all derivatives. This is
the main theorem of the library. The proof applies the theorem on the uniform estimates of the
inductive step to the two remaining fixed costs. -/
theorem finiteTimeSingularity : FiniteTimeSingularity :=
  finiteTimeSingularity_of_laterPrimaryCosts (Classical.choice nonempty_laterPrimaryCosts)

end TorusEuler
