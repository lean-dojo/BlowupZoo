/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotentialShape

/-!
# Statements on one potential scalar: admissible on the axis, smooth, decaying

The vector potentials of an adjoint defect are finite sums of potential scalars, whose angular
factor `e^{iMθ} (1 - x²)^a` can be singular on the axis. Three propositions on one scalar are stated
here, with the condition `Breakdown.PotentialShape.AxisAdmissible` under which they hold: smoothness
away from the origin, smoothness near it, and decay at a rate `h` with two derivatives.
`NavierStokes.Unforced.CellReduction.PotScalarOff` and
`NavierStokes.Unforced.CellReduction.PotScalarOrigin` prove the first two, and
`NavierStokes.Unforced.CellReduction.PotScalarDecay` the third from them.

## Motivation

The vector potentials of an adjoint defect are finite sums of potential scalars. Which
properties of one scalar give the regularity and the decay of the potentials? This module
states three, and the condition on the axis under which they hold. It serves the potentials
of the adjoint defect in the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

A potential scalar is
`e^{i(2πnσ + Mθ + jΦ(|y|²))} t^l (1 - t)^h (1 - x²)^a A(t, x)`, with one more factor `sin ϑ`
in the components that carry a sine; `A` is a jet spline. The angular factor is singular on
the axis unless `a ≥ 1`, or `M = 0` without the sine, or `|M| = 1` with the sine. The
condition `AxisAdmissible` asks that otherwise the spline vanish on the cells next to the
axis. The three propositions say: the scalar is `C¹` off the origin with a gradient that is
Lipschitz on annuli; it is `C¹` at the origin with a Lipschitz gradient nearby, if it
vanishes there to order two; and it decays at the rate `h` with two derivatives. A pick is a
choice of scalars per key and component, such as those of `θ` or of `φ`.

## Main results

* **definition** `Breakdown.PotentialShape.AxisAdmissible`: if `M ≠ 0` without the sine, or
  `|M| ≠ 1` with the sine, then `axisPower ≥ 1` or the spline vanishes on the cells next to
  the axis (`AxisCellsVanish`).
* **definition** `Breakdown.PotentialShape.ScalarSmoothAwayFromOrigin`,
  `Breakdown.PotentialShape.ScalarSmoothNearOrigin`: the two smoothness propositions, for
  admissible scalars with a spline of class `IsJetClass 1 1`.
* **definition** `Breakdown.PotentialShape.ScalarDecayOrder`: for admissible scalars with
  `IsPotentialScalar 2 h S`, the bounds `C/(1 + |y|)^h` and `C/(1 + |y|)^{h+1}` for the scalar
  and its gradient, and `C/(1 + |y|)^{h+2}` almost everywhere for the second derivative.
* **definition** `Breakdown.PotentialShape.IsPotentialPick`: every scalar of the pick is a
  potential scalar of orders `2` and `h`, and for keys with `label.1 ≠ 0` it has
  `axisPower ≥ 1` or a spline that vanishes on the cells next to the axis.
* **all** `Breakdown.PotentialShape.isPotentialPick_theta`,
  `Breakdown.PotentialShape.isPotentialPick_phi`: in a valid potential series the scalars of
  `θ` form a pick with `h = 2`, those of `φ` a pick with `h = 1`.
* **all** `Breakdown.PotentialShape.axisAdmissible_of_pick`: every component of a pick is
  admissible on the axis, with the azimuthal number shifted by `+1`, `-1` or `0`.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotentialShape`; the scalars and the
potential series are defined in `NavierStokes.Unforced.CertCell.StatementDefs`. The
propositions are proved in `NavierStokes.Unforced.CellReduction.PotScalarOff`,
`NavierStokes.Unforced.CellReduction.PotScalarOrigin` and
`NavierStokes.Unforced.CellReduction.PotScalarDecay`, and used in
`NavierStokes.Unforced.CellReduction.PotTheta`, `NavierStokes.Unforced.CellReduction.PotPhi`,
`NavierStokes.Unforced.CellReduction.PotPhiDecay` and
`NavierStokes.Unforced.CellReduction.PotThetaSmooth`.

## What stays open

The module states the three propositions and proves only the two facts on picks. That a
potential series is valid is a condition of the cell system.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

/-- The condition on the axis for a potential scalar `S` with the azimuthal number `M`. If `M ≠ 0`
without the sine, or `|M| ≠ 1` with the sine, then `S.axisPower ≥ 1` or the spline `S.amp` vanishes
on the cells next to the axis (`AxisCellsVanish`). -/
def AxisAdmissible (M : ℤ) (withSine : Bool) (S : PotScalar) : Prop :=
  (M ≠ 0 → withSine = false → 1 ≤ S.axisPower ∨ AxisCellsVanish S.amp) ∧
    (withSine = true → |M| ≠ 1 → 1 ≤ S.axisPower ∨ AxisCellsVanish S.amp)

def ScalarSmoothAwayFromOrigin : Prop :=
  ∀ (P : ShapeParams) (κ : FieldKey) (M : ℤ) (withSine : Bool) (S : PotScalar) (σ : ℝ),
    IsShapeParams P → IsJetClass 1 1 S.amp → AxisAdmissible M withSine S →
    (∀ y : Space, y ≠ 0 → ContDiffAt ℝ 1 (scalarValue P κ M withSine S σ) y) ∧
    ∀ r R : ℝ, 0 < r → ∃ L : NNReal,
      LipschitzOnWith L (fderiv ℝ (scalarValue P κ M withSine S σ)) {y : Space | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}

def ScalarSmoothNearOrigin : Prop :=
  ∀ (P : ShapeParams) (κ : FieldKey) (M : ℤ) (withSine : Bool) (S : PotScalar) (σ : ℝ),
    IsShapeParams P → IsJetClass 1 1 S.amp → AxisAdmissible M withSine S →
    (∃ z ≤ S.amp.tAxis.depth, 2 ≤ S.lowOrder + z ∧ StartVanishOrder S.amp z) →
    ContDiffAt ℝ 1 (scalarValue P κ M withSine S σ) 0 ∧
    ∃ δ > (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (scalarValue P κ M withSine S σ)) (Metric.closedBall 0 δ)

/-- The proposition that a potential scalar decays at the rate `h` with two derivatives. For valid
shape parameters and a scalar `S` with `IsPotentialScalar 2 h S` and `AxisAdmissible M withSine S`
there is `C` such that the scalar is at most `C/(1 + |y|)^h` and its gradient at most
`C/(1 + |y|)^(h+1)` everywhere. Its second derivative is at most `C/(1 + |y|)^(h+2)` at each time
for almost every `y`. -/
def ScalarDecayOrder (h : ℕ) : Prop :=
  ∀ (P : ShapeParams) (κ : FieldKey) (M : ℤ) (withSine : Bool) (S : PotScalar),
    IsShapeParams P → IsPotentialScalar 2 h S → AxisAdmissible M withSine S → ∃ C : ℝ,
    (∀ σ y, ‖scalarValue P κ M withSine S σ y‖ ≤ C / (1 + ‖y‖) ^ h ∧
      ‖fderiv ℝ (scalarValue P κ M withSine S σ) y‖ ≤ C / (1 + ‖y‖) ^ (h + 1)) ∧
    ∀ σ, ∀ᵐ y, ‖fderiv ℝ (fun x => fderiv ℝ (scalarValue P κ M withSine S σ) x) y‖ ≤ C / (1 + ‖y‖) ^ (h + 2)

/-- The property of a pick, a choice of a potential scalar for each key of the series `F` and each
component. Every scalar of the pick is a potential scalar of orders `2` and `h`
(`IsPotentialScalar 2 h`), and for keys with `label.1 ≠ 0` it has `axisPower ≥ 1` or a spline that
vanishes on the cells next to the axis. -/
structure IsPotentialPick (h : ℕ) (F : PotentialSeries) (pick : PotKeyData → PotComponent → PotScalar) : Prop where
  scalar : ∀ κ ∈ F.keys, ∀ c, IsPotentialScalar 2 h (pick (F.data κ) c)
  axis : ∀ κ ∈ F.keys, κ.label.1 ≠ 0 → ∀ c,
    1 ≤ (pick (F.data κ) c).axisPower ∨ AxisCellsVanish (pick (F.data κ) c).amp

theorem isPotentialPick_theta {F : PotentialSeries} (hF : IsPotentialSeries F) :
    IsPotentialPick 2 F PotKeyData.theta :=
  ⟨hF.theta_scalar, hF.theta_axis⟩

theorem isPotentialPick_phi {F : PotentialSeries} (hF : IsPotentialSeries F) :
    IsPotentialPick 1 F PotKeyData.phi :=
  ⟨hF.phi_scalar, hF.phi_axis⟩

/-- If `IsPotentialPick h F pick`, then for every key `κ` of `F`, every `m` and every component `c`,
the scalar `pick (F.data κ) c` is admissible on the axis. The azimuthal number in `AxisAdmissible`
is `labelAzimuth m κ.label + c.shift`, with the shift `+1`, `-1` or `0`, and the sine flag is
`c.carriesSine`. A pick consists of potential scalars of orders `2` and `h` that, for keys with
`label.1 ≠ 0`, have `axisPower ≥ 1` or a spline that vanishes on the cells next to the axis. -/
theorem axisAdmissible_of_pick {h : ℕ} {F : PotentialSeries} {pick : PotKeyData → PotComponent → PotScalar}
    (hF : IsPotentialPick h F pick) (m : ℕ) {κ : FieldKey} (hκ : κ ∈ F.keys) (c : PotComponent) :
    AxisAdmissible (labelAzimuth m κ.label + c.shift) c.carriesSine (pick (F.data κ) c) := by
  by_cases h0 : κ.label.1 = 0
  · have hz : labelAzimuth m κ.label = 0 := by simp [labelAzimuth, h0]
    rw [hz, zero_add]
    cases c <;> refine ⟨fun hM hw => ?_, fun hw hM => ?_⟩ <;>
      simp_all [PotComponent.shift, PotComponent.carriesSine]
  · exact ⟨fun _ _ => hF.axis κ hκ h0 c, fun _ _ => hF.axis κ hκ h0 c⟩

end PotentialShape

end Breakdown
