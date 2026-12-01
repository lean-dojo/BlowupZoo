/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveAssembly
public import NavierStokes.Unforced.Cert.ExtendedCoerciveZeroFlow
public import NavierStokes.Unforced.Cert.ExtendedCoerciveSecondDerivSymm
public import NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity
public import NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensity
public import NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveTorus
public import NavierStokes.Unforced.Cert.CoerciveSquareSum
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveSolenoidal
public import NavierStokes.Unforced.Cert.CoerciveTestDensityProof
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveSmoothIsPerturbation
public import NavierStokes.Unforced.Cert.CoerciveSmoothCurlWeight
public import NavierStokes.Unforced.Cert.CoerciveSmoothBase
public import NavierStokes.Unforced.Cert.CoercivePieceField
public import NavierStokes.Unforced.Cert.CoerciveSmoothApprox
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceMu
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage
public import NavierStokes.Unforced.Cert.CoerciveSmoothSumSecondPartialsPairing

/-!
# The coercive clause of an extended certificate from piece weights: the proofs put together

The steps that reduce the coercive clause of an extended certificate to conditions on weights are
proved in separate modules, and here the proofs are fed into each other.
`Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData_proved` gives `ExtendedCoerciveClause d`
from admissible piece weights (`IsAdmissibleWeak`), `RowRestClause d m hs HW c t` and two
inequalities between constants. On the way,
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` proves the density inequality for the
multiplier field with no proposition left as a hypothesis. `NavierStokes.Unforced.Solution` and
`NavierStokes.Unforced.CertCell.TopStatements` use the first theorem.

## Motivation

An extended certificate asks for a coercive estimate for every perturbation of the equations
linearized at a model profile, and that profile has only a weak second derivative. This module
closes the chain of statements that reduces the estimate to conditions on weights (question
`unforced`). It is the end of the coercive theorems for the extended certificate, and the cell
layer starts from it.

## The idea

The folder states each step of the argument as a proposition and proves it in a module of its
own, with the other steps as hypotheses. Here the proofs are fed into each other. First four
facts about the Fourier modes in time and in the angle about the axis are closed: the sum of
the squares of the modes, the modes of weak derivatives, the modes under a rotation, and the
solenoidal part of a field. Then the density inequality for a model with a weak second
derivative follows from the energy identity, the base density, the splitting of the pairing,
the estimates for the vorticity part and the velocity part of the multiplier, the existence of
the multiplier field, the smooth approximation of a perturbation, the passage to the limit and
the absorption step. The last theorem adds the rest inequality `RowRestClause` and two
inequalities between constants, and gives the coercive clause.

## Main results

* **all** `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData_proved`: let `d` be the
  data of an extended certificate with nonnegative radii, weight function at most `weightMax`,
  and measurable periodic actuators whose squared norms add up to at most `actuatorBound²`.
  Assume that for every parameter `q` of `d.params` the model `d.model q` has a weak second
  derivative `HW q` (`IsWeakSecondDerivState`) and the piece weights `m q` are admissible
  (`IsAdmissibleWeak`) with the constants `c`, `cμ`; that `RowRestClause d m hs HW c t` holds
  with `t ≥ 0`; and that `√((1 + epsSup + epsGradSup/√weight)²/c + ratio/cμ)/√c ≤ coerciveL2`
  and `√(t/c) ≤ coercivePin`. Then `ExtendedCoerciveClause d` holds.
* **all** `Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof`: the proposition
  `PieceMultiplierDensityWeakHolds`. For admissible piece weights and a model with a weak
  second derivative, every perturbation with right side `F` has a multiplier field `M` of
  controlled norm such that the multiplier gap is at least the integral of the density. The
  inequality is written between integrals of nonnegative functions.
* **all** `Breakdown.CoerciveWeak.modeSquareSumHolds_closed`: the proposition
  `Coercive.ModeSquareSumHolds`. The squared norm over a period of a periodic square integrable
  field, gradient field or second derivative field is the sum of the squared norms of its
  modes, and the pairing of two fields is the sum of the pairings of their modes.
* **all** `Breakdown.CoerciveWeak.modeDerivativeHolds_closed`: the proposition
  `Coercive.ModeDerivativeHolds`. For a perturbation, the modes of the gradient are weak
  gradients of the modes of the velocity, the same holds one order higher, and the modes of the
  gradient have zero trace.
* **all** `Breakdown.CoerciveWeak.modeRotationHolds_closed`: the proposition
  `Coercive.ModeRotationHolds`. A rotation by `ψ` about the axis multiplies the mode `ι` of a
  perturbation by `e^{i ι₂ ψ}` and rotates its components.
* **all** `Breakdown.CoerciveWeak.solenoidalModeHolds_closed`: the proposition
  `Coercive.SolenoidalModeHolds`. Every periodic square integrable field has a solenoidal part.
  It is unique almost everywhere, its norm is at most the norm of the field, and it commutes
  with time shifts and rotations.

## Relations

The module uses `Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_of_nodes` and
`Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceDataHolds` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveAssembly`, and the proofs of the nodes, among them
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMu`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensity` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`. The first two theorems are
the headline theorems `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData` and
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeak` of `NavierStokes.Unforced.Solution`. The
cell layer uses them in `NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, and the four mode facts in
`NavierStokes.Unforced.CertCell.TailSquareModes`, `NavierStokes.Unforced.CertCell.TailRayModes`
and `NavierStokes.Unforced.CertCell.ActuatorPairingGradient`.

## What stays open

The theorem does not give the coercive estimate by itself. It assumes the rest inequality
`RowRestClause`, which still quantifies over all perturbations, and the admissibility of the
weights. Only the cell layer derives `RowRestClause`, from the conditions of a cell system.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

open PieceWeights

/-- The proposition `Coercive.ModeSquareSumHolds`. The squared norm over a period of a periodic
square integrable field, gradient field or second derivative field is the sum of the squared norms
of its modes, and the pairing of two fields is the sum of the pairings of their modes. -/
theorem modeSquareSumHolds_closed : Coercive.ModeSquareSumHolds :=
  Coercive.modeSquareSumHolds_of Coercive.torusSquareSumHolds_proof Coercive.axialRotationHolds_proof

/-- The proposition `Coercive.ModeDerivativeHolds`. For a perturbation, at almost every time the
modes of the gradient are weak gradients of the modes of the velocity, and the modes of the second
derivative are weak gradients of the modes of the gradient. The modes of the gradient have zero
trace almost everywhere. -/
theorem modeDerivativeHolds_closed : Coercive.ModeDerivativeHolds :=
  Coercive.modeDerivativeHolds_of Coercive.axialRotationHolds_proof
    Coercive.perturbationLocalIntegrabilityHolds_proof

/-- The proposition `Coercive.ModeRotationHolds`. A rotation by `ψ` about the axis multiplies the
mode `ι` of the velocity and of the gradient of a perturbation by `e^{i ι₂ ψ}` and rotates its
components, almost everywhere in `(σ, y)`. -/
theorem modeRotationHolds_closed : Coercive.ModeRotationHolds :=
  Coercive.modeRotationHolds_of Coercive.axialRotationHolds_proof
    Coercive.perturbationLocalIntegrabilityHolds_proof

/-- Every periodic square integrable field has a solenoidal part, unique almost everywhere. This is
`Coercive.SolenoidalModeHolds`: the part `Q` of `F` also has `periodNorm Q ≤ periodNorm F`, and it
commutes with time shifts and with rotations about the axis. The proof is
`Coercive.solenoidalModeHolds_of` applied to `Coercive.axialRotationHolds_proof` and
`Coercive.gradSolenoidalDensityHolds_proof`. -/
theorem solenoidalModeHolds_closed : Coercive.SolenoidalModeHolds :=
  Coercive.solenoidalModeHolds_of Coercive.axialRotationHolds_proof Coercive.gradSolenoidalDensityHolds_proof

/-- The inequality for the multiplier: the multiplier gap is at least the integral of the density.
This is `PieceMultiplierDensityWeakHolds`: for admissible piece weights and a model with a weak
second derivative, every perturbation with right side `F` has a multiplier field `M` of controlled
norm for which the inequality holds, written between integrals of nonnegative functions. The proof
is `pieceMultiplierDensityWeakHolds_of_nodes` applied to the proofs of its sixteen hypotheses, from
the four facts on modes to `pieceAbsorbStepWeakHolds_of`. -/
theorem pieceMultiplierDensityWeakHolds_proof : PieceMultiplierDensityWeakHolds :=
  pieceMultiplierDensityWeakHolds_of_nodes modeSquareSumHolds_closed modeDerivativeHolds_closed
    modeRotationHolds_closed solenoidalModeHolds_closed
    Coercive.smoothPerturbationIsPerturbationHolds_proof
    (energyIdentitySmoothWeak_of_symmetric weakSecondDerivSymmetricHolds_proof)
    (Coercive.baseDensitySmoothHolds_of modeSquareSumHolds_closed Coercive.curlWeightIdentityDecayHolds_proof)
    (piecePairingSplitSmoothWeakHolds_of modeSquareSumHolds_closed solenoidalModeHolds_closed)
    (pieceEpsEstimateSmoothWeakHolds_of modeSquareSumHolds_closed modeDerivativeHolds_closed modeRotationHolds_closed
      Coercive.smoothPerturbationIsPerturbationHolds_proof Coercive.weightedSumSecondPartialsPairingHolds_proof)
    (pieceMuEstimateSmoothWeakHolds_of modeSquareSumHolds_closed modeDerivativeHolds_closed modeRotationHolds_closed
      solenoidalModeHolds_closed Coercive.smoothPerturbationIsPerturbationHolds_proof
      Coercive.weightedSumSecondPartialsPairingHolds_proof)
    (pieceDensitySmoothWeakHolds_of modeSquareSumHolds_closed)
    (Coercive.pieceFieldExistsHolds_of modeSquareSumHolds_closed modeDerivativeHolds_closed
      modeRotationHolds_closed)
    zeroFlowAdmissibleHolds_proof
    Coercive.smoothApproximationHolds_proof
    pieceDensityPassageWeakHolds_of
    (pieceAbsorbStepWeakHolds_of modeSquareSumHolds_closed Coercive.perturbationSecondDerivBoundHolds_proof
      Coercive.perturbationLocalSquareIntegrabilityHolds_proof)

section Extended

variable {k : ℕ}

/-- Admissible piece weights and the rest inequality `RowRestClause` give the coercive clause. Let
`d` have nonnegative radii, a bounded weight and measurable periodic actuators of total squared norm
at most `d.actuatorBound ^ 2`, let each model `d.model q` have a weak second derivative `HW q`, and
let the weights `m q` satisfy `IsAdmissibleWeak` with common constants `c`, `cμ`; if
`RowRestClause d m hs HW c t` holds with `0 ≤ t`, `√((1 + epsSup + epsGradSup/√d.weight)²/c +
ratio/cμ)/√c ≤ d.coerciveL2` and `√(t/c) ≤ d.coercivePin`, then `ExtendedCoerciveClause d` holds.
The proof is `extendedCoerciveClause_of_pieceDataHolds` applied to
`pieceMultiplierDensityWeakHolds_proof`. -/
theorem extendedCoerciveClause_of_pieceData_proved {d : ExtendedCertificateData k}
    (hrad : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j)
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hnorm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (d.actuatorBound ^ 2))
    (HW : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : (Fin k → ℝ) → ℝ)
    (hmodel : ∀ q ∈ d.params, IsWeakSecondDerivState (d.model q) (HW q) (D q))
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t epsSup epsGradSup ratio : ℝ}
    (hc : ∀ q ∈ d.params, (m q).c = c) (hcμ : ∀ q ∈ d.params, (m q).cμ = cμ) (ht : 0 ≤ t)
    (hm : ∀ q ∈ d.params, IsAdmissibleWeak (m q) (d.period q) (hs q) d.weightFn (d.model q) (HW q)
      d.weight epsSup epsGradSup ratio)
    (hrest : RowRestClause d m hs HW c t)
    (hL2 : Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)
      / Real.sqrt c ≤ d.coerciveL2)
    (hPin : Real.sqrt (t / c) ≤ d.coercivePin) :
    ExtendedCoerciveClause d :=
  extendedCoerciveClause_of_pieceDataHolds pieceMultiplierDensityWeakHolds_proof hrad hwup hactm hactp hnorm
    HW D hmodel m hs hc hcμ ht hm hrest hL2 hPin

end Extended

end CoerciveWeak

end Breakdown
