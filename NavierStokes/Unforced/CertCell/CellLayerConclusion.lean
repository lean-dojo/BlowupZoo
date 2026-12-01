/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.CertCell.ActuatorPairing
public import NavierStokes.Unforced.CertCell.ActuatorPairingDensity
public import NavierStokes.Unforced.CertCell.ActuatorPairingGradient
public import NavierStokes.Unforced.CertCell.FormNegativeFinite
public import NavierStokes.Unforced.CertCell.Certificate
public import NavierStokes.Unforced.CertCell.CertSlackBound
public import NavierStokes.Unforced.CertCell.CertRealRestriction
public import NavierStokes.Unforced.CertCell.CertCoordinateSlack
public import NavierStokes.Unforced.CertCell.RowSharesInstance
public import NavierStokes.Unforced.CertCell.InstancePairingFormula
public import NavierStokes.Unforced.CertCell.InstancePairingPosDef
public import NavierStokes.Unforced.CertCell.InstanceOrthonormal
public import NavierStokes.Unforced.CertCell.InstanceNormIdentity
public import NavierStokes.Unforced.CertCell.InstanceClassForm
public import NavierStokes.Unforced.CertCell.InstanceMoments
public import NavierStokes.Unforced.CertCell.InstanceMomentUpper
public import NavierStokes.Unforced.CertCell.InstanceMomentLower
public import NavierStokes.Unforced.CertCell.InstanceSmooth
public import NavierStokes.Unforced.CertCell.InstanceDecay
public import NavierStokes.Unforced.CertCell.InstanceSlope
public import NavierStokes.Unforced.CertCell.InstanceRate
public import NavierStokes.Unforced.CertCell.InstanceBasic
public import NavierStokes.Unforced.CertCell.InstanceRegular
public import NavierStokes.Unforced.CertCell.ShapeSupportRadius
public import NavierStokes.Unforced.CertCell.ScalarPlaneMin
public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.InstanceLinkActuators

/-!
# Proofs of the parts on the actuator pairing, the tree certificate and the instance

Three groups of propositions of the cell layer are each proved in several modules, and here we put
each group together. `Breakdown.CertCell.stateEnclosureCertificateNonneg_holds` proves
`Certificate.StateEnclosureCertificateNonneg`: a function with a signed state enclosure certificate
is nonnegative. `Breakdown.CertCell.actuatorPairing_holds` and
`Breakdown.CertCell.instanceParts_holds` give the pairing of an actuator with a multiplier field and
the 15 facts on the instance data. `Breakdown.CertCell.cellLayerParts_of_cell` puts the three
results into `CellLayerParts`.

## Motivation

Three groups of propositions of the cell layer are proved in several modules each: the pairing
of an actuator with the multiplier field, the nonnegativity of a quadratic form with a tree
certificate, and the facts on the instance data (row fields, pairing matrix, weights). This
module puts each group together. It serves the cell layer, which derives the coercive
estimate of an extended certificate from a cell system (question `unforced`).

## The idea

The module contains no analysis of its own. `ActuatorPairingHolds` follows from two lemmas on
the pairing of the multiplier field with a solenoidal test field and with the gradient part
of an actuator. `StateEnclosureCertificateNonneg` follows from the five lemmas on signed
trees: the terminal test, the slack bound of a real node, the real bound of a complex node,
the value of a real restriction, and the slack of a coordinate realification.
`Instance.InstanceParts` is a structure of 15 propositions on the instance, each proved in an
`Instance` module; the moments of the generator pairing come from an upper and a lower half.
Three further theorems compose these parts with the propositions of
`NavierStokes.Unforced.CertCell.TopStatements`; they are not listed.

## Main results

* **all** `Breakdown.CertCell.actuatorPairing_holds`: the proposition `ActuatorPairingHolds`:
  for admissible weights, an actuator `b` with `Instance.ActuatorFacts`, a perturbation and a
  multiplier field `M` of it, `periodPairing b M = multiplierRight w v G H b`.
* **all** `Breakdown.CertCell.stateEnclosureCertificateNonneg_holds`: the proposition
  `Certificate.StateEnclosureCertificateNonneg`: a function with a signed state enclosure
  certificate is nonnegative.
* **all** `Breakdown.CertCell.instanceParts_holds`: the structure `Instance.InstanceParts`.
* **all** `Breakdown.CertCell.generatorPairingMoments_holds`,
  `Breakdown.CertCell.rowsClassForm_holds`: the propositions
  `Instance.GeneratorPairingMoments` and `Instance.RowsClassForm`, two of the parts.

## Relations

The proofs come from `NavierStokes.Unforced.CertCell.ActuatorPairing` and its two companions,
from `Breakdown.CertCell.Certificate.stateEnclosureCertificateNonneg_of_holds`
(`NavierStokes.Unforced.CertCell.CertificateEnclosureStatements`) with the lemmas of
`NavierStokes.Unforced.CertCell.Certificate`, `CertSlackBound`, `CertRealRestriction` and
`CertCoordinateSlack`, and from the `Instance` modules.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` puts the three results into
`Breakdown.CertCell.CellLayerParts`.

## What stays open

Nothing: the three propositions are proved for all data. They are statements about arbitrary
weights, trees and instance data; that the data of a cell system satisfy their hypotheses is
part of the cell hypothesis.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

/-- The pairing of an actuator with a multiplier field of a perturbation is `multiplierRight`. This
is `ActuatorPairingHolds`: for admissible weights, an actuator `b` with `Instance.ActuatorFacts`, a
perturbation and a multiplier field `M` of it, `periodPairing b M = multiplierRight w v G H b`. The
proof is `actuatorPairing_of_solenoidal_and_gradient` applied to
`multiplierField_pairing_of_solenoidal` and `multiplierField_pairing_gradient_part`. -/
theorem actuatorPairing_holds : ActuatorPairingHolds :=
  actuatorPairing_of_solenoidal_and_gradient
    (fun w P h wt Γ W HW _ _ _ _ hw v G H g hv M hM ψ hψ hper hsupp hdiv =>
      multiplierField_pairing_of_solenoidal w P h wt Γ W HW hw v G H g hv M hM ψ hψ hper hsupp hdiv)
    (fun w P h wt Γ W HW _ _ _ _ hw b hb v G H g hv M hM =>
      multiplierField_pairing_gradient_part w P h wt Γ W HW hw b hb v G H g hv M hM)

/-- A function with a signed state enclosure certificate is nonnegative. This is
`Certificate.StateEnclosureCertificateNonneg`: if `IsSignedStateEnclosureCertificate Q C` holds,
then `0 ≤ Q x` for all `x`. The proof is `Certificate.stateEnclosureCertificateNonneg_of_holds`
applied to `Certificate.signedCertificateTerminal`, `Certificate.signedSlackBound`,
`Certificate.complexNodeRealBound`, `Certificate.realRestrictionValue` and
`Certificate.coordinateSlack`. -/
theorem stateEnclosureCertificateNonneg_holds : Certificate.StateEnclosureCertificateNonneg :=
  Certificate.stateEnclosureCertificateNonneg_of_holds Certificate.signedCertificateTerminal
    Certificate.signedSlackBound Certificate.complexNodeRealBound Certificate.realRestrictionValue
    Certificate.coordinateSlack

/-- The pairing of a field with a generator field of the rows is the sum of its upper and lower
moments. This is `Instance.GeneratorPairingMoments`: for row values and a measurable, time periodic
`F` with finite square integral over a period, `periodPairing F (R.generatorField M.box m a) =
R.upperMoment M.box m a F + R.lowerMoment M.box m a F`. The proof is
`Instance.generatorPairingMoments_of_halves` applied to `Instance.generator_upper_pairing` and
`Instance.generator_lower_pairing`. -/
theorem generatorPairingMoments_holds : Instance.GeneratorPairingMoments :=
  Instance.generatorPairingMoments_of_halves
    (fun M R m tauMax hR F hFm hFp hF2 a => Instance.generator_upper_pairing M R m tauMax hR F hFm hFp hF2 a)
    (fun M R m tauMax hR F hFm hFp hF2 a => Instance.generator_lower_pairing M R m tauMax hR F hFm hFp hF2 a)

/-- The squared row norm of a field that commutes with the reflection is a sum over cells and tested
labels. This is `Instance.RowsClassForm`: for row values, `c > 0` and a measurable, time periodic
`F` with finite square integral, `c * rowNorm (R.rowFieldOf M.box m) (R.rowWeightOf c) F ^ 2` is
`4π` times the sum over `K` and `ι ∈ M.tested K` of `R.testWeight K ι` times the form of the inverse
test block matrix at `R.cellMoment M.box m K ι F`. The proof is `Instance.rowsClassForm_of` applied
to the integrability of the modes, `Instance.generatorPairingMatrixFormula`,
`Instance.rowPairingPosDef`, `generatorPairingMoments_holds` and `Instance.rowNormIdentity`. -/
theorem rowsClassForm_holds : Instance.RowsClassForm :=
  Instance.rowsClassForm_of
    (fun F hFm hF2 m κ S hS hSb hS0 c => Instance.labelVel_integrableOn F hFm hF2 m κ S hS hSb hS0 c)
    Instance.generatorPairingMatrixFormula Instance.rowPairingPosDef generatorPairingMoments_holds
    (Instance.rowNormIdentity Instance.generatorPairingMatrixFormula)

/-- The 15 propositions on the instance data hold together, as the structure
`Instance.InstanceParts`. Among them are the formula and the positivity of the pairing matrices, the
orthonormality, the moments and the norm identity of the row fields, and the regularity of the cell
fields. The proof gives each field by its theorem of an `Instance` module, with
`generatorPairingMoments_holds` and `rowsClassForm_holds` for two of them. -/
theorem instanceParts_holds : Instance.InstanceParts where
  pairing_formula := Instance.generatorPairingMatrixFormula
  pairing_posDef := Instance.rowPairingPosDef
  orthonormal := Instance.rowFieldsOrthonormal Instance.cellVecFieldRegular
  moments := generatorPairingMoments_holds
  norm_identity := Instance.rowNormIdentity Instance.generatorPairingMatrixFormula
  class_form := rowsClassForm_holds
  smooth := Instance.scalarSmoothOfJoins
  derivative_decay := Instance.scalarDerivativeDecay Instance.scalarSmoothOfJoins
  slope_bound := Instance.scalarSlopeBoundOfJoins
  rate := Instance.scalarRateOfDecay Instance.scalarSlopeBoundOfJoins
  scalar_basic := Instance.scalarBasicFacts
  step_basic := Instance.stepBasicFacts
  mirror := Instance.mirrorEval
  vec_regular := Instance.cellVecFieldRegular
  mat_regular := Instance.cellMatFieldRegular

end CertCell

end Breakdown
