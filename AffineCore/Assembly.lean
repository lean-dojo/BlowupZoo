/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Assembly.Proofs.TemperatureBounded
import AffineCore.Assembly.Proofs.XClassSubLipschitzClass
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Cascade.Proofs.Planar.SubstPressure

import AffineCore.Assembly.Proofs.AssembledDataClass
import AffineCore.Assembly.Proofs.AssembledSolution
import AffineCore.Assembly.Proofs.AssemblyFacts
import AffineCore.Assembly.Proofs.BaseRigidRotation
import AffineCore.Assembly.Proofs.BaseTemperatureForce
import AffineCore.Assembly.Proofs.BaseVorticityVelocityForces
import AffineCore.Assembly.Proofs.Blowup
import AffineCore.Assembly.Proofs.BlowupReadout
import AffineCore.Assembly.Proofs.CascadeFactsClosed
import AffineCore.Assembly.Proofs.ClassicalInXClass
import AffineCore.Assembly.Proofs.Fields.IsAssembledInhabitedClosed
import AffineCore.Assembly.Proofs.ForceNormBounds
import AffineCore.Assembly.Proofs.ForcesAdmissible
import AffineCore.Assembly.Proofs.LipschitzClassBelow
import AffineCore.Assembly.Proofs.ReadoutInitialClosed
public import AffineCore.Assembly.Proofs.StaircaseBlowupOfXClass
import AffineCore.Assembly.Proofs.XClassBlowupOfParts
import AffineCore.Assembly.Proofs.XClassUniqueness
import AffineCore.Cascade.Proofs.Planar.RotatedBogovskii
import AffineCore.Cascade.Proofs.Planar.RotatedBogovskiiTime
import AffineCore.Cascade.Proofs.Planar.SubstForces
import AffineCore.Cascade.Proofs.Planar.SubstSolves
import AffineCore.Cascade.Proofs.Planar.SubstVelocity

/-!
# Assembly: the solution of Theorem 1 from the steps

The solution is the base flow plus the sum of the layers, with the forces read off from the
equations. This step proves that it is a classical solution of the forced Boussinesq system with
the required data, support and smooth forces, that its temperature gradient blows up, and that it
is unique in the class `AffineCore.Assembly.InXClass`.

## Main results

* `AffineCore.Assembly.xClassBlowupStatement_of_steps`: `AffineCore.Assembly.XClassBlowupStatement`
  (the conclusion of `AffineCore.StaircaseBlowupStatement` together with uniqueness in `InXClass`)
  from the closing results of the five earlier steps.
* `AffineCore.Assembly.StaircaseBlowupOfXClassStatement.proof`: `XClassBlowupStatement` implies
  `AffineCore.StaircaseBlowupStatement`.
* `AffineCore.BlowupStatement.proof`: `AffineCore.StaircaseBlowupStatement` implies
  `AffineCore.BlowupStatement`, Theorem 1 without the staircase.

## How it works

The base temperature is swapped for a profile that is linear near the origin
(`AffineCore.Assembly.BaseProfileSwapStatement`), and the base velocity is a rigid rotation on a
small core. `AffineCore.Assembly.CascadeFactsClosed.proof` gives the facts of the cascade for every
layer by induction over the layers, and the substitution of the layers into the equations
(`AffineCore.Planar.SubstForcesStatement.proof`, `AffineCore.Planar.SubstSolvesStatement.proof`)
gives their forces. From these, `AffineCore.Assembly.AssemblyFactsStatement.proof` shows that the
assembled fields form a classical solution with admissible forces,
`AffineCore.Assembly.AssembledDataClassStatement.proof` gives its data and its class, and
`AffineCore.Assembly.BlowupReadoutStatement.proof` reads off the blowup from the bounded
temperature, the lower bound on the gradient and the unbounded vorticity.
`AffineCore.Assembly.XClassUniquenessStatement.proof` gives uniqueness, and
`AffineCore.Assembly.XClassBlowupOfPartsStatement.proof` combines the twenty parts, choosing each
constant after the ones it depends on.

## What it takes

It takes as hypotheses the twelve results of the earlier steps that `AffineCore.Outline` passes to
it: `DesignParams.DesignForInhabited`, `ProfileBounds.HoldsInhabited`, `StageAnalysis.Statement`,
`TimeRegularity.LettersForInhabited`, `TimeRegularity.Statement`, `Cascade.CascadeLemmaClosed`,
`Cascade.LevelStructureStatement`, `Cascade.MasterKIndependent`, `Cascade.OrderChoiceStatement`,
`Interface.DeliveredHypsStatement`, `Interface.ThresholdExists` and `Interface.OrderOfChoice`. The
parts of the assembly are their `.proof` theorems, and the curl inverse and the substitution of the
layers of `AffineCore.Cascade` are used directly.
-/

public section

namespace AffineCore

/-- `Assembly.XClassBlowupStatement`, Theorem 1 with uniqueness in the class `InXClass`, from the
closing results of the five earlier steps: the assembly
`Assembly.XClassBlowupOfPartsStatement.proof` applied to them and to the parts of the assembly, each
its `.proof` theorem applied to the leaves it needs. -/
theorem Assembly.xClassBlowupStatement_of_steps (hDesign : DesignParams.DesignForInhabited)
    (hProfiles : ProfileBounds.HoldsInhabited) (hS : StageAnalysis.Statement)
    (hLet : TimeRegularity.LettersForInhabited) (hA : TimeRegularity.Statement)
    (hCascade : Cascade.CascadeLemmaClosed) (hLevels : Cascade.LevelStructureStatement)
    (hMaster : Cascade.MasterKIndependent) (hOrderChoice : Cascade.OrderChoiceStatement)
    (hDelivered : Interface.DeliveredHypsStatement) (hThreshold : Interface.ThresholdExists)
    (hOrder : Interface.OrderOfChoice) : Assembly.XClassBlowupStatement := by
  have rotatedBogovskii := Planar.RotatedBogovskiiStatement.proof
  have rotatedBogovskiiTime := Planar.RotatedBogovskiiTimeStatement.proof
  have cascadeFacts := Assembly.CascadeFactsClosed.proof
  have substForces := Planar.SubstForcesStatement.proof rotatedBogovskii rotatedBogovskiiTime
  have substPressure := Planar.SubstPressureStatement.proof Planar.SubstVelocityStatement.proof
    substForces
  have substNormBounds := Planar.SubstNormBoundsStatement.proof rotatedBogovskiiTime substForces
    substPressure
  have baseVorticityVelocityForces := Assembly.BaseVorticityVelocityForcesStatement.proof
    substForces substNormBounds
  have substSolves := Planar.SubstSolvesStatement.proof substForces substPressure
  have assembledSolution := Assembly.AssembledSolutionStatement.proof cascadeFacts substForces
    substPressure substSolves
  have forceSplitting := Assembly.ForceSplittingStatement.proof cascadeFacts substForces
    substNormBounds
  have forceNormBounds := Assembly.ForceNormBoundsStatement.proof forceSplitting cascadeFacts
    rotatedBogovskii
  have assemblyFacts := Assembly.AssemblyFactsStatement.proof assembledSolution forceSplitting
    forceNormBounds
    (Assembly.ForcesAdmissibleStatement.proof substForces assembledSolution forceNormBounds)
  have lipschitzClassBelow := Assembly.LipschitzClassBelowStatement.proof assembledSolution
    substForces
  have assembledDataClass := Assembly.AssembledDataClassStatement.proof substForces substPressure
    substSolves baseVorticityVelocityForces assembledSolution lipschitzClassBelow cascadeFacts
  have blowupReadout := Assembly.BlowupReadoutStatement.proof
    (Assembly.TemperatureBoundedStatement.proof cascadeFacts)
    (Assembly.GradientBlowupStatement.proof assembledDataClass)
    (Assembly.VorticityBlowupStatement.proof assembledDataClass)
  have xClassUniqueness := Assembly.XClassUniquenessStatement.proof
    Assembly.XClassSubLipschitzClass.proof
  exact Assembly.XClassBlowupOfPartsStatement.proof hS hLet hA hCascade hLevels hMaster
    hOrderChoice hDelivered hThreshold hOrder hDesign hProfiles
    Fields.IsAssembledInhabitedClosed.proof assemblyFacts assembledDataClass lipschitzClassBelow
    (Assembly.ReadoutInitialClosed.proof assembledDataClass) blowupReadout
    Assembly.ClassicalInXClassStatement.proof xClassUniqueness

end AffineCore
