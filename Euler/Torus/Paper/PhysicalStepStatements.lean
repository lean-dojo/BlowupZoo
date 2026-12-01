/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperPhysicalStepStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.ActivationPrimaryJetBounds
public import Euler.Torus.Launch.LaterWavePrimaryPressureBound
public import Euler.Torus.Paper.ApproximateSolution
public import Euler.Torus.Paper.FlowBounds
public import Euler.Torus.Paper.ParentCoefficientStatements
public import Euler.Torus.Paper.PhysicalCutoff

/-!
# The paper-facing statements for one step of Section 5: an index

## Motivation

Which Lean declarations restate Proposition 5.1, Lemmas 5.7 to 5.10 and Proposition 5.11 of the
paper? These results (Subsections 5.2, 5.6 and 5.7, in the numbering of the frozen manuscript)
describe one step of the construction in Eulerian variables: the coefficients of the parent,
the reading of profiles on the graph of the phase, the approximate solution with its residual,
its pressure and its flow, and the cutoff in frequency. Each of them is covered by several
declarations in several modules. This module gathers those modules by import and records the
correspondence, result by result.

## The idea

The module declares nothing. A numbered result of the paper is often split in Lean: an
identity and each estimate are separate theorems, and an estimate may take as a hypothesis the
bounds that another theorem proves. The list below names, for each result, the declarations
that together give it, and says which are statements in the form of the paper and which are
working estimates of the folders `Hierarchy` and `Launch`. The physical graph and cutoff
statements are stated for an expansion whose levels have the bounds of Theorem 5.6. One theorem
proves Lemmas 5.8 to 5.10 together from the hypotheses of Subsection 5.1, for an arbitrary
smooth switch; it is in `Euler.Torus.Paper.PhysicalLaterStep`.

## Main results

None of these is declared here; the first name of each item is the statement to read.

* **family** Proposition 5.1: `TorusEuler.paperProposition51_parentCoefficients` (the bounds
  for the six coefficients), `TorusEuler.ParentLabelJetBound.weighted_sum_le` (their norms with
  the weight of the radius), `TorusEuler.paperProposition51_parentComposition` and
  `TorusEuler.paperProposition51_weightedComposition` (compositions with the flow), in
  `Euler.Torus.Paper.ParentCoefficientStatements`.
* **family** Lemma 5.7: `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphWeighted` (the
  weighted bounds (5.44) and (5.45)),
  `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphUnweighted` (weight one on `[0, T]`),
  `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphMeanWeighted` and
  `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphMean` (profiles without phase), and
  `TorusEuler.paperLemma57_periodicGraphFromCell` (the periodic extension from the cell), in
  `Euler.Torus.Paper.GraphReadout`.
* **family** Lemma 5.8:
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_approximateEquation`
  (the equation (5.46)) and
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_oscillationHolder`
  (the first bound of (5.48)), in `Euler.Torus.Paper.ApproximateSolution`. The sup bound (5.47),
  the bound for the mean and the bound for the residual are the working estimates
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.oscillation_sup_of_actualLevels`,
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.meanCorrection_holder_of_actualLevels`
  and
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.residual_holder_of_actualLaterGraph`
  (`Euler.Torus.Hierarchy.PhysicalVelocityBounds`), and
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.exists_parent_activationPrimary_phaseJetBound`
  (`Euler.Torus.Launch.ActivationPrimaryJetBounds`) bounds the switching term for the same seed.
* **family** Lemma 5.9:
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_pressureCenter`
  (the Hessian bound (5.49) and the gradient at the origin (5.50), from the bounds for the three
  parts of the pressure),
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_higherMeanHessians`
  (the higher oscillatory pressures and the mean pressure) and
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_leadingSeedReadout`
  (the rank-one gradient of the leading wave at the origin), in
  `Euler.Torus.Paper.ApproximateSolution`; `TorusEuler.exists_parent_leading_pressure_hessian_bound`
  (`Euler.Torus.Launch.LaterWavePrimaryPressureBound`) is the bound from above for the Hessian of
  the leading pressure.
* **family** Lemma 5.10:
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma510_flowBounds`, for
  every smooth divergence-free perturbation with the size of the lemma, in
  `Euler.Torus.Paper.FlowBounds`.
* **all** Proposition 5.11: `TorusEuler.paperProposition511_physicalCutoff`, with the uniqueness
  of the pressure `TorusEuler.periodicPoissonPressure_unique` (a **lemma**), in
  `Euler.Torus.Paper.PhysicalCutoff`.

## Relations

The module imports `Euler.Torus.Paper.ApproximateSolution`, `Euler.Torus.Paper.FlowBounds`,
`Euler.Torus.Paper.ParentCoefficientStatements`, `Euler.Torus.Paper.PhysicalCutoff`,
`Euler.Torus.Launch.ActivationPrimaryJetBounds` and
`Euler.Torus.Launch.LaterWavePrimaryPressureBound`, and through the first of them
`Euler.Torus.Paper.GraphReadout` and `Euler.Torus.Hierarchy.PhysicalVelocityBounds`.
`Euler.Torus.Paper.PhysicalApproximationBounds` imports this module, and through that module
`Euler.Torus.Paper.PhysicalLaterStep`, whose theorem
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`
combines the statements above. The authors' ledger of the paper gives the same correspondence,
with the hypotheses of each row. Neither main theorem uses the statements in the form of the
paper.

## What stays open

Being an index, the module proves nothing, and the correspondence that it records is checked
by reading the statements, not by Lean. Several of the listed theorems take as hypotheses the
level bounds of Theorem 5.6 and the bounds for the parent of Proposition 5.1; they are joined
only in `Euler.Torus.Paper.PhysicalLaterStep`. Proposition 5.11 is stated for any smooth,
periodic, odd, divergence-free velocity with a pressure, with the bound of Lemma 5.9 as a
hypothesis.
-/

@[expose] public section

