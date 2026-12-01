/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.CascIBddUptoAux
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesBddUptoClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesRegClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIParClosed
import AffineCore.Cascade.Proofs.CascadeLemmaISupClosed
import AffineCore.Cascade.Proofs.HattedFrameAtExistsClosed
import AffineCore.Cascade.Proofs.ClassAlgebra
import AffineCore.Cascade.Proofs.LevelExpansion
import AffineCore.Cascade.Proofs.LiftBound
import AffineCore.Cascade.Proofs.LevelBounds
import AffineCore.Cascade.Proofs.LevelStructure
import AffineCore.Skeleton.Proofs.Planar.OwnedOmegaNatural
import AffineCore.Skeleton.Proofs.TwoScale.LaplacianLift

import AffineCore.Cascade.Construction.CascIOwnedRootAux
import AffineCore.Cascade.Framework.DerivedAllOrders
import AffineCore.Cascade.Framework.Planar.SlabNorms
import AffineCore.Cascade.Proofs.AmplitudeDerivBounds
public import AffineCore.Cascade.Proofs.CascadeHypH6AffineOfBelowClosed
import AffineCore.Cascade.Proofs.CascadeLemmaClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIBddClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesBddClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesMeanClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesParClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesSuppClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIGeomClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIMeanClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIRegClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIiClosed
import AffineCore.Cascade.Proofs.CascadeLemmaIiiClosed
import AffineCore.Cascade.Proofs.CascadeLettersInhabited
import AffineCore.Cascade.Proofs.LevelFlatness
import AffineCore.Cascade.Proofs.LayerComposition
import AffineCore.Cascade.Proofs.OrderChoice
import AffineCore.Cascade.Proofs.MasterKIndependent
import AffineCore.Cascade.Proofs.Planar.BogovskiiKernel
import AffineCore.Cascade.Proofs.Planar.RotatedBogovskii
import AffineCore.Cascade.Proofs.Planar.RotatedBogovskiiTime
import AffineCore.Cascade.Proofs.Planar.SobolevMomentBound
import AffineCore.Cascade.Proofs.Planar.CurlAdvection
import AffineCore.Cascade.Proofs.Planar.SmoothExtension
import AffineCore.Cascade.Proofs.Planar.OwnedThetaNatural
import AffineCore.Cascade.Proofs.Planar.SubstForces
import AffineCore.Cascade.Proofs.Planar.SubstSolves
import AffineCore.Cascade.Proofs.Planar.SubstVelocity
import AffineCore.Cascade.Proofs.TwoScale.BracketLift
import AffineCore.Cascade.Proofs.TwoScale.VelocityLift
import AffineCore.Cascade.Proofs.TwoScale.TimeDerivLift
import AffineCore.Cascade.Proofs.TwoScale.PartialDerivLift
import AffineCore.Cascade.Proofs.TwoScale.NestingCore
import AffineCore.Cascade.Proofs.TwoScale.NestingBaseCell

/-!
# Cascade: the layers and the cascade lemma

Each stage adds a layer to the solution: on the core it is a plane wave on the affine background of
the base and the earlier layers, and away from the core it is corrected to an order that grows with
the stage. This step proves the cascade lemma `AffineCore.Cascade.CascadeLemma` for every stage.

## Main results

* `AffineCore.Cascade.CascadeLemmaClosed.proof`: for all letters and constants there are
  nonnegative table coefficients, a sequence `rfrak` and a threshold `N*` such that, under
  `AffineCore.StdHypA`, for a valid cascade letter with `2 ^ 10 C_Θ ^ 2 ≤ c_K` and `N* ≤ N₁`,
  `AffineCore.Cascade.CascadeLemma` holds at every stage: the layer has the regularity, parity,
  support, mean and forces it should (`AffineCore.Cascade.CascadeLemmaI`), it is exact on the core
  (`AffineCore.Cascade.CascadeLemmaIi`), and its forces are at most `N_m ^ (-1/2)` in `C^k` for
  `k ≤ k_m` (`AffineCore.Cascade.CascadeLemmaIii`).
* `AffineCore.Cascade.LevelStructureStatement.proof`: there is a threshold beyond which the levels
  of every layer exist and have their structure at every stage.
* `AffineCore.Cascade.MasterKIndependent.proof`: the master thresholds increase in `k` and dominate
  `1 + CRc k` when `K₀ ≥ 1`.
* `AffineCore.Cascade.OrderChoiceStatement.proof`: the derivative count `k_m`, the largest `k` with
  `K_k ≤ log N_m` and `k ≤ Q_m / 120`, is admissible, increasing and tends to infinity.
* `AffineCore.Cascade.closed`: the four results together.

## How it works

A layer is built level by level with the two-scale expansion of `AffineCore.TwoScale`, whose lifts
turn derivatives, brackets and the Laplacian of the fast variable into operators on the levels
(`AffineCore.TwoScale.PartialDerivLiftStatement.proof`,
`AffineCore.TwoScale.LaplacianLiftStatement.proof`). `AffineCore.Cascade.LevelBoundsStatement.proof`
bounds the levels, `AffineCore.Cascade.LayerCompositionStatement.proof` composes them, and the
curl inverse of `AffineCore.Planar.RotatedBogovskiiStatement.proof`, built on
`AffineCore.Planar.BogovskiiOperatorStatement.proof`, removes the divergence of the forces. The
first part of the cascade lemma is proved clause by clause
(`AffineCore.Cascade.cascadeLemma_i_closed.proof`), the second from the shear of the level zero and
the flatness of the levels (`AffineCore.Cascade.cascadeLemma_ii_closed.proof`), the third by
`AffineCore.Cascade.cascadeLemma_iii_closed.proof`, and `CascadeLemmaClosed.proof` combines them.

## What it takes and what the later steps use

It uses the statements of `AffineCore.Design` and the standing hypotheses of the skeleton.
`AffineCore.Interface` uses the propagator bound and the bounds on the derivatives of the
amplitudes (`AffineCore.Cascade.PropagatorBoundStatement.proof`,
`AffineCore.Cascade.AmplitudeDerivBoundsStatement.proof`), and `AffineCore.Assembly` uses the four
results and the planar results of this step (the curl inverse and the substitution of the layers,
`AffineCore.Planar.SubstForcesStatement.proof`).
-/

public section

namespace AffineCore

/-- The closing result of the cascade step: the cascade lemma at every stage, the structure of the
levels, the monotonicity of the master thresholds and the choice of the derivative counts. -/
theorem Cascade.closed : Cascade.CascadeLemmaClosed ∧ Cascade.LevelStructureStatement ∧
    Cascade.MasterKIndependent ∧ Cascade.OrderChoiceStatement := by
  have levelBounds := Cascade.LevelBoundsStatement.proof
  have cascadeLemmaIForcesReg := Cascade.cascadeLemma_i_forces_reg_closed.proof
  have rotatedBogovskii := Planar.RotatedBogovskiiStatement.proof
  have ownedThetaNatural := Planar.OwnedThetaNaturalStatement.proof
  have ownedOmegaNatural := Planar.OwnedOmegaNaturalStatement.proof
  have layerComposition := Cascade.LayerCompositionStatement.proof
    TwoScale.PartialDerivLiftStatement.proof TwoScale.TimeDerivLiftStatement.proof
    Cascade.ClassAlgebraStatement.proof ownedThetaNatural ownedOmegaNatural
  have levelStructure := Cascade.LevelStructureStatement.proof
  have cascadeLemma := Cascade.CascadeLemmaClosed.proof
    (Cascade.cascadeLemma_i_closed.proof
      (Cascade.cascadeLemma_i_reg_closed.proof Cascade.ClassAlgebraStatement.proof)
      (Cascade.cascadeLemma_i_par_closed.proof Cascade.ClassAlgebraStatement.proof)
      (Cascade.cascadeLemma_i_mean_closed.proof Cascade.ClassAlgebraStatement.proof)
      Cascade.cascadeLemma_i_geom_closed.proof Cascade.cascadeLemma_i_sup_closed.proof
      (Construction.Cascade.CascIBddUptoAux.casc_i_bdd_upto_of levelBounds
        Cascade.LiftBoundStatement.proof Cascade.HattedFrameAtExistsClosed.proof)
      (Cascade.cascadeLemma_i_bdd_closed.proof Cascade.ClassAlgebraStatement.proof
        Cascade.HattedFrameAtExistsClosed.proof)
      (Cascade.cascadeLemma_i_forces_closed.proof cascadeLemmaIForcesReg
        Cascade.cascadeLemma_i_forces_supp_closed.proof
        (Cascade.cascadeLemma_i_forces_par_closed.proof rotatedBogovskii layerComposition
          cascadeLemmaIForcesReg)
        (Cascade.cascadeLemma_i_forces_mean_closed.proof layerComposition)
        (Cascade.cascadeLemma_i_forces_bdd_upto_closed.proof Cascade.LevelExpansionStatement.proof
          levelBounds Cascade.LiftBoundStatement.proof Cascade.HattedFrameAtExistsClosed.proof)
        (Cascade.cascadeLemma_i_forces_bdd_closed.proof Cascade.LevelExpansionStatement.proof
          Cascade.ClassAlgebraStatement.proof Cascade.HattedFrameAtExistsClosed.proof))
      (Construction.Cascade.CascIOwnedRootAux.casc_i_own_r_root levelBounds ownedThetaNatural
        ownedOmegaNatural TwoScale.LaplacianLiftStatement.proof))
    Cascade.cascadeLemma_ii_closed.proof Cascade.cascadeLemma_iii_closed.proof
  exact ⟨cascadeLemma, levelStructure, Cascade.MasterKIndependent.proof,
    Cascade.OrderChoiceStatement.proof⟩

end AffineCore
