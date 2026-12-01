/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Induction
import AffineCore.Cascade.Construction.LevelStructureLayer
import AffineCore.Cascade.Proofs.ClassAlgebra

/-!
# Proposition 5.7 (ii): the levels exist and satisfy the induction

Part (ii) of Proposition 5.7 in closed form: under the standing hypotheses and the layer hypotheses,
every level family in the level setting satisfies `StageLevelStructure`, and a level family exists
(`StageLevelsExist`). No threshold is needed (`LevelStructureStatement.proof`).
-/

public section

namespace AffineCore.Cascade

/-- Proposition 5.7 (ii), from Lemma 5.2 (f). With `Nstar = 0`, at every stage `m ≥ 1`, each level
family `Y` with the layer hypotheses satisfies `StageLevelStructure`, and some level family exists.
-/
theorem LevelStructureStatement.proof : LevelStructureStatement := by
  have h52f : ClassAlgebraStatement := ClassAlgebraStatement.proof
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨0, fun N1 k S hStd _ _ m _ K Kmaster L Minv ah bh Sc ↦ ⟨fun Y ↦ ?_, ?_⟩⟩
  · intro hbase hSc hpins hY hLS
    exact AffineCore.Construction.Cascade.LevelStructureFacts.levelStructure_of_layerHyps h52f CRc
      (AffineCore.Construction.Cascade.LayerHypsOfAux.layerHyps_of hStd.skel.valid hbase hSc hpins
        hY hLS) Y hLS
  · intro hbase hSc hpins hY hD
    exact AffineCore.Construction.Cascade.LevelStructureFacts.exists_levelFamily_of_layerHyps
        h52f CRc
      (AffineCore.Construction.Cascade.LayerHypsOfAux.layerHyps_of_dataOK hStd.skel.valid hbase
        hSc hpins hY hD)

end AffineCore.Cascade
