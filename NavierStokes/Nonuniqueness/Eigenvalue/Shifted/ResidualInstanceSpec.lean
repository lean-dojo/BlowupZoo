/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstance

/-!
# The field series of the residual kernel of a family

At a node `j` whose coefficient sums pass (`coefsOK`), every field series of the residual
kernel with the data rows of a family meets `SeriesSpec` (`seriesSpec`): the pass groups of the
route (`Determinant.fieldProgram_shape`), the field families of the route
(`Determinant.residualKernel_famSpec`) and first-stage values of the data rows of the family at
most `302 · 2^117` (`ResidualKernel.natAbs_stageVal_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant

set_option linter.missingDocs true

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-- **The field series** of the kernel of a family at a node `j` whose coefficient sums pass. -/
theorem seriesSpec {j : ℕ} (h : residualKernel.coefsOK j = true) {a p : ℕ} (ha : a < 25)
    (hp : p < 16) : residualKernel.SeriesSpec (fun v ↦ ℛ.kernel.stage1 v j) a j p := by
  obtain ⟨hlen, hg⟩ := fieldProgram_shape j hp
  refine ⟨hlen, coefTotal_le_of_coefsOK h hp, fun g hgm ↦ (hg g hgm).2.2,
    fun g hgm ↦ residualKernel_famSpec (hg g hgm).1,
    fun g hgm ↦ ⟨(hg g hgm).2.1, coefAbsSum_le_of_coefsOK h hp hgm, fun l hl c hc ↦ ?_⟩⟩
  have hv := (hg g hgm).2.1 c hc
  exact ℛ.kernel.natAbs_stageVal_le ℛ.paramSpec hv
    (ℛ.dataSpec (by have := ResidualKernel.vSrc_lt hv; omega)) residualKernel_nrows_le j ha hl

end NavierStokes.Nonuniqueness.Shifted
