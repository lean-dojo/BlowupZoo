/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Residual.LowerSteps.Part02
import HolderConstants.Residual.LowerSteps.Part04
import HolderConstants.Residual.LowerSteps.Part06
import HolderConstants.Residual.LowerSteps.Part08
import HolderConstants.Residual.LowerSteps.Part10
import HolderConstants.Residual.LowerSteps.Part12
import HolderConstants.Residual.Table

/-!
# The lower table of `v_x` in the kernel

## Main results

* `isShearLowerTable_residualTable`: the table `residualTable` bounds the lower cost
  `S_low(10, A)` of the estimate of `v_x` (Part I, Lemma 3.4) on each of its entries: near the
  axis by PDEAtlas's bound `6 π √u`, above `1/16` by the lower costs of its slabs, which the kernel
  checks one step of their walks a theorem in `HolderConstants.Residual.LowerSteps`.
-/

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- **The lower table of `v_x`.** -/
theorem isShearLowerTable_residualTable : IsShearLowerTable residualTable :=
  isShearLowerTable_of_slabs (by decide +kernel)
    (List.forall_iff_forall_mem.1
      ⟨residualLower0_slab, residualLower1_slab, residualLower2_slab, residualLower3_slab,
        residualLower4_slab, residualLower5_slab, residualLower6_slab, residualLower7_slab,
        residualLower8_slab, residualLower9_slab, residualLower10_slab, residualLower11_slab,
        residualLower12_slab, residualLower13_slab, residualLower14_slab, residualLower15_slab,
        residualLower16_slab, residualLower17_slab, residualLower18_slab, residualLower19_slab,
        residualLower20_slab, residualLower21_slab, residualLower22_slab, residualLower23_slab,
        residualLower24_slab, residualLower25_slab, residualLower26_slab, residualLower27_slab,
        residualLower28_slab, residualLower29_slab, residualLower30_slab, residualLower31_slab,
        residualLower32_slab, residualLower33_slab, residualLower34_slab, residualLower35_slab,
        residualLower36_slab, residualLower37_slab, residualLower38_slab, residualLower39_slab,
        residualLower40_slab, residualLower41_slab, residualLower42_slab, residualLower43_slab,
        residualLower44_slab, residualLower45_slab, residualLower46_slab, residualLower47_slab,
        residualLower48_slab, residualLower49_slab, residualLower50_slab, residualLower51_slab,
        residualLower52_slab, residualLower53_slab, residualLower54_slab, residualLower55_slab,
        residualLower56_slab, residualLower57_slab, residualLower58_slab, residualLower59_slab,
        residualLower60_slab, residualLower61_slab, residualLower62_slab, residualLower63_slab,
        residualLower64_slab, residualLower65_slab, residualLower66_slab, residualLower67_slab,
        residualLower68_slab, residualLower69_slab, residualLower70_slab, residualLower71_slab,
        residualLower72_slab, residualLower73_slab, residualLower74_slab, residualLower75_slab,
        residualLower76_slab, residualLower77_slab, residualLower78_slab, residualLower79_slab,
        residualLower80_slab, residualLower81_slab, residualLower82_slab, residualLower83_slab,
        residualLower84_slab, residualLower85_slab⟩)
    (List.forall_iff_forall_mem.1 residualLower86_slab)

end HolderConstants
