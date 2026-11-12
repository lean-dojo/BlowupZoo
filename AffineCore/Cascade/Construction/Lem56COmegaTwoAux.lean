/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Periodic

public import AffineCore.Cascade.Construction.Lem56COmegaAux

/-!
# The vorticity fluxes at level two

At level two the slow flux `fluxOmega2` vanishes and the fast flux `fluxOmega1` is the `s` mean of
`∂_s Ψ_0 · N D1 cp Ψ_0`, with `Ψ_0` the stream function of the vorticity of level zero.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- The slow flux of level two vanishes. -/
theorem lem_5_6_C_asm_fluxOmega2_two_eq (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (k : Fin 2) : Cascade.fluxOmega2 L Y 2 k = fun _ ↦ 0 := by
  funext x
  fin_cases k
  · simp [lem_5_6_C_asm_fluxOmega2_zero, lem_5_6_C_asm_Zflat_zero, smean_zero]
  · simp [lem_5_6_C_asm_fluxOmega2_one, lem_5_6_C_asm_Zflat_zero, smean_zero]

/-- The fast flux of level two is the `s` mean of `∂_s Ψ_0 · N D1 cp Ψ_0`. -/
theorem lem_5_6_C_asm_fluxOmega1_two_eq (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (x : P3) : Cascade.fluxOmega1 L Y 2 x = smean (fun y ↦
      dd Ltr.s.vec (Cascade.Psi L (Cascade.lvW Y 0)) y
        * (L.N * D1 L.cp (Cascade.Psi L (Cascade.lvW Y 0)) y)) x := by
  rw [lem_5_6_C_asm_fluxOmega1_def]
  simp [Finset.sum_range_succ, lem_5_6_C_asm_Zflat_zero, lem_5_6_C_asm_Zflat_one, smean_zero]
  rfl

end AffineCore.Construction.Cascade.SourceMeans
