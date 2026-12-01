/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAux.OldStrainMains

/-!
# Lemma 4.13 (a), the angles of the older layers, on the kick family

We prove `OldStrainAnglesStatement`, part (a) of Lemma 4.13 on every member of the kick family of
every stage `m ≥ 2`. The layer frequencies are nonzero, so the stage field has unique solutions, and
the solvability facts of `NoDefaultRuns` make the family trajectory with kick `λ` a solution up to
`t_b`. `oldStrainAngles_familyReadout` turns this into the bounds on the tilts, the polar angles and
`ψ`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace StageAnalysis

open Skeleton.StageAux.OldStrainMains Skeleton.StageAux in
/-- Under the standing hypotheses, at every stage `m ≥ 2`, for every kick `λ ∈ [0, λmax]` and every
bootstrap time `t'`, the family readout satisfies part (a) of Lemma 4.13: the tilts between older
layers lie in their windows proportional to `s_{i+1}`, the older polar angles are negative and
bounded by `3 Cϑ s_{j+1}`, and `ψ` stays within `1 ± ε` of `s*`. -/
theorem OldStrainAnglesStatement.proof : OldStrainAnglesStatement := by
  intro W L P ε εs N1 k hW _ hD hP _ _ hεle hεs hSm _ hsched m hND lam hlam t'
  rcases Nat.lt_or_ge m 1 with hm0 | hm1
  · intro hm2; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases Nat.lt_or_ge n 1 with hn0 | hn1
  · intro hm2; omega
  intro hm2 hJ hH hB
  have hHs := hH.1
  have hclock : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    refine ⟨hHs.sigma_zero, fun j hj hjn ↦ ⟨hHs.sigma_pos j (by omega), ?_⟩⟩
    exact hHs.clock_all j hj (by omega)
  obtain ⟨_, _, hS3, _, hS5, _⟩ := hsched (n + 1) hclock
  have hN : ∀ i : Fin (n + 1),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.Nlay i ≠ 0 := by
    intro i
    rw [ReadoutAlong.stageSetup_P_Nlay]
    have hL := (hS5.1 (i.val + 1) (by omega) (by omega)).1
    have hlog := (hS3.2.2 (i.val + 1) (by omega) (by omega)).2.1
    intro h0
    rw [h0, Real.log_zero] at hlog
    nlinarith
  have hu := ReadoutAlong.uniqueSolutions_fieldAt_of_smooth
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n)
    (ReadoutAlong.thresholds_protocolData W.CS P N1 k)
    (ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k).eta_smooth
    (ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k).eta2_smooth hN lam
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
  have hlam' :
      lam ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax
          := by
    rw [Skeleton.ReadoutDict.readout_lamMax_succ] at hlam
    exact hlam
  have hsol := ODE.flow_solvesOn hu (hND.2.2.2 lam hlam')
  exact oldStrainAngles_familyReadout W L P ε εs N1 k hW hP hεle hεs hSm hsched n lam t' hsol
    hD.kTheta0_dom hD.kPsi_dom hSm.oldTilt_neg hm2 hJ hH hB

end StageAnalysis
end AffineCore
