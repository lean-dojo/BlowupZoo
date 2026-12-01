/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWc
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB

/-!
# Exporting clause (c) of Lemma S

We prove `ExportCovectorAmplitudeBoundsStatement`, the export leaf that gives clause (c) of Lemma S,
the covector windows, the amplitudes and the ramp, up to the landing time of stage `j + 1`. The
proof takes Proposition 4.12 (`FirstLandingStatement`) and Lemma 4.11 (`FirstKickChoiceStatement`)
as hypotheses.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open AffineCore.StageAnalysis

/-- After a generic stage has run, clause (c) of Lemma S holds up to its landing time. Derived from
`FirstLandingStatement` and `FirstKickChoiceStatement`. -/
theorem ExportCovectorAmplitudeBoundsStatement.proof (hp : FirstLandingStatement)
    (hl : FirstKickChoiceStatement) :
    ExportCovectorAmplitudeBoundsStatement := by
  intro d hst hCS hC hT _hschedN hidxB hF
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hnd0 := hst.noDefaultBelow 0 hst.one_le
  have hp' := hp d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hnd0 hst.hschedF
  have hl' := hl d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hnd0 hst.hschedF
  have up := Skeleton.StageAux.CloseInstancesB.upperAt_top d hst hC hidxB hCS
  have hAB : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) <
      (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) :=
    hT.times_new.2.1.trans hT.times_new.2.2.1
  have hI := Skeleton.StageAux.CloseInstancesB.holdAfterLanding_prev d hst hC hidxB hCS hAB hp' hl'
  exact Skeleton.StageAux.GenUpToWc.c_continue d.W d.L d.P d.eps d.epsS d.N1 d.k d.j hst.hW
    hst.hL hst.hP hst.hsmall hε4 hst.hεs.le (zero_lt_one.trans hst.hN1) hst.hH hC
    hst.sched.Gam_pos hst.sched.Lam_pos (hst.idx d.j (Nat.lt_succ_self _)).1 hF.c
    hT.ramp_done_new.2 up.holdLengths up.holdOlderLayers hI

end AffineCore.Leaves

end
