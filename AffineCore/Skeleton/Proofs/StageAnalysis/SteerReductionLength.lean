/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import AffineCore.Skeleton.Framework.StageAux.ReductionItemCores

/-!
# Lemma 4.14 (M1), the law for the covector length

We prove `SteerReductionLengthStatement`. Under the hypotheses of Lemma 4.14, the read-off length
`χ` of the newest covector, the coefficient `c1` and the error `d1` are continuous on the steer
clock, `χ` obeys `χ' = c1 W + d1`, and `|c1 - 1|` and `|d1|` are at most `kRed εs`. The reduced
equations come from `SteerClosedFacts`, the bound on `c1` from the bands of `κ`, `epsA` and the
tilt, and the bound on `d1` from the bound on `E2` in Lemma 4.13 (b).
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

/-- Part `M1` of Lemma 4.14 along the kick family, from the signs part
`SteerReductionSignsStatement`
(which gives `Θ_m < 0` during the steer) and Lemma 4.13 (b). -/
theorem SteerReductionLengthStatement.proof (hsigns : SteerReductionSignsStatement)
    (h13b : OldStrainErrorsStatement) :
    SteerReductionLengthStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched m lam t' hND hhyp
  have h2m : 2 ≤ m := hhyp.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  have hF :=
    Skeleton.StageAux.SteerClosedFacts.facts_of_hypRuns (n := n) hW hP hsmall hsched hND hhyp
  have hs := hsigns W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND
    hhyp
  have hneg : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      S.Theta (n + 1) t < 0 := by
    intro t ht; rw [← hF.tOne_eq] at ht; exact (hs t ht).1
  have hRE := hF.reducedEqs hP hhyp hneg
  obtain ⟨hsm, -, hH, hB, hBJ, _, _, hBS, hl0, hl1, -, hχ1, -, -, -, -, -, -, -, hκA⟩ := hhyp
  have h13 := h13b W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) hND lam
    ⟨hl0, hl1⟩ t' h2m hBJ hH hB
  refine ⟨hRE.chi_cont, hRE.c1_cont.1, hRE.c1_cont.2, hRE.eqM1, fun τ hτ ↦ ?_⟩
  set t := steerTime P N1 k S (n + 1) τ
  have ht : t ∈ Icc (S.tOne (n + 1)) t' :=
    Skeleton.StageAux.RecoverS.timeOf_mem_Icc hF.Gam_pos hτ
  have htJ : t ∈ Icc (S.tIn (n + 1)) t' := by
    refine ⟨?_, ht.2⟩
    have h := ht.1
    rw [hF.tOne_eq] at h
    rw [hF.tIn_eq]; exact hF.tIn_le_tOne.trans h
  obtain ⟨hκlo, hκhi, hεA⟩ := hκA t htJ
  obtain ⟨-, -, hϑ0, hϑ1, -⟩ := hB.1 t htJ
  have hϑ : |S.vartheta (n + 1) t| ≤ 2 * W.Cvth * S.sTilt P N1 k (n + 1) := by
    rw [abs_of_nonneg hϑ0]; exact hϑ1
  obtain ⟨hc1, -, -⟩ := Skeleton.StageAux.SteerSystemBridge.coefBoxes_c123 hF.sinTilt_pos hκlo hκhi
    hsm.halfKappa hεA hϑ
  have hc1' : |coefC1 P N1 k S (n + 1) t - 1| ≤ L.kRed * εs :=
    hc1.trans (Skeleton.StageAux.ReductionItemCores.itemM1_c1_arith hL.kKappa_pos.le hF.sTilt_pos.le
      (hF.sTilt_le_epsS (n + 1) h2m le_rfl) hsm.epss_le_half hLD.kRed_dom_c1)
  obtain ⟨hE2, -⟩ := h13 t htJ
  obtain ⟨-, hχhi, -⟩ := hBS t ht
  have hd1 := Skeleton.StageAux.SteerSystemBridge.coefD1_box (k := k) hF.Gam_pos hχhi hE2
  obtain ⟨-, hχ1hi⟩ := hχ1
  simp only [Window.relTol] at hχ1hi
  have hχ1le : chiOne S (n + 1) ≤ 3 / 2 := by linarith [hsm.halfChi1]
  obtain ⟨hfs0, hfs⟩ := Skeleton.StageAux.ReductionItemCores.itemM1_frakS_le hF
  have hd1' : |coefD1 P N1 k S (n + 1) t| ≤ L.kRed * εs :=
    hd1.trans (Skeleton.StageAux.ReductionItemCores.itemM1_d1_arith hχ1le hL.kE23_pos.le
      hfs0 hF.Gam_pos
      hfs hεs.le hsm.epss_le_half hLD.kRed_dom_d1)
  exact ⟨hc1', hd1'⟩

end AffineCore.StageAnalysis
