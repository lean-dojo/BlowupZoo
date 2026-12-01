/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.BudgetsOfLetters
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.StageAux.RecoverPsi
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper

/-!
# The angle budgets in standing

In standing, the schedule facts `SchedS3` and `SchedS4` hold at the stage of the datum, and the
tilts of the layers are small against `εs s*` (`cone_tilt`, `cone_varpi`, `tilt_sum_le`). These give
the angle facts that `RecoverPsi` needs for the steer and the blend (`psi_facts_steer`,
`psi_facts_blend`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverPsiGlue

open Leaves BoxesGeneric Protocol

/-- In standing, the schedule fact `SchedS3` holds at stage `d.j + 1`. -/
theorem sched_S3_rec (d : LeafData) (hst : GenStanding d) :
    SchedS3 d.W d.P d.epsS d.N1 d.k (tiltAlong d.P d.N1 d.k d.S.sigma)
      (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) :=
  ScheduleFacts.S3 hst.hschedF hst.clockLaw

/-- In standing, the schedule fact `SchedS4` holds at stage `d.j + 1`. -/
private theorem sched_S4_rec (d : LeafData) (hst : GenStanding d) :
    SchedS4 d.epsS (tiltAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) :=
  ScheduleFacts.S4 hst.hschedF hst.clockLaw

/-- In standing, `2 Cvth tiltScale ≤ εs s*`. -/
private theorem cone_tilt (d : LeafData) (hst : GenStanding d) :
    2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ d.epsS * d.P.sStar := by
  have h := SchedS3.cone_s (sched_S3_rec d hst) (j := d.j + 1) (by have := hst.one_le; omega)
    le_rfl
  rwa [show tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) = tiltScaleAt d.pd d.j from
    Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d d.j] at h

/-- In standing, `(Cphi + 2 Cvth) varpi ≤ εs s*`. -/
theorem cone_varpi (d : LeafData) (hst : GenStanding d) :
    (d.W.Cphi + 2 * d.W.Cvth) * varpiAt d.pd d.j ≤ d.epsS * d.P.sStar := by
  have s3 := sched_S3_rec d hst
  have hj2 : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have h := SchedS3.cone_varpi s3 hj2 le_rfl
  have heq : tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) = varpiAt d.pd d.j := by
    rw [SchedS3.varpi_eq s3 hj2 le_rfl,
      show tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) = tiltScaleAt d.pd d.j from
        Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d d.j]
    exact (RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hst.one_le).symm
  rwa [heq] at h

/-- In standing, `2 Cvth` times the sum of the tilt scales of the older layers is at most
`3/2 εs s*`. -/
theorem tilt_sum_le (d : LeafData) (hst : GenStanding d) :
    2 * d.W.Cvth * (∑ i ∈ Finset.Ico 1 d.j, tiltScaleAt d.pd i) ≤ 3 / 2 * (d.epsS * d.P.sStar) := by
  have hεs : 0 < d.epsS := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hs0 : 0 < d.P.sStar := hst.hP.sStar_pos
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  rcases Nat.lt_or_ge d.j 2 with hj | hj
  · have hj1 : d.j = 1 := by have := hst.one_le; omega
    rw [hj1, Finset.Ico_self, Finset.sum_empty, mul_zero]
    positivity
  · have s3 := sched_S3_rec d hst
    have hs1 : 2 * d.W.Cvth * tiltScaleAt d.pd 1 ≤ d.epsS * d.P.sStar := by
      have h := SchedS3.cone_s s3 (j := 2) le_rfl (by omega)
      rwa [show tiltAlong d.P d.N1 d.k d.S.sigma 2 =
          tiltScaleAt d.pd 1 from Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d 1] at h
    have htail :
        ∑ i ∈ Finset.Ioc 1 (d.j - 1), tiltScaleAt d.pd i ≤ d.epsS * tiltScaleAt d.pd 1 := by
      have h := SchedS4.tail (sched_S4_rec d hst) (j := 2) (n := d.j) (by omega) hj (by omega)
      rw [show tiltAlong d.P d.N1 d.k d.S.sigma 2 =
          tiltScaleAt d.pd 1 from Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d 1] at h
      refine le_trans (le_of_eq ?_) h
      have hset : Finset.Ioc 2 d.j =
          (Finset.Ioc 1 (d.j - 1)).map ⟨fun l ↦ l + 1, add_left_injective 1⟩ := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hset, Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq d l).symm
    have hIoc : Finset.Ioc 1 (d.j - 1) = Finset.Ico 2 d.j := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hIoc] at htail
    have hsplit : ∑ i ∈ Finset.Ico 1 d.j, tiltScaleAt d.pd i =
        tiltScaleAt d.pd 1 + ∑ i ∈ Finset.Ico 2 d.j, tiltScaleAt d.pd i :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hsplit]
    have hCpos : 0 ≤ 2 * d.W.Cvth := by linarith
    have h1 : 2 * d.W.Cvth * ∑ i ∈ Finset.Ico 2 d.j, tiltScaleAt d.pd i ≤
        d.epsS * (2 * d.W.Cvth * tiltScaleAt d.pd 1) := by
      have := mul_le_mul_of_nonneg_left htail hCpos
      linarith [this]
    have h2 : d.epsS * (2 * d.W.Cvth * tiltScaleAt d.pd 1) ≤ d.epsS * (d.epsS * d.P.sStar) :=
      mul_le_mul_of_nonneg_left hs1 hεs.le
    have h3 : d.epsS * (d.epsS * d.P.sStar) ≤ 1 / 2 * (d.epsS * d.P.sStar) :=
      mul_le_mul_of_nonneg_right hεh (by positivity)
    have h4 : 2 * d.W.Cvth * (tiltScaleAt d.pd 1 + ∑ i ∈ Finset.Ico 2 d.j, tiltScaleAt d.pd i) =
        2 * d.W.Cvth * tiltScaleAt d.pd 1 +
          2 * d.W.Cvth * ∑ i ∈ Finset.Ico 2 d.j, tiltScaleAt d.pd i := by
      ring
    rw [h4]
    linarith

/-- In standing, the angle facts for the steer: `psiTolA s* ≤ π/2` and the tilt budget fits in
`psiTolR s*`. -/
theorem psi_facts_steer (d : LeafData) (hst : GenStanding d) :
    d.cS.psiTolA * sStarAt d.pd ≤ Real.pi / 2 ∧
      d.cS.phiPrevA * varpiAt d.pd d.j +
          (∑ i ∈ Finset.Ico 1 d.j,
            max (-d.cS.carried.vthOldLoA) d.cS.carried.vthOldHiA * tiltScaleAt d.pd i) ≤
        d.cS.psiTolR * sStarAt d.pd := by
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsStar : sStarAt d.pd = d.P.sStar := RecoverPsi.sStarAt_eq d.W d.P d.N1 d.k
  have hϖ0 : 0 ≤ varpiAt d.pd d.j := by
    change 0 ≤ varpiAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
    rw [RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hst.one_le]
    exact mul_nonneg hst.sched.logGain_pos.le (hst.boxFacts.scales.tilt d.j le_rfl).le
  rw [hst.hcSeq]
  exact psiBudgetS_ofLetters hst.hW hst.hL hst.hDom hst.hP hε4 hst.hεs hst.hsmall d.pd d.j
    hsStar (cone_varpi d hst) hϖ0 (tilt_sum_le d hst)

/-- In standing, the angle facts for the blend. -/
theorem psi_facts_blend (d : LeafData) (hst : GenStanding d) :
    d.cB.psiTolA * sStarAt d.pd ≤ Real.pi / 2 ∧
      d.cB.phiPrevA * tiltScaleAt d.pd d.j +
          (∑ i ∈ Finset.Ico 1 d.j,
            max (-d.cB.carried.vthOldLoA) d.cB.carried.vthOldHiA * tiltScaleAt d.pd i) ≤
        d.cB.psiTolR * sStarAt d.pd := by
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsStar : sStarAt d.pd = d.P.sStar := RecoverPsi.sStarAt_eq d.W d.P d.N1 d.k
  rw [hst.hcBeq]
  exact psiBudgetB_ofLetters hst.hW hst.hL hst.hDom hst.hP hε4 hst.hεs hst.hsmall d.pd d.j hsStar
    (hst.boxFacts.scales.tilt d.j le_rfl).le (cone_tilt d hst) (tilt_sum_le d hst)

end RecoverPsiGlue
end StageAux
end Skeleton
end AffineCore
