/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Lem53BridgeAux

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.Lem56COuterAux
import AffineCore.Cascade.Construction.CascIGeomAux

/-!
# Cascade lemma (i): geometry of the support

During the window of stage `m` the tube of the layer lies in the closed ball of radius `1/4`, and at
every time the temperature and stream function of the layer are supported in that ball
(`cascadeLemma_i_geom_closed.proof`). The tube inclusion is the nesting hypothesis H6.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.LevelsOutsideTube
open AffineCore.Construction.Cascade.CascIGeomAux
open AffineCore.Construction.Cascade.AmpOpBridge

namespace cascadeLemma_i_geom_closed.aux

/-- If a level pair vanishes at a point, so do both of its components. -/
private theorem cig_components_zero {Y : ℕ → LevelPair} {n : ℕ} {x : P3} (h : yPair Y n x = 0) :
    lvV Y n x = 0 ∧ lvW Y n x = 0 := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun v : R2 ↦ v 0) h
    simpa [Cascade.yPair, BoussinesqBlowup.e] using this
  · have := congrArg (fun v : R2 ↦ v 1) h
    simpa [Cascade.yPair, BoussinesqBlowup.e] using this

/-- Truncation at `J + 1` leaves the levels `n ≤ J` unchanged. -/
private theorem cig_truncLv_of_le {Y : ℕ → LevelPair} {J n : ℕ} (hn : n ≤ J) :
    truncLv Y (J + 1) n = Y n := by
  simp [Cascade.truncLv, Nat.lt_succ_of_le hn]

/-- From the cascade hypotheses of stage `m`: the tube is in the ball of radius `1/4` during the
window, and the layer temperature and stream function are supported in that ball. -/
private theorem cig_geom_of_hyp {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ}
    {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : Scales} {Y : ℕ → LevelPair}
    (h : CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    cascadeLemma_i_geom P N1 k S m L Y := by
  obtain ⟨hcas, -, hSc, -, -, hset⟩ := h
  have hnest : CascadeHypH6Nesting P N1 S m K := hcas.2.1
  have htube : ∀ t ∈ S.Iwin m,
      TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
    fun t ht ↦ (hnest t ht).2.2.2.2.2.2.1
  obtain ⟨⟨-, htin, -, hell, -, -⟩, -⟩ := hSc
  obtain ⟨-, -, -, -, -, -, -, -, -, hah, hbh, -, -, -, -, hvan, -, -, -, -, -, -, -, hf0⟩ := hset.1
  obtain ⟨hV0, hW0, hsol⟩ := hset.2.1
  have hA : ContinuousOn (fun t ↦ Cascade.ampOp (ah t) (bh t)) Sc.toFrame.cdom := by
    rw [lem_5_3_br_ampOp_fun_eq]
    exact (Framework.Cascade.contDiffOn_ampMatrix hah hbh).continuousOn
  have hout := lem_5_6_C_out_levels hA hf0 hset.2.1
  have hV : ∀ t : ℝ, ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ →
      lvV Y n (t, s, a) = 0 := by
    intro t n hn s a ha
    have := (hout n).1 (t, s, a) (by simpa [hell] using ha)
    simpa [Cascade.lvV, cig_truncLv_of_le hn] using this
  have hW : ∀ t : ℝ, ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ →
      lvW Y n (t, s, a) = 0 := by
    intro t n hn s a ha
    have := (hout n).2 (t, s, a) (by simpa [hell] using ha)
    simpa [Cascade.lvW, cig_truncLv_of_le hn] using this
  have hearly : ∀ t : ℝ, t ≤ S.tIn m → ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2),
      lvV Y n (t, s, a) = 0 ∧ lvW Y n (t, s, a) = 0 := by
    intro t ht n hn s a
    have ht' : ((t, s, a) : P3).1 ≤ Sc.toFrame.tin := by simpa [htin] using ht
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 := (hvan t (by simpa [htin] using ht))
      constructor
      · rw [hV0]; simp [h0.1]
      · rw [hW0]; simp [h0.2]
    · exact cig_components_zero ((hsol n hpos hn).planted _ ht')
  refine ⟨htube, fun t ht ↦ ?_⟩
  by_cases hlt : t < S.tIn m
  · exact cascI_geom_supports_closedBall_of_zero P N1 k S m L Y
      (fun n hn s a ↦ (hearly t hlt.le n hn s a).1) (fun n hn s a ↦ (hearly t hlt.le n hn s a).2)
  · exact cascI_geom_supports_closedBall P N1 k S m L Y (htube t ⟨not_lt.1 hlt, ht.2⟩) (hV t) (hW t)

end cascadeLemma_i_geom_closed.aux

open cascadeLemma_i_geom_closed.aux

/-- Lemma 5.3 (i), geometry, with no threshold. Under the cascade hypotheses the tube of layer `m`
lies in the closed ball of radius `1/4` on its window and `layerTheta`, `layerPsi` have support
there. -/
theorem cascadeLemma_i_geom_closed.proof : cascadeLemma_i_geom_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S _ _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y h
  exact cig_geom_of_hyp h

end AffineCore.Cascade
