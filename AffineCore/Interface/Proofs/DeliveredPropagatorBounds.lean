/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Cascade.Statement.Propagator
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Interface.Proofs.DeliveredDerivControl
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Cascade.Proofs.AmplitudeDerivBounds
import AffineCore.Cascade.Proofs.PropagatorBound
import AffineCore.Interface.Proofs.DeliveredAmplitudeLaw
import AffineCore.Interface.Proofs.DeliveredDesign
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Interface.Proofs.DeliveredSmoothness

/-!
# Proposition 6.1, part H4: the propagator and the derivatives of the top pair

Part H4 of Proposition 6.1: for any constants `cj` there are `C'` such that, wherever the amplitude
coefficients are controlled by `cj`, the propagator of the amplitude system is bounded by the weight
ratio and `|Ytop^(b)| ≤ C'_b Π_m^b |Ytop|` (`DeliveredPropagatorBoundsStatement.proof`). It is
Proposition 5.1 (c), (d) applied with the other parts of Proposition 6.1 as their hypotheses.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale TimeRegularity Ladders

namespace Interface

namespace DeliveredPropagatorBoundsStatement

/-- The log gain of every stage is at least `1` once `(5 + β) log N₁ ≥ 2`. -/
private theorem h4_logGain_ge_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hN1 : 1 ≤ N1) (h2 : (2 : ℝ) ≤ (5 + beta) * Real.log N1) :
    1 ≤ logGain P N1 k m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hNm : N1 ≤ N P N1 (n + 1) := Construction.Cascade.OrderChoice.N1_le_N P hN1 hm
  have hlog : Real.log N1 ≤ Real.log (N P N1 (n + 1)) :=
    Real.log_le_log (by linarith) hNm
  have hlog0 : 0 ≤ Real.log N1 := Real.log_nonneg hN1
  have hb : 0 ≤ (5 : ℝ) + beta := by norm_num [beta]
  unfold logGain
  nlinarith

/-- Under valid windows and the facts of Lemma S, the layer data of display (7) hold at stage `m`.
-/
private theorem h4_disp (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hV : W.Valid) (hS : ReadoutFacts W P ε N1 k S) :
      LayerCoeffsAgree P N1 k S m := by
  intro t ht
  exact ⟨Interface.DeliveredDerivControlStatement.h2_aHat_eq P N1 k S m t (hS.zeta_polar hm ht).1
    (lt_of_lt_of_le hV.zetaLo_pos (hS.zeta_window hm ht).1).ne', rfl⟩

end DeliveredPropagatorBoundsStatement

open Interface.DeliveredPropagatorBoundsStatement in
/-- Proposition 6.1 (H4), given part H0' (`DeliveredSizesStatement`): for every `cj` there are
constants `C'` for which `Cascade.CascadeHypH4` holds at every stage where the amplitude
coefficients are controlled by `cj`. Proposition 5.1 (c), (d) is applied to H0', the parts H1, H2,
H3, H8 and the frame relations of Proposition 6.1. -/
theorem DeliveredPropagatorBoundsStatement.proof (hH0pC : DeliveredSizesStatement) :
    DeliveredPropagatorBoundsStatement := by
  intro W Lc A C P B ε hLc cj
  obtain ⟨Cprime, hd⟩ := AmplitudeDerivBoundsStatement.proof W Lc A C P B ε cj
  refine ⟨Cprime, fun Kmaster hMD N1 k S hA hL hMS m hm hH2A ↦ ?_⟩
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  have hH0p := hH0pC W Lc A C P B ε hLc Kmaster hMD N1 k S hA hL hMS m hm
  have hH1 := DeliveredDesignStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm
  obtain ⟨cj', hcj'⟩ := DeliveredDerivControlStatement.proof W Lc A C P B ε hLc
  obtain ⟨-, hfr, hst, hco, hra, hC0, hze, -⟩ := hcj' Kmaster N1 k S hA hL m hm
  have hH2 : CascadeHypH2 W Lc P B ε N1 k S m C cj (frameBound W P N1 k S m) :=
    ⟨hfr, hst, hco, hra, hC0, hze, hH2A⟩
  have hH3 := DeliveredAmplitudeLawStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm
  have hH8 := DeliveredSmoothnessStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm
  have hs2 := DeliveredFrameRelationsStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm
  have hL1 : 1 ≤ logGain P N1 k m :=
    h4_logGain_ge_one P N1 k m hm
      (le_trans (by have := Real.exp_one_gt_d9; linarith) hL.exp_one_lt.le)
      (le_trans (le_max_right _ _) hL.n2)
  have hhyp : PropagatorHyps W Lc P B ε N1 k S m C cj (CRcOf P) (frameBound W P N1 k S m) Kmaster :=
    ⟨hH0p, hH1, hH2, hH3, hH8, hs2, h4_disp W P ε N1 k S m hm hA.skel.valid hf⟩
  exact ⟨PropagatorBoundStatement.proof W Lc A C P B ε N1 k S hA hLc m hm hL1 cj (CRcOf P)
      (frameBound W P N1 k S m) Kmaster hhyp,
    hd N1 k S hA hLc m hm (CRcOf P) (frameBound W P N1 k S m) Kmaster hhyp⟩

end Interface

end AffineCore
