/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Cascade.Proofs.Planar.RotatedBogovskiiTime

/-!
# Proposition 6.1, part H7: the curl inverse on small sources

Part H7 of Proposition 6.1: the rotated Bogovskii operator `Rc φ₀` is bounded in `C^kk` by
`CRcOf P kk` on sources supported in the ball of radius `1/4` and commutes with time derivatives
(`DeliveredBogovskiiBoundStatement.proof`). It is Lemma 3.1 (e) with `R = 1/4`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredBogovskiiBoundStatement

/-- For an admissible design the constant `CkR φ₀ kk (1/4)` is finite. -/
private theorem h7_CkR_ne_top {P : DesignParams} (hP : P.Admissible) (kk : ℕ) :
    CkR P.phi0 kk (1 / 4) ≠ ⊤ := by
  have hcs : HasCompactSupport P.phi0 :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (1 / 2)) (isClosed_tsupport _)
      (hP.phi0_support.trans Metric.ball_subset_closedBall)
  unfold CkR
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Planar.SubstNormBoundsStatement.e33_cnorm_lt_top hP.phi0_smooth hcs kk)).ne

/-- H7 at one stage: the cascade hypothesis H7 holds with `CRcOf P`, by Lemma 3.1 (e). -/
private theorem h7_core (W : StageWindows)
    (Lc : CascadeLetters)
    (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (hP : P.Admissible) (hT : 0 < S.Tstar) :
    CascadeHypH7 W Lc P B ε N1 k S m (CRcOf P) := by
  intro kk
  have hφ : IsUnitBump P.phi0 :=
    ⟨hP.phi0_smooth, hP.phi0_radial, hP.phi0_support, hP.phi0_integral⟩
  have hfin := h7_CkR_ne_top hP kk
  have heq : ENNReal.ofReal (CRcOf P kk) = CkR P.phi0 kk (1 / 4) := by
    unfold CRcOf
    exact ENNReal.ofReal_toReal hfin
  refine ⟨⟨ENNReal.toReal_nonneg, heq.ge⟩, fun E hE hsupp ↦ ?_⟩
  have hS : IsTimeSlab (Ico 0 S.Tstar) := Or.inr ⟨S.Tstar, hT, rfl⟩
  obtain ⟨h1, h2, h3⟩ := Planar.RotatedBogovskiiTimeStatement.proof P.phi0 hφ (Ico 0 S.Tstar) kk
    (1 / 4) E hS (by norm_num) hE hsupp
  refine ⟨h1, h2, fun j ↦ (h3 j).trans ?_⟩
  rw [heq]

end DeliveredBogovskiiBoundStatement

open Interface.DeliveredBogovskiiBoundStatement in
/-- Proposition 6.1 (H7): the cascade hypothesis H7 holds with `CRcOf P` at every stage for every
readout in standing with Theorem A. -/
theorem DeliveredBogovskiiBoundStatement.proof : DeliveredBogovskiiBoundStatement := by
  intro W Lc A C P B ε _ K N1 k S hA _ m _
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  exact h7_core W Lc P B ε N1 k S m hA.skel.admissible hf.b.1

end Interface

end AffineCore
