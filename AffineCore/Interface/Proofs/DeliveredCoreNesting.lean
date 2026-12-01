/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Proofs.TwoScale.NestingTubeBall
import AffineCore.Skeleton.Proofs.TwoScale.NestingRadius

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Interface.Proofs.DeliveredDerivControl
import AffineCore.Cascade.Proofs.TwoScale.NestingCore
import AffineCore.Cascade.Proofs.TwoScale.NestingBaseCell

/-!
# Proposition 6.1, part H6: nesting of the cores

Part H6 of Proposition 6.1: at every stage the cores are nested at the frame bound
(`CascadeHypH6Nesting`), by the four parts of the nesting Lemma 2.5 applied to the readout
(`DeliveredCoreNestingStatement.proof`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredCoreNestingStatement

/-- The base direction `ê₀(t)` is a unit vector. -/
theorem h6_norm_ehat_zero (S : SkeletonReadout) (t : ℝ) : ‖S.ehat 0 t‖ = 1 := by
  have hu : ∀ φ : ℝ, ‖Mat2.unitAt φ‖ = 1 := by
    intro φ
    have h : ‖Mat2.unitAt φ‖ ^ 2 = 1 := by
      rw [normSq_coord, (Mat2.unitAt_coord φ).1, (Mat2.unitAt_coord φ).2,
        Real.sin_sq_add_cos_sq]
    have hn : 0 ≤ ‖Mat2.unitAt φ‖ := norm_nonneg _
    nlinarith [h, hn]
  unfold SkeletonReadout.ehat
  rw [ite_eq_left rfl]
  exact hu _

/-- H6 at one stage: under valid windows, an admissible design, `NestingLarge` and the facts of
Lemma S, the cores of stage `m` are nested at the frame bound. -/
private theorem h6_core (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hV : W.Valid) (hP : P.Admissible)
    (hlarge : NestingLarge W P N1)
    (hS : ReadoutFacts W P ε N1 k S) (hCSig : 0 ≤ W.CSig) (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) :
    CascadeHypH6Nesting P N1 S m (frameBound W P N1 k S m) := by
  have hD := Interface.DeliveredDerivControlStatement.h2_data W P ε N1 k S hlarge hS hCSig hNpos
  obtain ⟨ha1, ha2⟩ := NestingTubeBallStatement.proof W hV P hP N1 _ _ _ _ _ _ hD
  obtain ⟨hb1, hb2⟩ := NestingRadiusStatement.proof W hV P hP N1 _ _ _ _ _ _ hD
  have hcc := NestingCoreStatement.proof W hV P hP N1 _ _ _ _ _ _ hD
  obtain ⟨hd1, hd2, hd3⟩ := NestingBaseCellStatement.proof W hV P hP N1 _ _ _ _ _ _ hD
  intro t ht
  refine ⟨ha1 m hm t ht, ?_, ?_, (hb2 m hm).1, (hb2 m hm).2, ?_, hd1 m hm t ht, hd2, ?_⟩
  · intro h1
    subst h1
    exact ha2 t ht
  · intro hm2
    obtain ⟨c1, c2⟩ := hb1 m hm2
    exact c1.trans c2
  · intro j hj hjm
    exact hcc m j (by omega) hj hjm t ht
  · exact hd3 m hm t ht _ (h6_norm_ehat_zero S t)

end DeliveredCoreNestingStatement

open Interface.DeliveredCoreNestingStatement in
/-- Proposition 6.1 (H6): every readout in standing with Theorem A, under `Largeness`, has nested
cores at every stage `m ≥ 1`. -/
theorem DeliveredCoreNestingStatement.proof : DeliveredCoreNestingStatement := by
  intro W Lc A C P B ε _ K N1 k S hA hL m hm
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  have hV : W.Valid := hA.skel.valid
  have hN1 : 0 < N1 := lt_trans (Real.exp_pos 1) hL.exp_one_lt
  have hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j :=
    AffineCore.Construction.Cascade.OrderChoice.N_pos P hN1
  have hin : S.tIn m ∈ S.Iwin m := ⟨le_rfl, lt_trans (hf.tIn_lt_tA hm)
    (lt_trans (hf.tA_lt_tOne hm) (lt_trans (hf.tOne_lt_tB hm) (hf.tB_lt_Tstar hm)))⟩
  have hCSig : 0 ≤ W.CSig := by
    have hz := hf.zeta_window hm hin
    have hHi : 0 ≤ W.zetaHi := le_trans hV.zetaLo_pos.le (hz.1.trans hz.2)
    unfold StageWindows.CSig
    exact mul_nonneg hHi (Real.exp_pos _).le
  have hlarge : NestingLarge W P N1 := hL.n9.nesting
  exact h6_core W P ε N1 k S m hm hV hA.skel.admissible hlarge hf hCSig hNpos

end Interface

end AffineCore
