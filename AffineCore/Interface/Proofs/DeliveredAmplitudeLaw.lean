/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets

/-!
# Proposition 6.1, part H3: the amplitude law

Part H3 of Proposition 6.1: at every stage the top pair `Ytop = (Θ_m, Ω̂_m)` solves its law
`Y' = calA Y` on the window, `Θ_m < 0`, and the amplitudes stay near the seed during the ramp
(`DeliveredAmplitudeLawStatement.proof`). All three come from the facts of Lemma S.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredAmplitudeLawStatement

/-- H3 at one stage: under the facts of Lemma S with `N_m ≠ 0` and `ζ_m ≠ 0` on the window,
`CascadeHypH3` holds. -/
private theorem h3_core (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m)
    (hS : ReadoutFacts W P ε N1 k S) (hN : N P N1 m ≠ 0) (hζ : ∀ t ∈ S.Iwin m, ‖S.zeta m t‖ ≠ 0) :
    CascadeHypH3 W Lc P B ε N1 k S m := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hσ : S.sigma (m - 1) ≠ 0 := (hS.sigma_pos (m - 1)).ne'
    obtain ⟨hΘ, hΩ⟩ := hS.amplitude_law hm ht
    have h1 := hΘ.smul_const (e 0)
    have h2 := ((hΩ.const_mul (S.sigma (m - 1))).div_const (N P N1 m)).smul_const (e 1)
    have hsum := h1.add h2
    change HasDerivWithinAt (fun y ↦ S.Theta m y • e 0 + S.OmegaHat P N1 m y • e 1)
      (calA P N1 k S m t (S.Ytop P N1 m t)) (S.Iwin m) t
    refine hsum.congr_deriv ?_
    have hz := hζ t ht
    obtain ⟨c0, c1⟩ := Mat2.ofEntries_apply 0 (aHat P N1 k S m t) (S.bhat m t) 0 (S.Ytop P N1 m t)
    obtain ⟨y0, y1⟩ := BoussinesqBlowup.e_comb_apply (S.Theta m t) (S.OmegaHat P N1 m t)
    obtain ⟨l0, l1⟩ := BoussinesqBlowup.e_comb_apply (S.acoef P N1 k m t * S.Omega m t)
      (S.sigma (m - 1) * (S.bcoef P N1 m t * S.Theta m t) / N P N1 m)
    apply Mat2.ext_coord
    · rw [l0]
      show _ = (calA P N1 k S m t (S.Ytop P N1 m t)) 0
      rw [calA, c0]
      change _ = 0 * (S.Ytop P N1 m t) 0 + aHat P N1 k S m t * (S.Ytop P N1 m t) 1
      rw [zero_mul, zero_add, show (S.Ytop P N1 m t) 1 = S.OmegaHat P N1 m t from y1]
      simp only [aHat, cOne, kap, SkeletonReadout.acoef, SkeletonReadout.OmegaHat]
      field_simp
    · rw [l1]
      show _ = (calA P N1 k S m t (S.Ytop P N1 m t)) 1
      rw [calA, c1]
      change _ = S.bhat m t * (S.Ytop P N1 m t) 0 + 0 * (S.Ytop P N1 m t) 1
      rw [zero_mul, add_zero, show (S.Ytop P N1 m t) 0 = S.Theta m t from y0]
      simp only [SkeletonReadout.bhat, SkeletonReadout.bcoef]
      field_simp
  · intro t ht
    exact hS.theta_neg hm ht
  · intro t ht
    obtain ⟨-, hb1, hb2⟩ := hS.ramp_bounds hm ht
    exact ⟨hb1, hb2⟩

end DeliveredAmplitudeLawStatement

open Interface.DeliveredAmplitudeLawStatement in
/-- Proposition 6.1 (H3). Every readout in standing with Theorem A, under `Largeness`, satisfies
`CascadeHypH3` at every stage `m ≥ 1`. -/
theorem DeliveredAmplitudeLawStatement.proof : DeliveredAmplitudeLawStatement := by
  intro W Lc A C P B ε _ K N1 k S hA hL m hm
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  have hN1 : 0 < N1 := lt_trans (Real.exp_pos 1) hL.exp_one_lt
  have hN : N P N1 m ≠ 0 := (AffineCore.Construction.Cascade.OrderChoice.N_pos P hN1 m hm).ne'
  have hε : ε ≤ 1 / 4 := hA.skel.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hζ : ∀ t ∈ S.Iwin m, ‖S.zeta m t‖ ≠ 0 := by
    intro t ht
    have h := (hf.zeta_window_eps hm ht).1
    exact (lt_of_lt_of_le (by linarith) h).ne'
  exact h3_core W Lc P B ε N1 k S m hm hf hN hζ

end Interface

end AffineCore
