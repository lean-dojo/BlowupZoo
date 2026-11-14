/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Lem53BridgeAux

public import AffineCore.Cascade.Statement.Propagator
import AffineCore.Cascade.Construction.Prop51dAux
public import AffineCore.Cascade.Statement.ClassAlgebra

/-!
# Proposition 5.1 (d): derivatives of the amplitude pair

The amplitude pair `Ytop` of stage `m` is smooth on the window and its `b`-th derivative is at most
`C'_b Π_m^b ‖Ytop‖` for `b ≤ r*` (hypothesis H4 deriv), with `C'_b = b! Cbar(c)_(b-1)^b`
(`CprimeW`). It follows from the coefficient control H2 (A) and the law `Y' = calA Y`
(`AmplitudeDerivBoundsStatement.proof`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade
namespace AmplitudeDerivBoundsStatement

open AffineCore.Framework.Cascade AffineCore.Construction.Cascade.AmplitudeDerivConsts

/-- The matrix `[[0, a], [b, 0]]` is `antidiag a b`. -/
private theorem ofEntries_antidiag_P51d (a b : ℝ) : Mat2.ofEntries 0 a b 0 = antidiag a b := by
  apply ContinuousLinearMap.ext
  intro v
  have h := Mat2.ofEntries_apply 0 a b 0 v
  apply Mat2.ext_coord
  · rw [h.1, antidiag_apply]; simp [BoussinesqBlowup.e]
  · rw [h.2, antidiag_apply]; simp [BoussinesqBlowup.e]

/-- The amplitude matrix `calA` of stage `m` is `ampMatrix â b̂`. -/
private theorem calA_eq_ampMatrix_P51d (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : calA P N1 k S m = ampMatrix (aHat P N1 k S m) (S.bhat m) := by
  funext t
  exact ofEntries_antidiag_P51d _ _

/-- The derivative constants `C'_b = b! Cbar(c)_(b-1)^b` of the amplitude pair. -/
def CprimeW (cj : ℕ → ℝ) (b : ℕ) : ℝ := (b.factorial : ℝ) * Cbar cj (b - 1) ^ b

/-- The constant `Dconst cj b 0` of the derivative recursion is at most `CprimeW cj b`. -/
private theorem Dconst_le_CprimeW_P51d (cj : ℕ → ℝ) (b : ℕ) (hc0 : ∀ l, l + 1 ≤ b → 0 ≤ cj l) :
    Dconst cj b 0 ≤ CprimeW cj b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [CprimeW]
  · obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    have hK : 1 ≤ Cbar cj n := le_max_left _ _
    have hcK : ∀ l, l + 1 ≤ n + 1 → cj l ≤ Cbar cj n := fun l hl ↦
      (Finset.le_sup' cj (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    have := Dconst_le_factorial cj hK (n + 1) hc0 hcK
    simpa [CprimeW] using this

/-- From H2 (A) and the law H3, the amplitude pair has the derivative bounds H4 with constants
`CprimeW cj`. -/
private theorem of_H2A_H3law (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (cj : ℕ → ℝ)
    (hH2A : CascadeHypH2A P N1 k S m cj) (hH3 : CascadeHypH3Law P N1 k S m) :
    CascadeHypH4Deriv P N1 k S m (CprimeW cj) := by
  obtain ⟨hAB, ha, hb, hc0one⟩ := hH2A
  have hIwin : S.Iwin m = Ico (S.tIn m) S.Tstar := rfl
  rw [hIwin] at hAB
  have hU : UniqueDiffOn ℝ (Ico (S.tIn m) S.Tstar) := uniqueDiffOn_Ico _ _
  have hBsm : ContDiffOn ℝ ∞ (ampMatrix (aHat P N1 k S m) (S.bhat m)) (Ico (S.tIn m) S.Tstar) :=
    contDiffOn_ampMatrix ha.1 hb.1
  have hODE : ∀ t ∈ Ico (S.tIn m) S.Tstar, HasDerivWithinAt (S.Ytop P N1 m)
      (ampMatrix (aHat P N1 k S m) (S.bhat m) t (S.Ytop P N1 m t)) (Ico (S.tIn m) S.Tstar) t := by
    intro t ht
    have h := hH3 t ht
    rw [calA_eq_ampMatrix_P51d] at h
    exact h
  have hcoef : ∀ i ≤ rStar k m, ∀ t ∈ Ico (S.tIn m) S.Tstar,
      ‖iteratedDerivWithin i (ampMatrix (aHat P N1 k S m) (S.bhat m)) (Ico (S.tIn m) S.Tstar) t‖
        ≤ cj i * gaugePi P N1 m ^ (i + 1) := by
    intro i hi t ht
    rw [iteratedDerivWithin_ampMatrix_P51d hU ha.1 hb.1 i t ht]
    have h1 := ha.2 i hi t ht
    have h2 := hb.2 i hi t ht
    rw [Real.norm_eq_abs] at h1 h2
    refine (Construction.Cascade.AmpOpBridge.lem_5_3_br_norm_antidiag_le_max _ _).trans ?_
    rw [pow_succ]
    exact max_le (by linarith) (by linarith)
  change ContDiffOn ℝ ∞ (S.Ytop P N1 m) (Ico (S.tIn m) S.Tstar) ∧ ∀ b : ℕ, b ≤ rStar k m →
    ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖iteratedDerivWithin b (S.Ytop P N1 m) (Ico (S.tIn m) S.Tstar) t‖
      ≤ CprimeW cj b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖
  refine ⟨AffineCore.contDiffOn_of_linearODE hU hBsm hODE, fun b hb' t ht ↦ ?_⟩
  have main := norm_iteratedDerivWithin_le_of_linearODE_Ico hBsm hODE hcoef
    (m := b) (by omega) ht
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hgp0 : 0 ≤ gaugePi P N1 m := (abs_nonneg _).trans (hAB t ht).1
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · simp [CprimeW]
  rcases eq_or_lt_of_le hgp0 with hgp | hgp
  · rw [← hgp, zero_pow hbpos.ne', mul_zero, mul_zero]
  · have hc0 : ∀ l, l + 1 ≤ b → 0 ≤ cj l := by
      intro l hl
      have h1 := ha.2 l (by omega) t ht
      have hp : 0 < gaugePi P N1 m ^ l * gaugePi P N1 m := by positivity
      nlinarith [norm_nonneg (iteratedDerivWithin l (aHat P N1 k S m) (Ico (S.tIn m) S.Tstar) t)]
    exact mul_le_mul_of_nonneg_right (Dconst_le_CprimeW_P51d cj b hc0) (pow_nonneg hgp0 _)

end AmplitudeDerivBoundsStatement

/-- Proposition 5.1 (d). There are constants `C'` such that at every stage `m ≥ 1` under the
propagator hypotheses, `Ytop` is smooth on the window with `|Ytop^(b)| ≤ C'_b Π_m^b |Ytop|` for
`b ≤ r*`. -/
theorem AmplitudeDerivBoundsStatement.proof : AmplitudeDerivBoundsStatement := by
  intro W Lc A C P B ε cj
  refine ⟨Cascade.AmplitudeDerivBoundsStatement.CprimeW cj, ?_⟩
  intro N1 k S _ _ m _ CRc K Kmaster hhyp
  obtain ⟨_, _, hH2, hH3, _⟩ := hhyp
  exact Cascade.AmplitudeDerivBoundsStatement.of_H2A_H3law P N1 k S m cj hH2.2.2.2.2.2.2 hH3.1

end AffineCore.Cascade
