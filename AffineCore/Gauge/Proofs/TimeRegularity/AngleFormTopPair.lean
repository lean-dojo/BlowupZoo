/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets

/-!
# Lemma 4.17 (viii): the top pair solves a two by two system

The top pair `Y = (Θ, Ω̂)` solves `Y' = [[0, â], [b̂, 0]] Y` on the window, with
`â = calG / (σ_{l-1} |ζ_l|)` and `b̂ = σ_{l-1} |ζ_l| sin φ_l` (`AngleFormTopPairStatement.proof`).
It is the stage equation of layer `l` rewritten with the rescaled vorticity `Ω̂`.
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity

open SkeletonReadout StageAnalysis BoussinesqBlowup

namespace AngleFormTopPairStatement

/-- The antidiagonal matrix `[[0, a], [b, 0]]` sends `v` to `(a v₁, b v₀)`. -/
private theorem L417viii_ofEntries_antidiag (a b : ℝ) (v : R2) :
    Mat2.ofEntries 0 a b 0 v = (a * v 1) • e 0 + (b * v 0) • e 1 := by
  have h := Mat2.ofEntries_apply 0 a b 0 v
  rw [eq_smul_e_add_smul_e (Mat2.ofEntries 0 a b 0 v), h.1, h.2]
  simp only [zero_mul, zero_add, add_zero]

/-- The coordinates of the top pair are `Θ_l` and `Ω̂_l`. -/
private theorem L417viii_Ytop_coord (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (l : ℕ)
    (t : ℝ) :
    S.Ytop P N1 l t 0 = S.Theta l t ∧ S.Ytop P N1 l t 1 = S.OmegaHat P N1 l t := by
  unfold SkeletonReadout.Ytop
  exact BoussinesqBlowup.e_comb_apply _ _

/-- In polar form with `ζ_l ≠ 0`, `acoef = calG / (N_l |ζ_l|)`. -/
theorem L417viii_acoef_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {l : ℕ} {t : ℝ} (hpol : S.zeta l t = ‖S.zeta l t‖ • Mat2.unitAt (S.phi l t))
    (hz : ‖S.zeta l t‖ ≠ 0) :
    S.acoef P N1 k l t = S.calG P N1 k l t / (N P N1 l * ‖S.zeta l t‖) := by
  unfold SkeletonReadout.acoef
  rw [Skeleton.StageAux.ReadoutAlong.readout_inner_perp_Gbelow P N1 k S _ _ hpol, neg_neg]
  field_simp

/-- The stage window `Wwin l` lies in `Iwin l`. -/
private theorem L417viii_Wwin_subset_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    S.Wwin l ⊆ S.Iwin l := fun _ ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 (hS.tB_lt_Tstar hl)⟩

/-- Under the facts of Lemma S the frequency `N_l` is nonzero. -/
private theorem L417viii_N_ne_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l)
    {t : ℝ} (ht : t ∈ S.Iwin l) : N P N1 l ≠ 0 := by
  intro hN
  have hneg := hS.theta_neg hl ht
  have hle := (hS.theta_bound hl ht).1
  rw [hN, Real.zero_rpow (by norm_num), mul_zero] at hle
  have : S.Theta l t = 0 := abs_nonpos_iff.1 hle
  linarith

/-- Part (viii) at stage `l ≥ 1`, from valid windows and the facts of Lemma S. -/
private theorem L417viii_main {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hS : ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    AngleFormTopPair P N1 k S l := by
  intro t ht
  have hI : t ∈ S.Iwin l := L417viii_Wwin_subset_Iwin hS hl ht
  have hN : N P N1 l ≠ 0 := L417viii_N_ne_zero hS hl hI
  have hpol := (hS.zeta_polar hl hI).1
  have hz : ‖S.zeta l t‖ ≠ 0 := (hW.zetaLo_pos.trans_le (hS.zeta_window hl hI).1).ne'
  have hσ : S.sigma (l - 1) ≠ 0 := (hS.sigma_pos (l - 1)).ne'
  obtain ⟨-, hloop, -, -⟩ := hS.loop.1 l hl
  obtain ⟨-, -, hTh, hOm⟩ := hloop t hI
  have hTh' : HasDerivWithinAt (S.Theta l) (S.ahat P N1 k l t * S.OmegaHat P N1 l t)
      (S.Wwin l) t := by
    have heq : S.acoef P N1 k l t * S.Omega l t = S.ahat P N1 k l t * S.OmegaHat P N1 l t := by
      rw [L417viii_acoef_eq S P N1 k hpol hz]
      unfold SkeletonReadout.ahat SkeletonReadout.OmegaHat
      field_simp
    rw [← heq]
    exact hTh.mono (L417viii_Wwin_subset_Iwin hS hl)
  have hb0 : S.bcoef P N1 l t = N P N1 l * (S.zeta l t) 0 := rfl
  have hOm' : HasDerivWithinAt (S.OmegaHat P N1 l) (S.bhat l t * S.Theta l t) (S.Wwin l) t := by
    have h1 : HasDerivWithinAt (fun s ↦ S.sigma (l - 1) * S.Omega l s / N P N1 l)
        (S.sigma (l - 1) * (S.bcoef P N1 l t * S.Theta l t) / N P N1 l) (S.Iwin l) t :=
      (hOm.const_mul (S.sigma (l - 1))).div_const (N P N1 l)
    have heq : S.sigma (l - 1) * (S.bcoef P N1 l t * S.Theta l t) / N P N1 l =
        S.bhat l t * S.Theta l t := by
      rw [hb0]
      unfold SkeletonReadout.bhat
      field_simp
    have hfun : (fun s ↦ S.sigma (l - 1) * S.Omega l s / N P N1 l) = S.OmegaHat P N1 l := by rfl
    rw [← heq, ← hfun]
    exact h1.mono (L417viii_Wwin_subset_Iwin hS hl)
  refine ⟨?_, ?_, ?_⟩
  · have hY : HasDerivWithinAt (S.Ytop P N1 l)
        ((S.ahat P N1 k l t * S.OmegaHat P N1 l t) • e 0 + (S.bhat l t * S.Theta l t) • e 1)
          (S.Wwin l) t :=
      (hTh'.smul_const (e 0)).add (hOm'.smul_const (e 1))
    have hcY := L417viii_Ytop_coord S P N1 l t
    rw [L417viii_ofEntries_antidiag, hcY.1, hcY.2]
    exact hY
  · unfold SkeletonReadout.ahat
    rw [mul_comm (S.sigma (l - 1))]
  · unfold SkeletonReadout.bhat
    have h0 : (S.zeta l t) 0 = ‖S.zeta l t‖ * Real.sin (S.phi l t) := by
      conv_lhs => rw [hpol]
      simp only [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord (S.phi l t)).1]
    rw [h0, mul_assoc]

/-- Part (viii) at every stage for every readout satisfying `StdHypS`. -/
private theorem L417viii_closed_body :
    ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
      (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l →
      AngleFormTopPair P N1 k S l :=
  fun _ _ _ _ _ _ _ h _ hl ↦ L417viii_main h.valid h.facts hl

end AngleFormTopPairStatement

/-- Lemma 4.17 (viii) for every readout in standing. -/
theorem AngleFormTopPairStatement.proof : AngleFormTopPairStatement :=
  TimeRegularity.AngleFormTopPairStatement.L417viii_closed_body

end AffineCore.TimeRegularity

end
