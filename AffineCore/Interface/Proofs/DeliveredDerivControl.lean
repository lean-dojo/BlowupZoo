/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Gauge.Framework.Ladder.PiControl
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Proofs.TwoScale.NestingRadius

/-!
# Proposition 6.1, part H2: `Π_m` control of the skeleton

Part H2 of Proposition 6.1: there are constants `cj` for which, at every stage, `r* < Q_m` and the
flow maps (at the frame bound), the strain, the coefficients, the ramp, the covector and the
amplitude coefficients are `Π_m`-controlled (`DeliveredDerivControlStatement.proof`). The derivative
bounds come from parts A1 and A2 of Theorem A, and the frame bound from the nesting data of
Lemma 2.5 (b).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale TimeRegularity Ladders

namespace Interface

namespace DeliveredDerivControlStatement

/-- Planting times increase along the stages: `t_in(j) ≤ t_in(j + n)`. -/
theorem h2_tIn_mono (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    ∀ n : ℕ, S.tIn j ≤ S.tIn (j + n)
  | 0 => le_rfl
  | n + 1 => by
    have h1 := hS.tIn_lt_tA (m := j + n) (by omega)
    have h2 := hS.tA_lt_tOne (m := j + n) (by omega)
    have h3 := hS.tOne_lt_tB (m := j + n) (by omega)
    have h4 := hS.tB_eq_tIn_succ (m := j + n) (by omega)
    have := h2_tIn_mono W P ε N1 k S hS hj n
    rw [show j + (n + 1) = j + n + 1 by omega, ← h4]
    linarith

/-- Under the facts of Lemma S, `σ_j ≤ √C_Σ N_j^(1/16)` for `j ≥ 1`. -/
private theorem h2_sigma_le_env (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S) (hCSig : 0 ≤ W.CSig) (j : ℕ) (hj : 1 ≤ j)
    (hNj : 0 ≤ N P N1 j) : S.sigma j ≤ Real.sqrt W.CSig * N P N1 j ^ ((1 : ℝ) / 16) := by
  have hlaw : S.sigma j ^ 2 ≤ W.CSig * N P N1 j ^ beta := (hS.clock_window hj).2
  have henv : Real.sqrt W.CSig * N P N1 j ^ ((1 : ℝ) / 16) =
      Real.sqrt (W.CSig * N P N1 j ^ beta) := by
    rw [Real.sqrt_mul hCSig]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNj]
    congr 1
    norm_num [beta]
  rw [henv]
  exact Real.le_sqrt_of_sq_le hlaw

/-- The readout of a stage sequence satisfies `NestingData` with the frame bound `frameBound` and
the scales `σ`, under `NestingLarge` and the facts of Lemma S. -/
theorem h2_data (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hlarge : NestingLarge W P N1) (hS : ReadoutFacts W P ε N1 k S)
    (hCSig : 0 ≤ W.CSig) (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) :
    NestingData W P N1 S.Iwin S.M S.Minv S.zeta (frameBound W P N1 k S) S.sigma := by
  refine ⟨hlarge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m hj hjm t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjm
    exact ⟨(h2_tIn_mono W P ε N1 k S hS hj n).trans ht.1, ht.2⟩
  · intro m hm t ht
    obtain ⟨h1, h2⟩ := hS.minv_inverse hm ht
    exact ⟨by rw [h2]; rfl, by rw [h1]; rfl⟩
  · intro j hj t ht
    exact (hS.zeta_window hj ht).2
  · simp [frameBound]
  · intro m hm t ht
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨e1, e2⟩ := hS.frame_one_norm ht
      simp only [frameBound]
      exact ⟨e1.le, e2.le⟩
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨a1, a2⟩ := hS.frame_bound hm2 ht
      simp only [frameBound, ite_eq_right h1]
      exact ⟨a1, a2⟩
  · intro m hm2
    have h1 : m ≠ 1 := by omega
    simp only [frameBound, ite_eq_right h1]
    exact ⟨(hS.CK_le_sigma hm2).1,
      h2_sigma_le_env W P ε N1 k S hS hCSig (m - 1) (by omega) (hNpos (m - 1) (by omega)).le⟩

/-- In polar form `ζ_m = |ζ_m| (cos φ, sin φ)`, the coefficient `c₁` is `-|ζ_m| calG`. -/
private theorem h2_cOne_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) (hζ : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t)) :
    cOne P N1 k S m t = -(‖S.zeta m t‖ * S.calG P N1 k m t) :=
  Skeleton.StageAux.ReadoutAlong.readout_inner_perp_Gbelow P N1 k S m t hζ

/-- In polar form with `ζ_m ≠ 0`, the hatted coefficient `aHat` equals the readout `ahat`. -/
theorem h2_aHat_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) (hζ : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hz : ‖S.zeta m t‖ ≠ 0) : aHat P N1 k S m t = S.ahat P N1 k m t := by
  unfold aHat kap SkeletonReadout.ahat
  rw [h2_cOne_eq P N1 k S m t hζ]
  by_cases hσ : S.sigma (m - 1) = 0
  · rw [hσ]
    simp
  · field_simp

/-- `Π`-control with size `sz` gives `Π`-control with any larger size, for nonnegative constants. -/
private theorem h2_mono_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℕ → ℝ}
    {n : ℕ}
    {t₁ T : ℝ} {f : ℝ → E} {sz sz' Pi : ℝ} (h : IsPiControlled C n t₁ T f sz Pi) (hsz : sz ≤ sz')
    (hC : ∀ b : ℕ, 0 ≤ C b) (hPi : 0 ≤ Pi) : IsPiControlled C n t₁ T f sz' Pi :=
  ⟨h.1, fun b hb t ht ↦ (h.2 b hb t ht).trans
    (mul_le_mul_of_nonneg_left hsz (mul_nonneg (hC b) (pow_nonneg hPi b)))⟩

/-- For an admissible design and admissible `k`, the derivative count satisfies `r* ≤ Q_m - 1`. -/
private theorem h2_rStar_le (P : DesignParams) (k : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) (hP : P.Admissible)
    (hk : KAdmissible P k) : rStar k m ≤ Q P m - 1 := by
  have h1 := hk m hm
  have h2 : 201 ≤ Q P m := by
    have := hP.q0_large
    unfold Q
    omega
  unfold rStar
  omega

/-- H2 at one stage, from parts A1, A2 of Theorem A: under the facts of Lemma S, `NestingLarge` and
the gauge bounds, `CascadeHypH2` holds with constants `C` and the frame bound. -/
private theorem h2_core (W : StageWindows)
    (Lc : CascadeLetters) (C : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (hm : 1 ≤ m) (hV : W.Valid) (hP : P.Admissible) (hk : KAdmissible P k)
    (hC : IsConstSeq C ∧ C 0 = 1 ∧ Monotone C) (hS : ReadoutFacts W P ε N1 k S)
    (hA1 : StrainFrameControl P N1 k S C m)
    (hA2 : CoefficientControl W P B N1 k S C m) (hlarge : NestingLarge W P N1) (hCSig : 0 ≤ W.CSig)
    (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) (hone : 1 ≤ gaugePi P N1 m)
    (hclock : W.CSig * N P N1 (m - 1) ^ beta ≤ gaugePi P N1 m)
    :
    CascadeHypH2 W Lc P B ε N1 k S m C C (frameBound W P N1 k S m) := by
  have hsizes : cZetaSq W ≤ W.zetaHi ^ 2 ∧ cC1 W ≤ 2 * W.zetaHi ∧ cZeta1 W ≤ W.zetaHi := by trivial
  have hC0 : ∀ b : ℕ, 0 ≤ C b := fun b ↦ zero_le_one.trans (hC.1 b)
  have hPi : 0 ≤ gaugePi P N1 m := zero_le_one.trans hone
  have hr : rStar k m ≤ Q P m - 1 := h2_rStar_le P k m hm hP hk
  have hrQ : rStar k m ≤ Q P m := hr.trans (Nat.sub_le _ _)
  have hin : S.tIn m ∈ S.Iwin m := ⟨le_rfl, lt_trans (hS.tIn_lt_tA hm)
    (lt_trans (hS.tA_lt_tOne hm) (lt_trans (hS.tOne_lt_tB hm) (hS.tB_lt_Tstar hm)))⟩
  have hσpos : 0 < S.sigma (m - 1) := hS.sigma_pos (m - 1)
  obtain ⟨hstrain, -, hframe⟩ := hA1
  obtain ⟨-, -, hramp, hzsq, hz1, -, -, -, -, hc1, hah, hbh, hgt, hmet, hmetp, he1⟩ := hA2
  have hData := h2_data W P ε N1 k S hlarge hS hCSig hNpos
  have hFB : IsFrameBound S m (frameBound W P N1 k S m) := hData.2.2.2.2.2.1 m hm
  have hKfacts : frameBound W P N1 k S m ≤ gaugePi P N1 m ∧ frameBound W P N1 k S m ^ 2 ≤
      gaugePi P N1 m := by
    by_cases h1 : m = 1
    · simp only [frameBound, ite_eq_left h1, one_pow]
      exact ⟨hone, hone⟩
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hKσ, hsigPi⟩ := hS.CK_le_sigma hm2
      simp only [frameBound, ite_eq_right h1]
      have hK0 : 0 ≤ W.CK / S.sTilt P N1 k m := by
        have := (hFB (S.tIn m) hin).1
        simp only [frameBound, ite_eq_right h1] at this
        exact (norm_nonneg _).trans this
      refine ⟨hKσ.trans hsigPi, ?_⟩
      have hlaw : S.sigma (m - 1) ^ 2 ≤ W.CSig * N P N1 (m - 1) ^ beta :=
        (hS.clock_window (j := m - 1) (by omega)).2
      calc (W.CK / S.sTilt P N1 k m) ^ 2 ≤ S.sigma (m - 1) ^ 2 := pow_le_pow_left₀ hK0 hKσ 2
        _ ≤ gaugePi P N1 m := hlaw.trans hclock
  have hKℓ : frameBound W P N1 k S m * ell P N1 m ≤ 1 / 4 :=
    ((NestingRadiusStatement.proof W hV P hP N1 _ _ _ _ _ _ hData).2 m hm).1
  have hEq : EqOn (aHat P N1 k S m) (S.ahat P N1 k m) (Ico (S.tIn m) S.Tstar) := by
    intro t ht
    exact h2_aHat_eq P N1 k S m t (hS.zeta_polar hm ht).1
      (lt_of_lt_of_le hV.zetaLo_pos (hS.zeta_window hm ht).1).ne'
  have hah' : IsPiControlled C (rStar k m) (S.tIn m) S.Tstar (aHat P N1 k S m) (gaugePi P N1 m)
      (gaugePi P N1 m) := (hah.piOfLe hrQ).piCongr hEq
  have hbh' : IsPiControlled C (rStar k m) (S.tIn m) S.Tstar (S.bhat m) (gaugePi P N1 m)
      (gaugePi P N1 m) := hbh.piOfLe hrQ
  have habs : ∀ t ∈ S.Iwin m, |aHat P N1 k S m t| ≤ gaugePi P N1 m ∧
      |S.bhat m t| ≤ gaugePi P N1 m := by
    intro t ht
    have ha := hah'.2 0 (Nat.zero_le _) t ht
    have hbb := hbh'.2 0 (Nat.zero_le _) t ht
    rw [iteratedDerivWithin_zero, hC.2.1, pow_zero, one_mul, one_mul, Real.norm_eq_abs] at ha hbb
    exact ⟨ha, hbb⟩
  refine ⟨⟨?_, ?_, hFB, hKfacts.1, hKfacts.2, hKℓ⟩, hstrain.piOfLe hr, ?_, ?_, hC.2.1, ?_,
    ⟨habs, hah', hbh', hC.2.1⟩⟩
  · exact (hframe _ hFB).1.piOfLe hr
  · exact (hframe _ hFB).2.piOfLe hr
  · refine ⟨hgt.piOfLe hr, hmet.piOfLe hr, hmetp.piOfLe hr,
      he1.piOfLe hr, ?_, ?_, ?_⟩
    · exact h2_mono_size (hzsq.piOfLe hrQ) hsizes.1 hC0 hPi
    · refine h2_mono_size (hc1.piOfLe hrQ) ?_ hC0 hPi
      have := mul_le_mul_of_nonneg_right hsizes.2.1 hσpos.le
      exact mul_le_mul_of_nonneg_right this hPi
    · exact h2_mono_size (hz1.piOfLe hrQ) hsizes.2.2 hC0 hPi
  · refine ⟨hramp.1, fun b hb t ht ↦ ?_⟩
    rw [mul_one, mul_comm]
    exact hramp.2 b (hb.trans hrQ) t ht
  · intro t ht
    exact hS.zeta_window hm ht

end DeliveredDerivControlStatement

open Interface.DeliveredDerivControlStatement in
/-- Proposition 6.1 (H2): there are constants `cj` such that every readout in standing with
Theorem A, under `Largeness`, satisfies `CascadeHypH2` at every stage `m ≥ 1`. -/
theorem DeliveredDerivControlStatement.proof : DeliveredDerivControlStatement := by
  intro W Lc A C P B ε _
  refine ⟨C, fun K N1 k S hA hL m hm ↦ ?_⟩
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
  obtain ⟨hA1, hA2, -, -⟩ := hA.budgets m hm
  refine ⟨?_, h2_core W Lc C P B ε N1 k S m hm hV hA.skel.admissible hA.skel.kAdmissible
    hA.constants hf hA1 hA2 hlarge hCSig hNpos (hL.letters.one_le_gauge hm)
      (hL.letters.CSig_le_gauge hm)
   ⟩
  have h := h2_rStar_le P k m hm hA.skel.admissible hA.skel.kAdmissible
  have hQ : 1 ≤ Q P m := by unfold Q; omega
  unfold OrderBound
  omega

end Interface

end AffineCore
