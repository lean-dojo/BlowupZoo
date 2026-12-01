/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Framework.ODE.Dip

/-!
# Lemma 4.15 (C13)

We prove `ReducedKickSlopeAntitoneStatement` from parts (C6) and (C7): during the kick `v` has
nonpositive rate, so it decreases, with `v ≥ v(1) - μ ∫ η₂ - K δ`, `|v| ≤ max(v̄, c_Λ - 1/2) + K δ`
and `|v| < c_V`. The helpers bound `ksteer` by `6`, identify the kick forcing `-μ L η₂`, and run an
a priori argument.
-/

public section

noncomputable section

open Set MeasureTheory intervalIntegral

namespace AffineCore
namespace StageAnalysis

namespace ReducedKickSlopeAntitoneStatement

/-- For `δ ≤ 1/8`, `0 ≤ ksteer ≤ 6` on the whole clock interval. -/
private theorem ksteer {pr : SteerProfiles} {cLam δ : ℝ} (hδ8 : δ ≤ 1 / 8)
    {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) :
    ∀ τ ∈ Icc 0 M.tauEnd, 0 ≤ M.ksteer τ ∧ M.ksteer τ ≤ 6 := by
  intro τ hτ
  obtain ⟨-, hBox, hData, -, hEnv⟩ := hM
  obtain ⟨-, hc2, -, -, -, -, hd4⟩ := hBox.2 τ hτ
  obtain ⟨-, hchi1, -, -, -, -, -, -, -⟩ := hData
  obtain ⟨henv1, henv2, -, -⟩ := hEnv τ hτ
  have hc2lo : 7 / 8 ≤ M.c2 τ := by grind
  have hc2hi : M.c2 τ ≤ 9 / 8 := by grind
  have hchi1lo : 7 / 8 ≤ M.chi1 := by grind
  have hchi1hi : M.chi1 ≤ 9 / 8 := by grind
  have hchi1pos : 0 < M.chi1 := by linarith
  have hhalf : 1 / 2 * M.chi1 ≤ M.chi τ := (le_div_iff₀ hchi1pos).1 henv1
  have htwo : M.chi τ ≤ 2 * M.chi1 := (div_le_iff₀ hchi1pos).1 henv2
  have hchipos : 0 < M.chi τ := by linarith
  have hd4lo : -(1 / 8 : ℝ) ≤ M.d4 τ := by grind
  have hd4hi : M.d4 τ ≤ 1 / 8 := by grind
  have hsq_pos : 0 < M.chi τ ^ 2 := pow_pos hchipos 2
  have hup : M.c2 τ * M.chi1 / M.chi τ ^ 2 ≤ 36 / 7 := by
    rw [div_le_iff₀ hsq_pos]
    have h1 : M.c2 τ * M.chi1 ≤ 9 / 8 * M.chi1 := mul_le_mul_of_nonneg_right hc2hi hchi1pos.le
    have h2 : 9 / 8 * M.chi1 ≤ 9 / 7 * M.chi1 ^ 2 := by nlinarith
    have h3 : M.chi1 ^ 2 ≤ 4 * M.chi τ ^ 2 := by nlinarith
    nlinarith
  have hlo : 7 / 36 ≤ M.c2 τ * M.chi1 / M.chi τ ^ 2 := by
    rw [le_div_iff₀ hsq_pos]
    have h1 : M.chi τ ^ 2 ≤ 4 * M.chi1 ^ 2 := by nlinarith
    have h2 : 7 / 9 * M.chi1 ^ 2 ≤ 7 / 8 * M.chi1 := by nlinarith
    have h3 : 7 / 8 * M.chi1 ≤ M.c2 τ * M.chi1 := mul_le_mul_of_nonneg_right hc2lo hchi1pos.le
    nlinarith
  unfold SteerSystem.ksteer
  constructor
  · linarith
  · linarith

/-- The kick forcing is `-μ L η₂(L(τ - 1))`, which is nonpositive. -/
private theorem forcing {pr : SteerProfiles} {cLam δ : ℝ} (hpr : ProfileConditions pr)
    {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) (τ : ℝ) :
    M.fsteerDip pr τ = -(M.mu * (M.Lm * pr.eta2 (M.Lm * (τ - 1)))) ∧ M.fsteerDip pr τ ≤ 0 := by
  obtain ⟨-, -, hData, -, -⟩ := hM
  obtain ⟨-, -, -, -, hL, -, hmu0, -, -⟩ := hData
  have heq : M.fsteerDip pr τ = -(M.mu * (M.Lm * pr.eta2 (M.Lm * (τ - 1)))) := by
    unfold SteerSystem.fsteerDip
    ring
  refine ⟨heq, ?_⟩
  rw [heq, neg_nonpos]
  exact mul_nonneg hmu0 (mul_nonneg hL.le (hpr.eta2_nonneg _))

/-- For `δ ≤ 1/8` the rate `f - ksteer v^2` of `v` is nonpositive on the open kick interval. -/
private theorem rate_nonpos {pr : SteerProfiles} {cLam δ : ℝ} (hpr : ProfileConditions pr)
    (hδ8 : δ ≤ 1 / 8) {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) :
    ∀ τ ∈ Ioo 1 M.tauEnd, M.fsteerDip pr τ - M.ksteer τ * M.v τ ^ 2 ≤ 0 := by
  intro τ hτ
  have hf := (forcing hpr hM τ).2
  have hk := (ksteer hδ8 hM τ ⟨by linarith [hτ.1], hτ.2.le⟩).1
  have : 0 ≤ M.ksteer τ * M.v τ ^ 2 := mul_nonneg hk (sq_nonneg _)
  linarith

/-- The used mass `∫_0^{L(τ - 1)} η₂` has derivative `L η₂(L(τ - 1))`, vanishes at `τ = 1` and lies
in `[0, 1]` for `τ ≥ 1` and `L ≥ 0`. -/
private theorem weight {pr : SteerProfiles} (hpr : ProfileConditions pr) (L : ℝ) :
    (∀ τ : ℝ, HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..(L * (s - 1)), pr.eta2 y)
        (L * pr.eta2 (L * (τ - 1))) τ) ∧
      (∫ y in (0 : ℝ)..(L * ((1 : ℝ) - 1)), pr.eta2 y) = 0 ∧
      (0 ≤ L → ∀ τ : ℝ, 1 ≤ τ → (∫ y in (0 : ℝ)..(L * (τ - 1)), pr.eta2 y) ∈ Icc (0 : ℝ) 1) := by
  refine ⟨fun τ ↦ ODE.hasDerivAt_integral_comp_affine hpr.eta2_smooth.continuous L 1 τ, ?_, ?_⟩
  · rw [sub_self, mul_zero, intervalIntegral.integral_same]
  · intro hL τ hτ
    have hsupp : Function.support pr.eta2 ⊆ Ioo 0 1 :=
      (subset_tsupport pr.eta2).trans hpr.eta2_support
    exact ODE.dip_weight_mem_Icc hpr.eta2_smooth.continuous hpr.eta2_nonneg hsupp
      hpr.eta2_integral (mul_nonneg hL (by linarith))

/-- On a kick interval where `|v| ≤ B`, `v ≥ v(1) - μ (used mass) - 6 B^2 (τ - 1)`. -/
private theorem lower_on {pr : SteerProfiles} {cLam δ : ℝ} (hpr : ProfileConditions pr)
    (hδ8 : δ ≤ 1 / 8) {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) {B b : ℝ}
    (hb : b ≤ M.tauEnd) (hbound : ∀ s ∈ Icc 1 b, |M.v s| ≤ B) :
    ∀ s ∈ Icc 1 b,
      M.v 1 - M.mu * ((∫ y in (0 : ℝ)..(M.Lm * (s - 1)), pr.eta2 y) -
          (∫ y in (0 : ℝ)..(M.Lm * ((1 : ℝ) - 1)), pr.eta2 y)) - 6 * B ^ 2 * (s - 1) ≤ M.v s := by
  intro s hs
  have hEq := hM.1
  obtain ⟨hE, -, -⟩ := weight hpr M.Lm
  have hvc : ContinuousOn M.v (Icc 1 b) := hEq.v_cont.mono (Icc_subset_Icc zero_le_one hb)
  have hWc : ContinuousOn (fun r ↦ ∫ y in (0 : ℝ)..(M.Lm * (r - 1)), pr.eta2 y) (Icc 1 b) :=
    fun r _ ↦ (hE r).continuousAt.continuousWithinAt
  have hv : ∀ r ∈ Ioo 1 b, HasDerivAt M.v (M.fsteerDip pr r - M.ksteer r * M.v r ^ 2) r :=
    fun r hr ↦ hEq.eqM3b r ⟨hr.1, hr.2.trans_le hb⟩
  have hge : ∀ r ∈ Ioo 1 b,
      -(M.mu * (M.Lm * pr.eta2 (M.Lm * (r - 1)))) - 6 * B ^ 2 ≤
        M.fsteerDip pr r - M.ksteer r * M.v r ^ 2 := by
    intro r hr
    rw [(forcing hpr hM r).1]
    obtain ⟨_, hk6⟩ := ksteer hδ8 hM r ⟨by linarith [hr.1], hr.2.le.trans hb⟩
    have hvB : |M.v r| ≤ B := hbound r ⟨hr.1.le, hr.2.le⟩
    have hv2 : M.v r ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (M.v r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hvB 2
    have : M.ksteer r * M.v r ^ 2 ≤ 6 * B ^ 2 := mul_le_mul hk6 hv2 (sq_nonneg _) (by norm_num)
    linarith
  exact ODE.sub_mul_sub_sub_mul_le_of_le_deriv (v' := fun r ↦
      M.fsteerDip pr r - M.ksteer r * M.v r ^ 2)
    (w := fun r ↦ M.Lm * pr.eta2 (M.Lm * (r - 1))) hvc hWc hv (fun r _ ↦ hE r) hge
    ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1

/-- If `v` decreases on the kick, `v(1) ≤ v̄ ≤ B` and the margin `-B < v(1) - c_Λ - 6 B^2 δ` holds,
then `|v| ≤ B` on the whole kick. -/
private theorem apriori {pr : SteerProfiles} {cLam δ : ℝ} (hpr : ProfileConditions pr)
    (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) {B vBar : ℝ}
    (hanti : AntitoneOn M.v (Icc 1 M.tauEnd)) (hv1hi : M.v 1 ≤ vBar) (hBv : vBar ≤ B)
    (hmargin : -B < M.v 1 - cLam - 6 * B ^ 2 * δ) :
    ∀ s ∈ Icc 1 M.tauEnd, |M.v s| ≤ B := by
  have hEq := hM.1
  have hmu : M.mu ≤ cLam := hM.2.2.2.1
  obtain ⟨-, -, -, -, hL, hLinv, hmu0, -, htE⟩ := hM.2.2.1
  have hτδ : M.tauEnd - 1 ≤ δ := by
    unfold SteerSystem.steerEnd at htE
    linarith
  obtain ⟨-, hE1, hEmem⟩ := weight hpr M.Lm
  have hup : ∀ s ∈ Icc 1 M.tauEnd, M.v s ≤ B := fun s hs ↦
    (hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1).trans (hv1hi.trans hBv)
  intro s hs
  refine abs_le.2 ⟨?_, hup s hs⟩
  by_contra hlt
  have hPc : ContinuousOn (fun r ↦ -M.v r) (Icc 1 s) :=
    (hEq.v_cont.mono (Icc_subset_Icc zero_le_one hs.2)).neg
  have hP1 : (fun r ↦ -M.v r) 1 < B := by nlinarith
  have hPs : B ≤ (fun r ↦ -M.v r) s := by linarith
  have hspec := ODE.hitTime_spec hs.1 hPc hP1 hPs
  set T := ODE.hitTime (fun r ↦ -M.v r) B 1 s
  obtain ⟨⟨hT1, hTs⟩, hTeq, hbefore⟩ := hspec
  have hTτ : T ≤ M.tauEnd := hTs.trans hs.2
  have hvT : M.v T = -B := by linarith
  have hbnd : ∀ r ∈ Icc 1 T, |M.v r| ≤ B := by grind
  have hlb := lower_on hpr hδ8 hM hTτ hbnd T ⟨hT1.le, le_rfl⟩
  rw [hE1, sub_zero] at hlb
  have hET : (∫ y in (0 : ℝ)..(M.Lm * (T - 1)), pr.eta2 y) ≤ 1 := (hEmem hL.le T hT1.le).2
  have hmuE : M.mu * (∫ y in (0 : ℝ)..(M.Lm * (T - 1)), pr.eta2 y) ≤ cLam :=
    (mul_le_mul_of_nonneg_left hET hmu0).trans (by rw [mul_one]; exact hmu)
  have hlen : 6 * B ^ 2 * (T - 1) ≤ 6 * B ^ 2 * δ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end ReducedKickSlopeAntitoneStatement

open StageAnalysis.ReducedKickSlopeAntitoneStatement in
/-- Lemma 4.15 (C13): `v` decreases during the kick within its bounds. Derived from (C6) and
(C7). -/
theorem ReducedKickSlopeAntitoneStatement.proof (h6 : ReducedRampSlopeLowerStatement)
    (h7 : ReducedRampSlopeUpperStatement) : ReducedKickSlopeAntitoneStatement := by
  intro pr cLam vBar cV hpr hvBar hcV
  obtain ⟨K6, hK6, δ6, hδ6, H6⟩ := h6 pr cLam hpr
  obtain ⟨δ7, hδ7, H7⟩ := h7 pr cLam vBar hpr hvBar
  set B : ℝ := vBar + |cLam| + 2
  set K : ℝ := K6 + 6 * B ^ 2 with hKdef
  have hKnn : 0 ≤ K := add_nonneg hK6 (by positivity)
  have hK1 : 0 < K + 1 := by linarith
  set gap : ℝ := cV - max vBar (cLam - 1 / 2) with hgapdef
  have hgap : 0 < gap := sub_pos.2 hcV
  refine ⟨K, hKnn, min (min (1 / 8) (min δ6 δ7)) (min (1 / (K + 1)) (gap / (2 * (K + 1)))),
    ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨⟨by norm_num, hδ6, hδ7⟩, div_pos one_pos hK1, div_pos hgap (by linarith)⟩
  intro δ hδ hδle M hM
  have hδ8 : δ ≤ 1 / 8 := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ6' : δ ≤ δ6 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ7' : δ ≤ δ7 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδK : δ ≤ 1 / (K + 1) := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ ≤ gap / (2 * (K + 1)) := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKδ1 : K * δ < 1 := by
    have h1 : K * δ ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hδK hKnn
    have h2 : K * (1 / (K + 1)) < 1 := by grind
    linarith
  have hKδg : K * δ < gap := by
    have h1 : K * δ ≤ K * (gap / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hδg hKnn
    have h3 : (K + 1) * (gap / (2 * (K + 1))) = gap / 2 := by grind
    linarith
  have hEq := hM.1
  have hmu : M.mu ≤ cLam := hM.2.2.2.1
  obtain ⟨-, -, -, -, hL, hLinv, hmu0, -, htE⟩ := hM.2.2.1
  have hcLam : 0 ≤ cLam := hmu0.trans hmu
  have hτδ : M.tauEnd - 1 ≤ δ := by
    unfold SteerSystem.steerEnd at htE
    linarith
  have ha := rate_nonpos hpr hδ8 hM
  have hb : AntitoneOn M.v (Icc 1 M.tauEnd) :=
    BoussinesqBlowup.ReducedSystem.antitoneOn_of_hasDerivAt_nonpos
      (hEq.v_cont.mono (Icc_subset_Icc_left zero_le_one))
      (fun τ hτ ↦ hEq.eqM3b τ hτ) ha
  refine ⟨ha, hb, ?_⟩
  intro τ hτ
  have h1 : 1 ≤ M.tauEnd := hτ.1.trans hτ.2
  have hv1lo : 1 / 2 - K6 * δ ≤ M.v 1 := (H6 δ hδ hδ6' M hM).2 h1
  have hv1hi : M.v 1 ≤ vBar := (H7 δ hδ hδ7' M hM).2 1 ⟨zero_le_one, h1⟩ le_rfl
  have habs : cLam ≤ |cLam| := le_abs_self cLam
  have hBv : vBar ≤ B := by linarith
  have hKsplit : K6 * δ + 6 * B ^ 2 * δ = K * δ := by linarith
  have hmargin : -B < M.v 1 - cLam - 6 * B ^ 2 * δ := by linarith
  have hapr := apriori hpr hδ.le hδ8 hM hb hv1hi hBv hmargin
  have hlow := lower_on hpr hδ8 hM le_rfl hapr τ hτ
  obtain ⟨-, hE1, hEmem⟩ := weight hpr M.Lm
  rw [hE1, sub_zero] at hlow
  have hEτ := hEmem hL.le τ hτ.1
  have hlen : 6 * B ^ 2 * (τ - 1) ≤ 6 * B ^ 2 * δ :=
    mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)
  have hmuE : M.mu * (∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), pr.eta2 y) ≤ cLam :=
    (mul_le_mul_of_nonneg_left hEτ.2 hmu0).trans (by rw [mul_one]; exact hmu)
  have hupper : M.v τ ≤ vBar := (hb ⟨le_rfl, h1⟩ hτ hτ.1).trans hv1hi
  have hmax1 : vBar ≤ max vBar (cLam - 1 / 2) := le_max_left _ _
  have hmax2 : cLam - 1 / 2 ≤ max vBar (cLam - 1 / 2) := le_max_right _ _
  have hKδnn : 0 ≤ K * δ := mul_nonneg hKnn hδ.le
  have hK6δ : 0 ≤ K6 * δ := mul_nonneg hK6 hδ.le
  have hbound : |M.v τ| ≤ max vBar (cLam - 1 / 2) + K * δ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hg : max vBar (cLam - 1 / 2) + K * δ < cV := by linarith
  exact ⟨by linarith, hbound, lt_of_le_of_lt hbound hg⟩

end StageAnalysis
end AffineCore
